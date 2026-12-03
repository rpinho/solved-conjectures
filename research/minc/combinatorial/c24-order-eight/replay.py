"""Build both searches, validate every shard, and verify witness permanents."""
from concurrent.futures import ThreadPoolExecutor
from itertools import permutations
from math import prod
from pathlib import Path
import argparse
import re
import subprocess
import sys
import tempfile

SOURCE = Path(__file__).resolve().parent
ORDER = 8
CASES = {
    6: (4888, 96, (4738, 4888), (155, 34_274_265), (90, 1)),
    7: (15186, 32, (14833, 15186), (1, 139_256), (1, 1)),
}
SUMMARY = re.compile(r"(binary|nonbinary): (\d+) evaluated, minimum (?:> (\d+)|(\d+) at (\d+) leaves)")


def verified_permanent(matrix):
    indices = range(ORDER)
    direct = sum(prod(matrix[i][j] for i, j in enumerate(p)) for p in permutations(indices))
    ryser = 0
    for mask in range(1 << ORDER):
        columns = [j for j in indices if (mask >> j) & 1]
        ryser += (-1)**(ORDER - len(columns)) * prod(sum(row[j] for j in columns) for row in matrix)
    assert ryser == direct
    return direct


def parse_shard(text, margin, cutoff, index, shards):
    lines = text.splitlines()
    assert lines.pop(0) == f"margin {margin}, bound {cutoff}, shard {index} of {shards}"
    for depth in range(1, ORDER):
        assert re.fullmatch(rf"depth {depth}: \d+", lines.pop(0))
    for kind in ("binary", "nonbinary"):
        result = SUMMARY.fullmatch(lines.pop(0))
        assert result and result[1] == kind
        examined = int(result[2])
        if result[3] is not None:
            assert int(result[3]) == cutoff
            yield examined, cutoff + 1, 0, None
            continue
        value, attaining = map(int, (result[4], result[5]))
        assert 0 < attaining <= examined and value <= cutoff
        matrix = [list(map(int, lines.pop(0).split())) for _ in range(ORDER)]
        assert all(len(row) == ORDER and min(row) >= 0 and sum(row) == margin for row in matrix)
        assert all(sum(column) == margin for column in zip(*matrix))
        assert (max(map(max, matrix)) > 1) == (kind == "nonbinary")
        assert verified_permanent(matrix) == value
        yield examined, value, attaining, matrix
    assert not lines


def search(path, margin, jobs):
    cutoff, shards, expected_minima, expected_leaves, expected_attaining = CASES[margin]
    with (path / "bounds.h").open("w") as header:
        subprocess.run([sys.executable, SOURCE / "bounds.py", str(margin), str(cutoff)],
                       stdout=header, check=True)
    executable = path / "enumerate"
    subprocess.run(["cc", "-std=c17", "-O3", "-Wall", "-Wextra", "-Werror",
                    "-I", path, SOURCE / "enumerate.c", "-o", executable], check=True)

    def read_shard(index):
        text = subprocess.check_output([executable, str(index), str(shards)], text=True)
        return tuple(parse_shard(text, margin, cutoff, index, shards))

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        binary, nonbinary = zip(*pool.map(read_shard, range(shards)))
    print(f"order {ORDER}, margin {margin}, all {shards} shards", flush=True)
    for kind, group in enumerate((binary, nonbinary)):
        leaves = sum(result[0] for result in group)
        minimum = min(result[1] for result in group)
        attaining = sum(result[2] for result in group if result[1] == minimum)
        assert (minimum, leaves, attaining) == (
            expected_minima[kind], expected_leaves[kind], expected_attaining[kind])
        witness = next(result[3] for result in group if result[1] == minimum)
        checks = sum(result[3] is not None for result in group)
        label = "nonbinary" if kind else "binary"
        print(f"{label}: {leaves} leaves, minimum {minimum} at {attaining} leaves, {checks} witnesses checked")
        for row in witness:
            print(*row)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--margin", type=int, choices=CASES, action="append")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="c24-order8-") as build:
        for margin in args.margin or CASES:
            search(Path(build), margin, args.jobs)
