"""Aggregate a complete set of shard outputs from enum.c."""

import argparse
import re
from pathlib import Path

HEADER = re.compile(r"n=(\d+) k=(\d+) shard=(\d+)/(\d+) prefixes=(\d+)")
RESULT = re.compile(r"(\d+) matrices(?:, minimum (\d+), attaining (\d+))?")
CLASSES = ("binary", "nonbinary")


def aggregate(directory, shard_count):
    files = sorted(directory.glob("*.out"), key=lambda path: int(path.stem))
    if len(files) != shard_count:
        raise ValueError(f"Expected {shard_count} shards, found {len(files)}")
    totals = dict.fromkeys(CLASSES, 0)
    minima = {}
    attaining = {}
    witnesses = {}
    parameters = None

    for shard, path in enumerate(files):
        lines = iter(path.read_text().splitlines())
        match = HEADER.fullmatch(next(lines, ""))
        if match is None:
            raise ValueError(f"{path}: invalid shard header")
        order, margin, index, count, prefixes = map(int, match.groups())
        if parameters is None:
            parameters = order, margin, prefixes
        if (order, margin, prefixes) != parameters or index != shard or count != shard_count:
            raise ValueError(f"{path}: inconsistent shard header")

        for kind in CLASSES:
            label, _, result = next(lines, "").partition(": ")
            match = RESULT.fullmatch(result)
            if label != kind or match is None:
                raise ValueError(f"{path}: invalid {kind} result")
            count = int(match[1])
            totals[kind] += count
            if count == 0 and match[2] is None:
                continue
            if match[2] is None:
                raise ValueError(f"{path}: missing {kind} minimum")

            minimum, frequency = int(match[2]), int(match[3])
            rows = [list(map(int, next(lines, "").split())) for _ in range(order)]
            if not 0 < frequency <= count or any(len(row) != order for row in rows):
                raise ValueError(f"{path}: invalid {kind} witness or frequency")
            if kind not in minima or minimum < minima[kind]:
                minima[kind] = minimum
                attaining[kind] = 0
                witnesses[kind] = rows
            if minimum == minima[kind]:
                attaining[kind] += frequency
        if next(lines, None) is not None:
            raise ValueError(f"{path}: unexpected trailing data")

    order, margin, prefixes = parameters
    print(f"n={order} k={margin} shards={shard_count} prefixes={prefixes}")
    for kind in CLASSES:
        prefix = f"{kind}: {totals[kind]} matrices"
        if kind not in minima:
            print(prefix)
            continue
        print(f"{prefix}, minimum {minima[kind]}, attaining leaves {attaining[kind]}")
        for row in witnesses[kind]:
            print(*row)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("shards", type=int)
    args = parser.parse_args()
    if args.shards < 1:
        parser.error("shards must be positive")
    aggregate(args.directory, args.shards)
