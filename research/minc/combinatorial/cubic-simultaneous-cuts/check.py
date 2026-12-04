"""Replay the small cuts, expansion identities and exact witness comparisons."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "dependencies"))
from check_cuts import census, permanent, transpose
from verify_witness import verify

R = Fraction(3, 4)
CUT = Fraction(81, 32)
EXCEPTIONS = {2: {(3, 2)}, 3: {(4, 2)}, 4: {(6, 3)},
              5: {(8, 4), (8, 5)}, 6: {(11, 6)}}
MULTIPLIER = {2: 2, 3: 3, 4: 4, 5: 6, 6: 8}


def profiles(order, target, boards):
    found = Counter()
    margins = (2,) + (3,) * (order - 1)
    for board, d in boards:
        assert tuple(map(sum, board)) == tuple(map(sum, transpose(board))) == margins
        assert permanent(board) == d
        c = permanent(tuple(row[1:] for row in board[1:]))
        assert c >= 1
        if d + Fraction(min(d, c), 2) < target:
            found[d, c] += 1
    return found


def direct_boards(executable, order, cutoff):
    if order == 2:
        for a in range(3):
            board = ((a, 2 - a), (2 - a, 1 + a))
            if (value := permanent(board)) <= cutoff:
                yield board, value
        return
    result = subprocess.run([executable, str(order), "3", str(cutoff)],
                            capture_output=True, text=True, check=True)
    for line in result.stdout.splitlines():
        value, flat = line.split()
        assert len(flat) == order * order
        yield tuple(tuple(map(int, flat[i:i + order]))
                    for i in range(0, len(flat), order)), int(value)


def check_shores(executable):
    for order in range(2, 10):
        target = CUT / R**order
        cutoff = int(target - Fraction(1, 2))
        boards = census(order, cutoff)
        inverse = profiles(order, target, boards.items())
        assert set(inverse) == EXCEPTIONS.get(order, set())
        direct = profiles(order, target, direct_boards(executable, order, cutoff))
        assert direct.keys() == inverse.keys()
        print("shore", order, cutoff, len(boards), dict(inverse), dict(direct), flush=True)

    for s, pairs in EXCEPTIONS.items():
        h = MULTIPLIER[s]
        for d, c in pairs:
            assert d > h >= c
            if h == c:
                continue
            boundary = Fraction(d - h, h - c)
            assert (d + c * boundary) * R**s >= CUT

    assert 50 * R**10 > CUT
    assert 6 * R**3 == CUT
    assert Fraction(27, 8) > CUT


def replace_row(core, order_increase):
    m = len(core)
    columns = order_increase
    rows = columns + 1
    internal = [
        [int(columns == 2 or i != j) for j in range(columns)] for i in range(rows)
    ]
    ports = [i for i, row in enumerate(internal) if sum(row) == 2]
    legs = [j for j in range(m) for _ in range(core[0][j])]
    port_columns = dict(zip(ports, legs, strict=True))
    result = [list(row) + [0] * columns for row in core[1:]]
    for i, row in enumerate(internal):
        outside = [int(j == port_columns.get(i)) for j in range(m)]
        result.append(outside + row)
    return tuple(map(tuple, result))


def expand(core, marks):
    m = len(core)
    result = [list(row) + [0] * len(marks) for row in core]
    result += [[0] * (m + len(marks)) for _ in marks]
    for i, (r, c, _) in enumerate(marks, m):
        result[r][c] -= 1
        result[r][i] = result[i][c] = 1
        result[i][i] = 2
    return tuple(map(tuple, result))


def check_controls():
    grafts = expansions = 0
    for m in range(1, 4):
        factors = tuple(permutations(range(m)))
        cores = {
            tuple(tuple(sum(p[r] == c for p in triple) for c in range(m))
                  for r in range(m))
            for triple in product(factors, repeat=3)
        }
        for core in cores:
            total = permanent(core)
            for added, multiplier in ((2, 2), (3, 3)):
                replacement = replace_row(core, added)
                assert set(map(sum, replacement)) == set(map(sum, transpose(replacement))) == {3}
                assert permanent(replacement) == multiplier * total
                grafts += 1
            labels = [(r, c, i) for r, row in enumerate(core)
                      for c, copies in enumerate(row) for i in range(copies)]
            for k in (1, 2, 3):
                for marks in combinations(labels, k):
                    g = expand(core, marks)
                    assert set(map(sum, g)) == set(map(sum, transpose(g))) == {3}
                    deleted = 0
                    for mark in marks:
                        r, c, _ = mark
                        board = [list(row) for row in core]
                        board[r][c] -= 1
                        deleted += permanent(tuple(map(tuple, board)))
                    assert permanent(g) >= 2 * deleted
                    # Restoring paths weights each matching by one factor of two
                    # per missed marked occurrence. Summing over avoidance subsets
                    # counts the same weight, once per subset of the missed marks.
                    weighted = 0
                    for j in range(k + 1):
                        for marks_to_delete in combinations(marks, j):
                            board = [list(row) for row in core]
                            for r, c, _ in marks_to_delete:
                                board[r][c] -= 1
                            weighted += permanent(tuple(map(tuple, board)))
                    assert permanent(g) == weighted
                    expansions += 1
    print("row replacements", grafts, "marked expansions", expansions, flush=True)


def check_witness(path):
    verify(path)
    n, count, *_ = map(int, Path(path).read_text().split())
    assert n >= 39 and count < CUT * 854 / R**(n - 20)
    bound = 854
    for _ in range(n - 22):
        bound = (4 * bound + 2) // 3
    print("witness", n, count, "single-double cutoff", 4 * bound,
          "single-double certified", count < 4 * bound, flush=True)


if __name__ == "__main__":
    check_shores(sys.argv[1])
    check_controls()
    for file in sys.argv[2:]:
        check_witness(file)
