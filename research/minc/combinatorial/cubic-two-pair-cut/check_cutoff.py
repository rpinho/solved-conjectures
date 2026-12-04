"""Recount the cut exceptions, replay the local switch, and check witness cutoffs."""

from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "dependencies"))
from check_cuts import census, permanent, transpose

CUTOFF = Fraction(303, 128)
RATIO = Fraction(3, 4)
TWO = ((1, 1), (1, 2))
THREE = ((0, 1, 1), (1, 1, 1), (1, 1, 1))


def check_shores():
    for order in range(2, 10):
        target = CUTOFF / RATIO**order
        # At larger D, the positive marked cofactor gives D + 1/2 > target.
        cutoff = int(target - Fraction(1, 2))
        boards = census(order, cutoff)
        margins = (2,) + (3,) * (order - 1)
        exceptions = set()
        for board, d in boards.items():
            assert tuple(map(sum, board)) == tuple(map(sum, transpose(board))) == margins
            assert permanent(board) == d
            c = permanent(tuple(row[1:] for row in board[1:]))
            assert c >= 1
            if d + Fraction(min(d, c), 2) < target:
                exceptions.add(board)
        assert exceptions == {2: {TWO}, 3: {THREE}}.get(order, set())
        print("shore", order, "cutoff", cutoff, "records", len(boards),
              "exceptions", sorted(exceptions), flush=True)

    assert 50 * RATIO**10 > CUTOFF
    assert 6 * RATIO**3 > CUTOFF
    assert Fraction(5, 2) * RATIO**3 + RATIO**2 + RATIO == CUTOFF


def check_switch():
    checked = parallel = 0
    for n in range(1, 4):
        factors = tuple(permutations(range(n)))
        cores = {
            tuple(tuple(sum(p[r] == c for p in triple) for c in range(n))
                  for r in range(n))
            for triple in product(factors, repeat=3)
        }
        for core in cores:
            neighbors = [c for c, entry in enumerate(core[0]) for _ in range(entry)]
            for selected in set(neighbors):
                exterior = [list(row) + [0, 0] for row in core]
                exterior[0][selected] -= 1
                d = permanent(tuple(tuple(row[:n]) for row in exterior))
                c = permanent(tuple(tuple(row[j] for j in range(n) if j != selected)
                                    for row in core[1:]))
                exterior[0][n] = 1
                first = [int(j == selected) for j in range(n)] + [1, 1]
                second = [0] * n + [1, 2]
                old = exterior + [first, second]

                new = [[0] * (n + 2)] + [list(row) + [0, 0] for row in core[1:]]
                new += [[0] * (n + 2) for _ in range(2)]
                for row, neighbor in zip((0, n, n + 1), neighbors):
                    new[row][neighbor] = new[row][n] = new[row][n + 1] = 1
                for board in (old, new):
                    assert set(map(sum, board)) == set(map(sum, transpose(board))) == {3}
                assert permanent(tuple(map(tuple, old))) == 3 * d + 2 * c
                assert permanent(tuple(map(tuple, new))) == 2 * permanent(core) == 2 * (d + c)
                assert d > 0
                parallel += core[0][selected] > 1
                checked += 1
    print("local switch checks", checked, "with marked parallel edge", parallel)


def check_bounds(paths):
    for file in paths:
        order, witness, *_ = map(int, Path(file).read_text().split())
        bound = CUTOFF * 854 / RATIO**(order - 20)
        assert order >= 39 and witness < bound
        print("binary witness", order, witness, "strict cutoff", int(bound))


if __name__ == "__main__":
    check_switch()
    check_shores()
    check_bounds(sys.argv[1:])
