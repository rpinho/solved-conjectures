"""Replay the cut census, local switch, and exact witness comparisons."""

from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "cubic-cut-criterion"))
from check_cuts import census, permanent, transpose, verify_binary


def check_shores():
    """Enumerate only the shores whose D-only bound could fall short."""
    for order in range(2, 10):
        target = Fraction(9, 4) * Fraction(4, 3) ** order
        cutoff = int(target - Fraction(1, 2))
        profiles = set()
        exceptions = set()
        margins = (2,) + (3,) * (order - 1)
        for board, d in census(order, cutoff).items():
            assert permanent(board) == d
            assert tuple(map(sum, board)) == tuple(map(sum, transpose(board))) == margins
            c = permanent(tuple(row[1:] for row in board[1:]))
            profiles.add((d, c))
            if d + Fraction(min(d, c), 2) < target:
                exceptions.add(board)
        assert cutoff + Fraction(3, 2) >= target
        expected = {((0, 1, 1), (1, 1, 1), (1, 1, 1))} if order == 3 else set()
        assert exceptions == expected
        print("shore", order, "cutoff", cutoff, "profiles", sorted(profiles))
    assert 40 * Fraction(3, 4) ** 10 > Fraction(9, 4)
    assert 6 * Fraction(3, 4) ** 3 > Fraction(9, 4)
    assert Fraction(5, 2) * Fraction(3, 4) ** 2 + Fraction(3, 4) == Fraction(69, 32)
    three_doubles = Fraction(5, 2) * Fraction(3, 4) ** 3 + Fraction(3, 4) ** 2 + Fraction(3, 4)
    assert three_doubles == Fraction(303, 128) > Fraction(9, 4)


def remove_edge(matrix, row, column):
    assert matrix[row][column] >= 1
    matrix[row][column] -= 1


def local_switch(board, x, y):
    order = len(board)
    matrix = [list(row) + [0] * 3 for row in board]
    matrix.extend([[0] * order + [1] * 3 for _ in range(3)])
    remove_edge(matrix, 0, x)
    remove_edge(matrix, 0, y)
    remove_edge(matrix, order, order)
    remove_edge(matrix, order + 1, order + 1)
    matrix[0][order] += 1
    matrix[0][order + 1] += 1
    matrix[order][x] += 1
    matrix[order + 1][y] += 1
    assert set(map(sum, matrix)) == {3}
    assert set(map(sum, transpose(matrix))) == {3}
    return tuple(map(tuple, matrix))


def check_switch():
    """Exhaust all labeled regular boards through order three by factorization."""
    checked = parallel = 0
    for order in range(1, 4):
        factors = tuple(permutations(range(order)))
        boards = {
            tuple(tuple(sum(factor[r] == c for factor in triple) for c in range(order))
                  for r in range(order))
            for triple in product(factors, repeat=3)
        }
        for board in boards:
            incident = [c for c, multiplicity in enumerate(board[0]) for _ in range(multiplicity)]
            for i, x in enumerate(incident):
                for j, y in enumerate(incident):
                    if i != j:
                        assert permanent(local_switch(board, x, y)) == 3 * permanent(board)
                        checked += 1
                        parallel += x == y
    assert checked > 0 and parallel > 0
    print("labeled switch checks", checked, "including parallel pairs", parallel)


def check_witness(filename):
    path = Path(filename)
    verify_binary(path)
    order, witness, *_ = map(int, path.read_text().split())
    scale = 854 * Fraction(4, 3) ** (order - 20)
    assert order >= 39 and witness < Fraction(9, 4) * scale
    repeat_cutoff = Fraction(69, 32) * scale
    print("witness", order, witness, "floor of repeat cutoff", int(repeat_cutoff),
          "floor of cut cutoff", int(Fraction(9, 4) * scale),
          "single-double criterion", witness < repeat_cutoff)


if __name__ == "__main__":
    check_shores()
    check_switch()
    for filename in sys.argv[1:]:
        check_witness(filename)
