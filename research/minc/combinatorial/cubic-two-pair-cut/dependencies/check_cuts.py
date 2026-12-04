"""Exact small-shore census and order-51 cut bounds for cubic integer boards."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "cubic-edge-avoidance"))
from verify_witness import verify as verify_binary


def transpose(board):
    return tuple(zip(*board))


def normalize(board):
    for _ in range(2):
        board = (board[0], *sorted(board[1:]))
        board = sort_columns(board)
    return board


def sort_columns(board):
    columns = transpose(board)
    return transpose((columns[0], *sorted(columns[1:])))


@lru_cache(maxsize=100000)
def permanent(board):
    counts = {0: 1}
    for row in board:
        available = [(1 << c, multiplicity) for c, multiplicity in enumerate(row) if multiplicity]
        next_counts = Counter()
        for used, count in counts.items():
            for bit, multiplicity in available:
                if used & bit == 0:
                    next_counts[used | bit] += multiplicity * count
        counts = next_counts
    return counts.get((1 << len(board)) - 1, 0)


def augment(board, column):
    row = list(board[0])
    row[column] += 1
    return (tuple(row), *board[1:])


def split(board, column, first, marked):
    """Split the selected column and place a new marked row over the two pieces."""
    order = len(board)
    chosen = Counter(first)
    other = tuple(c for c in range(order) if c != column)
    if marked:
        new_row = (1, *(0 for _ in other), 1)
        rows = [
            (chosen[r], *(board[r][c] for c in other), board[r][column] - chosen[r])
            for r in range(order)
        ]
    else:
        new_row = (*(0 for _ in other), 1, 1)
        rows = [
            (*(board[r][c] for c in other), chosen[r], board[r][column] - chosen[r])
            for r in range(order)
        ]
    return normalize((new_row, *rows))


def repeat_column(board, marked):
    if marked:
        return normalize(((2, *(0 for _ in board)), *((0, *row) for row in board)))
    return normalize(((*(0 for _ in board), 2), *(row + (int(r == 0),) for r, row in enumerate(board))))


def column_copies(board, column):
    return tuple(r for r, row in enumerate(board) for _ in range(row[column]))


@lru_cache(maxsize=None)
def census(order, cutoff):
    if order == 1:
        return {((2,),): 2} if cutoff >= 2 else {}
    parents = census(order - 1, 3 * cutoff // 4)
    children = {}
    cubic = set()
    for board, value in parents.items():
        if 2 * value <= cutoff:
            children[repeat_column(board, marked=False)] = 2 * value
        complete = augment(board, 0)
        if permanent(complete) <= cutoff:
            cubic.add(complete)
        for column in range(1, order - 1):
            augmented = augment(board, column)
            copies = column_copies(augmented, column)
            value = permanent(augmented)
            if value <= cutoff:
                for first in set(combinations(copies, 2)):
                    children[split(augmented, column, first, marked=False)] = value
    for board in cubic:
        value = permanent(board)
        if 2 * value <= cutoff:
            children[repeat_column(board, marked=True)] = 2 * value
        for column in range(order - 1):
            for row in set(column_copies(board, column)):
                children[split(board, column, (row,), marked=True)] = value
    return children



# For each small shore, compare the least profile through the census
# cutoff with the bound from D exceeding that cutoff and C being positive.
def check_small_shores():
    cutoffs = (3, 4, 6, 8, 11, 15, 20, 27)
    expected = (4, 5, 7, 9, 12, 16, Fraction(43, 2), Fraction(57, 2))
    coefficients = []
    for order, cutoff in enumerate(cutoffs, start=2):
        profiles = set()
        margins = (2,) + (3,) * (order - 1)
        for board, value in census(order, cutoff).items():
            assert permanent(board) == value
            assert tuple(map(sum, board)) == tuple(map(sum, transpose(board))) == margins
            minor = permanent(tuple(row[1:] for row in board[1:]))
            profiles.add((value, minor))

        # At orders 2 through 7 use the looser D-only bound above cutoff.
        # At orders 8 and 9 the census is empty and C is at least one.
        tail = cutoff + 1 + (Fraction(1, 2) if order >= 8 else 0)
        lower = min([tail] + [d + Fraction(min(d, c), 2) for d, c in profiles])
        coefficients.append(lower)
        print(order, sorted(profiles), str(lower))

    assert tuple(coefficients) == expected
    normalized = [
        coefficient * Fraction(3, 4) ** order
        for order, coefficient in enumerate(coefficients, start=2)
    ]
    normalized.append(40 * Fraction(3, 4) ** 10)
    threshold = min(normalized)
    assert threshold == Fraction(135, 64) < Fraction(69, 32) < Fraction(27, 8)
    return threshold


def check_witness(path, threshold):
    verify_binary(path)
    order, witness, *_ = map(int, path.read_text().split())
    assert order >= 39
    scale = 854 * Fraction(4, 3) ** (order - 20)
    cutoff = threshold * scale
    assert witness < cutoff
    print(order, "strict structural cutoff", str(cutoff), "floor", cutoff.numerator // cutoff.denominator)


if __name__ == "__main__":
    threshold = check_small_shores()
    for filename in sys.argv[1:]:
        check_witness(Path(filename), threshold)
