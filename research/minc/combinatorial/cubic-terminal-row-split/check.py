"""Exact checks for the scalar cutoffs and the two cubic competitors."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path


def permanent(board, rows=(), cols=()):
    row_indices = [i for i in range(len(board)) if i not in rows]
    col_indices = [i for i in range(len(board)) if i not in cols]
    return sum(prod(board[row][col] for row, col in zip(row_indices, assignment))
               for assignment in permutations(col_indices))


def margins_are_three(board):
    return all(sum(row) == 3 for row in board) and all(sum(col) == 3 for col in zip(*board))


def row_split(board, row):
    order = len(board)
    old_columns = [index for index, count in enumerate(board[row]) for _ in range(count)]
    result = [list(entries) + [0, 0] for index, entries in enumerate(board) if index != row]
    for col in old_columns:
        entries = [0] * (order + 2)
        entries[col] = entries[order] = entries[order + 1] = 1
        result.append(entries)
    return result


def check_competitors():
    cores = completions = parallel_completions = 0
    for order in (3, 4, 5):
        options = tuple(combinations(range(order), 3))
        for support in product(options, repeat=order):
            if any(sum(col in row for row in support) != 3 for col in range(order)):
                continue
            cores += 1
            # Row and column relabeling suffice to put the suppressed mark at (0, 0).
            if 0 not in support[0]:
                continue
            terminals_row = [i - 1 for i in range(1, order) if 0 in support[i]]
            terminals_col = [j - 1 for j in support[0] if j]
            board = [[int(j in row) for j in range(1, order)] for row in support[1:]]
            p = permanent(board)
            c = [[permanent(board, (a,), (b,)) for b in terminals_col] for a in terminals_row]
            total = sum(map(sum, c))
            t = permanent(board, terminals_row, terminals_col)
            assert p * t <= c[0][0] * c[1][1] + c[0][1] * c[1][0]

            original = [[int(j in row) for j in range(order)] + [0] for row in support]
            original.append([0] * (order + 1))
            original[0][0] = 0
            original[0][order] = original[order][0] = 1
            original[order][order] = 2
            assert margins_are_three(original) and permanent(original) == p + 2 * total

            binary = [row + [0, 0] for row in board] + [[0] * (order + 1) for _ in range(2)]
            for index, (a, b) in enumerate(zip(terminals_row, terminals_col), order - 1):
                binary[a][index] = binary[index][b] = 1
            for i, j in product(range(order - 1, order + 1), repeat=2):
                binary[i][j] = 1
            assert margins_are_three(binary) and permanent(binary) == 2 * p + total + t

            for pairing in ((0, 1), (1, 0)):
                complete = [row[:] for row in board]
                z = sum(c[i][j] for i, j in enumerate(pairing))
                for i, j in enumerate(pairing):
                    complete[terminals_row[i]][terminals_col[j]] += 1
                assert margins_are_three(complete) and permanent(complete) == p + z + t
                # Split at a terminal, including when its added edge is parallel.
                split = row_split(complete, terminals_row[0])
                assert margins_are_three(split) and permanent(split) == 2 * (p + z + t)
                completions += 1
                parallel_completions += any(2 in row for row in complete)
    assert parallel_completions > 0
    print(f"Cores: {cores}, completions: {completions}, parallel: {parallel_completions}")


def check_cutoffs():
    cutoff = F(3799, 1000)
    # Compare the rational cutoff and the suppression bound with (92 + 4 sqrt(7)) / 27.
    radical_lower = (27 * cutoff - 92) / 4
    radical_upper = (27 * F(23, 6) - 92) / 4
    assert 0 < radical_lower and radical_lower**2 < 7 < radical_upper**2
    assert F(1, 3) - F(1, 9) - F(16, 75) == F(2, 225)
    lo = F(7, 15)
    hi = F(3, 4) * cutoff - 2
    assert lo < hi < 1
    for ratio in (lo, hi):
        assert 4 * ratio - 2 * ratio**2 - 1 > 0
        assert 5 * ratio - F(9, 2) * ratio**2 - 1 > 0
    # The earlier scalar equality profile satisfies the first inequality only.
    x, y, z, t = (F(n, 33) for n in (34, 44, 8, 10))
    assert t == y - x and t < y - z - x / 2
    lower = {20: 854}
    for order in range(21, 54):
        lower[order] = (4 * lower[order - 1] + 2) // 3
    for file in sorted(Path(__file__).parent.glob("order*-binary.txt")):
        order, claim, *rows = map(int, file.read_text().split())
        assert len(rows) == order
        assert all(mask.bit_count() == 3 and 0 < mask < 1 << order for mask in rows)
        assert all(sum((mask >> col) & 1 for mask in rows) == 3 for col in range(order))
        assert claim < cutoff * lower[order - 2]
        print(order, claim, lower[order - 2], (3799 * lower[order - 2] - 1) // 1000)


if __name__ == "__main__":
    check_cutoffs()
    check_competitors()
