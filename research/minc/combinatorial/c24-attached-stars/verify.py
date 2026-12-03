"""Exact checks for attached-star descent at margin n-1 (Python 3)."""

from collections import Counter
from itertools import permutations, product
from math import prod
from random import Random


def transpose(board):
    return tuple(zip(*board))


def counts(board):
    """Sum the weights of matchings by maintaining their used column sets."""
    size = len(board)
    states = [0] * (1 << size)
    states[0] = 1
    column_masks = [(1 << column, column) for column in range(size)]
    for row in board:
        available = [(bit, row[col]) for bit, col in column_masks if row[col]]
        next_states = states.copy()
        for mask, ways in enumerate(states):
            if ways:
                for bit, copies in available:
                    if not mask & bit:
                        next_states[mask | bit] += ways * copies
        states = next_states
    result = [0] * (size + 1)
    for mask, ways in enumerate(states):
        result[mask.bit_count()] += ways
    return tuple(result)


def board_from_edges(negative, active_zeros, padding=0):
    """Complete the signed margin-one active rectangle using inactive leaves."""
    nr = 1 + max(row for row, _ in negative)
    nc = 1 + max(col for _, col in negative)
    row_leaves = [1] * nr
    col_leaves = [1] * nc
    for (row, col), excess in negative.items():
        row_leaves[row] += excess
        col_leaves[col] += excess
    for row, col in active_zeros:
        assert (row, col) not in negative
        row_leaves[row] -= 1
        col_leaves[col] -= 1
    assert min(*row_leaves, *col_leaves) >= 0
    order = nr + sum(col_leaves) + padding
    assert order == nc + sum(row_leaves) + padding
    matrix = [[1] * order for _ in range(order)]
    for (row, col), excess in negative.items():
        matrix[row][col] += excess
    for row, col in active_zeros:
        matrix[row][col] = 0
    next_col = nc
    for row, leaves in enumerate(row_leaves):
        for _ in range(leaves):
            matrix[row][next_col] = 0
            next_col += 1
    next_row = nr
    for col, leaves in enumerate(col_leaves):
        for _ in range(leaves):
            matrix[next_row][col] = 0
            next_row += 1
    for step in range(padding):
        matrix[next_row + step][next_col + step] = 0
    return tuple(map(tuple, matrix))


def star_edges(shapes):
    """Allocate active row and column IDs for a list of oriented stars."""
    negative = {}
    vertices = []
    nr = nc = 0
    for centered_at_row, excesses in shapes:
        added_rows = 1 if centered_at_row else len(excesses)
        added_cols = len(excesses) if centered_at_row else 1
        rows = tuple(range(nr, nr + added_rows))
        cols = tuple(range(nc, nc + added_cols))
        negative.update(zip(product(rows, cols), excesses))
        vertices.append((rows, cols))
        nr += added_rows
        nc += added_cols
    return negative, vertices


def submatrix(board, deleted_rows, deleted_cols):
    return tuple(tuple(value for j, value in enumerate(row) if j not in deleted_cols)
                 for i, row in enumerate(board) if i not in deleted_rows)


def check_switch(board, i, j, statistics, expected_permanents=None):
    order = len(board)
    rows = set(range(order))
    active_rows = {a for a in rows if max(board[a]) > 1}
    active_cols = {b for b, col in enumerate(transpose(board)) if max(col) > 1}
    a0 = next(a for a in sorted(rows - active_rows) if board[a][j] == 0)
    c = next(b for b in sorted(rows - active_cols) if board[i][b] == 0)
    e = board[i][j] - 1
    assert e >= 1 and board[a0][c] == 1

    changed = [list(row) for row in board]
    for a, b, increment in ((i, j, -1), (a0, c, -1), (i, c, 1), (a0, j, 1)):
        changed[a][b] += increment
    changed = tuple(map(tuple, changed))
    assert all(sum(line) == order - 1 and min(line) >= 0
               for line in (*changed, *transpose(changed)))
    assert sum(max(0, x - 1) for row in changed for x in row) == (
        sum(max(0, x - 1) for row in board for x in row) - 1
    )

    original, new = counts(board), counts(changed)
    assert original[:2] == new[:2]
    local = counts(submatrix(board, {i, a0}, {j, c}))
    assert local[-1] > 0
    gap = [e * coefficient for coefficient in local]
    for a in rows - {i, a0}:
        v = board[a][j] - board[a][c]
        if v == 0:
            continue
        for b in rows - {j, c}:
            u = board[i][b] - board[a0][b]
            if u == 0:
                continue
            cofactor = counts(submatrix(board, {i, a0, a}, {j, c, b}))
            for s, coefficient in enumerate(cofactor, 1):
                gap[s] += v * u * coefficient
    assert tuple(gap) == tuple(a - b for a, b in zip(original[2:], new[2:]))
    exceptional = order == 5 and sorted(x for x in board[i] if x > 1) == [2, 2]
    if exceptional:
        assert gap[-1] == 0 and new[-1] == 48
        statistics['permanent ties'] += 1
    else:
        assert gap[-1] > 0
    assert all(x > 0 for x in gap[:-1])
    statistics['switches'] += 1
    statistics['strict matching-degree comparisons'] += len(gap) - exceptional
    if expected_permanents is not None:
        assert (original[-1], new[-1]) == expected_permanents
    if order <= 7 or expected_permanents is not None:
        for matrix, expected in ((board, original[-1]), (changed, new[-1])):
            assert sum(prod(matrix[a][b] for a, b in enumerate(p))
                       for p in permutations(range(order))) == expected
            statistics['direct permanent sums'] += 1
    return changed


def test_local(statistics):
    # Each branch of the rectangular exterior Hall proof, including two active
    # attachments on both sides of the same repeat.
    for e in range(1, 4):
        for alpha, beta in product(range(e + 1), repeat=2):
            outer = max(alpha, beta)
            shapes = [(True, (e,))] + [(True, (1,))] * outer
            negative, _ = star_edges(shapes)
            zeros = {(0, b) for b in range(1, alpha + 1)}
            zeros.update((a, 0) for a in range(1, beta + 1))
            for padding in range(3):
                board = board_from_edges(negative, zeros, padding)
                check_switch(board, 0, 0, statistics)
                statistics['single-repeat samples'] += 1

    # Several center attachments, including the equal-double case in which
    # every remaining center zero lies in the exterior. Exterior negatives
    # sometimes form a path with repeats on both sides.
    for weights in ((1, 1), (1, 2), (2, 2), (1, 1, 1), (2, 1, 1)):
        for ell in range(min(sum(weights), 3) + 1):
            for outside_path in range(2):
                if outside_path and not ell:
                    continue
                shapes = [(True, weights)] + [(True, (1,))] * ell
                negative, _ = star_edges(shapes)
                if outside_path:
                    if ell >= 2:
                        negative[1, len(weights) + 1] = 1
                    else:
                        negative[1, len(weights) + 1] = 1
                        negative[2, len(weights)] = 1
                zeros = {(0, len(weights) + index) for index in range(ell)}
                for padding in range(2):
                    board = board_from_edges(negative, zeros, padding)
                    j = max(range(len(weights)), key=weights.__getitem__)
                    check_switch(board, 0, j, statistics)
                    statistics['center-attachment samples'] += 1


def remove_stars(board, shapes, vertices, statistics):
    for (centered_at_row, _), (rows, cols) in reversed(list(zip(shapes, vertices))):
        if not centered_at_row:
            board = transpose(board)
            rows, cols = cols, rows
        i = rows[0]
        while any(board[i][j] > 1 for j in cols):
            j = max(cols, key=board[i].__getitem__)
            board = check_switch(board, i, j, statistics)
        if not centered_at_row:
            board = transpose(board)
    assert all(max(row) == 1 for row in board)


def test_global(statistics):
    # Contracted directed cycles, with one active zero per line.
    for length in (2, 3, 4):
        for e in (1, 2):
            shapes = [(True, (e,))] * length
            negative, vertices = star_edges(shapes)
            zeros = {(i, (i + 1) % length) for i in range(length)}
            board = board_from_edges(negative, zeros)
            if (length, e) == (3, 2):
                check_switch(board, 0, 0, statistics, (161088, 153880))
            remove_stars(board, shapes, vertices, statistics)
            statistics['cycle boards'] += 1

    random = Random(24)
    # Rooted forests with the child attachment at its center and the parent
    # attachment free to meet a repeat leaf.
    for case in range(32):
        length = 2 + case % 3
        shapes = [(bool(random.randrange(2)), random.choice(((1,), (2,), (1, 1))))]
        shapes += [(bool(random.randrange(2)), random.choice(((1,), (1, 1))))]
        shapes += [(bool(random.randrange(2)), (1,)) for _ in range(length - 2)]
        negative, vertices = star_edges(shapes)
        zeros = set()
        for child in range(1, length):
            rows, cols = vertices[child]
            parent_rows, parent_cols = vertices[random.randrange(child)]
            if shapes[child][0]:
                zeros.add((rows[0], random.choice(parent_cols)))
            else:
                zeros.add((random.choice(parent_rows), cols[0]))
        board = board_from_edges(negative, zeros)
        remove_stars(board, shapes, vertices, statistics)
        statistics['rooted forest boards'] += 1


if __name__ == '__main__':
    observations = Counter()
    test_local(observations)
    test_global(observations)
    for name, total in observations.items():
        print(f'{name}: {total}')
