"""Exact checks of the row replacement, expansion, and cut characterization."""

from functools import lru_cache
from itertools import combinations, permutations, product


def permanent(board):
    n = len(board)

    @lru_cache(maxsize=None)
    def count(used):
        row = used.bit_count()
        if row == n:
            return 1
        return sum(weight * count(used | (1 << col))
                   for col, weight in enumerate(board[row])
                   if weight and not used & (1 << col))

    return count(0)


def assert_cubic(board):
    assert all(sum(row) == 3 for row in board)
    assert all(sum(col) == 3 for col in zip(*board))


def expand(board, marks):
    n = len(board)
    result = [list(row) + [0] * len(marks) for row in board]
    result.extend([[0] * (n + len(marks)) for _ in marks])
    for vertex, (row, col) in enumerate(marks, n):
        assert result[row][col]
        result[row][col] -= 1
        result[row][vertex] = result[vertex][col] = 1
        result[vertex][vertex] = 2
    assert_cubic(result)
    return result


def replace_row(board, row):
    legs = [col for col, weight in enumerate(board[row]) for _ in range(weight)]
    result = [list(other) + [0, 0] for i, other in enumerate(board) if i != row]
    result.extend([[int(col == leg) for col in range(len(board))] + [1, 1]
                   for leg in legs])
    assert_cubic(result)
    return result


def profile(board, marks):
    labels_for_mark = [marks[:i].count(edge) for i, edge in enumerate(marks)]
    totals = [0, 0, 0]
    for choice in permutations(range(len(board))):
        possibilities = [range(board[row][col]) for row, col in enumerate(choice)]
        for labels in product(*possibilities):
            hits = sum(choice[row] == col and labels[row] == label
                       for (row, col), label in zip(marks, labels_for_mark))
            totals[hits] += 1
    return totals


def check_switch(board, marks):
    avoid, one, both = profile(board, marks)
    old = permanent(expand(board, marks))
    assert old == 4 * avoid + 2 * one + both
    for row in range(len(board)):
        new = permanent(replace_row(board, row))
        assert new == 2 * (avoid + one + both)
        assert old - new == 2 * avoid - both


def simple_boards(n):
    supports = list(combinations(range(n), 3))
    for rows in product(supports, repeat=n):
        if all(sum(col in row for row in rows) == 3 for col in range(n)):
            yield rows


def check_three_cuts(rows):
    n = len(rows)
    edges = {(row, col) for row, support in enumerate(rows) for col in support}
    cut_pairs = set()
    for size in range(1, n):
        for selected in combinations(range(n), size):
            selected = set(selected)
            adjacent = set().union(*(set(rows[row]) for row in selected))
            assert len(adjacent) >= size
            if len(adjacent) == size + 1:
                cut = sorted((row, col) for row, col in edges
                             if row not in selected and col in adjacent)
                assert len(cut) == 3
                cut_pairs.update(combinations(cut, 2))
    matchings = [choice for choice in permutations(range(n))
                 if all(col in rows[row] for row, col in enumerate(choice))]
    compatible = set()
    for choice in matchings:
        compatible.update(combinations(enumerate(choice), 2))
    checked = bad = 0
    for e, f in combinations(sorted(edges), 2):
        if e[0] != f[0] and e[1] != f[1]:
            checked += 1
            assert ((e, f) in compatible) == ((e, f) not in cut_pairs)
            bad += (e, f) in cut_pairs
    return checked, bad


def main():
    switch_checks = 0
    for n in range(3, 6):
        graph_count = pairs = incompatible = 0
        checked_cut_example = False
        for rows in simple_boards(n):
            graph_count += 1
            checked, bad = check_three_cuts(rows)
            pairs += checked
            incompatible += bad
            if n <= 4 or (bad and not checked_cut_example):
                checked_cut_example |= bool(bad)
                board = [[int(col in support) for col in range(n)] for support in rows]
                edges = [(row, col) for row, support in enumerate(rows) for col in support]
                for marks in combinations(edges, 2):
                    check_switch(board, marks)
                    switch_checks += 1
        print(n, graph_count, pairs, incompatible)
    # Preserve a third doubled path while applying the comparison to the other two.
    for third in [(0, 0), (1, 1)]:
        board = expand([[1] * 3 for _ in range(3)], [third])
        remaining = [(row, col) for row in range(3) for col in range(3)
                     if (row, col) != third]
        for marks in combinations(remaining, 2):
            check_switch(board, marks)
            switch_checks += 1
    board = [[2, 1], [1, 2]]
    check_switch(board, ((0, 0), (0, 0)))
    switch_checks += 1
    check_switch([[3]], ((0, 0), (0, 0)))
    switch_checks += 1
    disjoint_k33 = [(0, 1, 2)] * 3 + [(3, 4, 5)] * 3
    assert check_three_cuts(disjoint_k33) == (117, 0)
    example = [[int(col in support) for col in range(5)]
               for support in [(0, 1, 2), (0, 1, 2), (0, 3, 4), (1, 3, 4), (2, 3, 4)]]
    marks = ((2, 0), (3, 1))
    assert profile(example, marks) == [4, 8, 0]
    assert permanent(expand(example, marks)) == 32
    assert permanent(replace_row(example, 0)) == 24
    print("switch profiles", switch_checks)


if __name__ == "__main__":
    main()
