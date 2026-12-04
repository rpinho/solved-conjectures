"""Enumerate small simple cubic cores and replay the two double-edge switches."""

from collections import Counter
from itertools import combinations, permutations


def permanent(rows):
    counts = {0: 1}
    for row in rows:
        next_counts = Counter()
        for used, count in counts.items():
            for column in row:  # Repeated entries are distinct edge copies.
                bit = 1 << column
                if not used & bit:
                    next_counts[used | bit] += count
        counts = next_counts
    return sum(counts.values())


def switch(rows, first, second, joint):
    order = len(rows)
    result = [list(row) for row in rows] + [[], []]
    for index, (row, column) in enumerate((first, second)):
        added = order + index
        result[row].remove(column)
        result[row].append(added)
        result[added].extend([column, order, order + 1] if joint else [column, added, added])
    assert all(len(row) == 3 for row in result)
    assert Counter(column for row in result for column in row) == {
        column: 3 for column in range(order + 2)
    }
    return result


def through(rows, row, column):
    restricted = rows.copy()
    restricted[row] = [column]
    return permanent(restricted)


def check():
    cases = Counter()
    for order in (3, 4):
        # At order three the only core is K3,3. At order four the
        # complement of a simple cubic board is a permutation matrix.
        missing = permutations(range(order)) if order == 4 else [(-1,) * order]
        for omitted in missing:
            rows = [[c for c in range(order) if c != omitted[r]] for r in range(order)]
            edges = [(r, c) for r, row in enumerate(rows) for c in row]
            for first, second in combinations(edges, 2):
                a, x = first
                b, y = second
                if a == b:
                    case = "row"
                    (third,) = set(rows[a]) - {x, y}
                    gap = 2 * through(rows, a, third)
                elif x == y:
                    case = "column"
                    (third,) = {r for r, row in enumerate(rows) if x in row} - {a, b}
                    gap = 2 * through(rows, third, x)
                elif y in rows[a] and x in rows[b]:
                    case = "opposite"
                    (third_a,) = set(rows[a]) - {x, y}
                    (third_b,) = set(rows[b]) - {x, y}
                    gap = through(rows, a, third_a) + through(rows, b, third_b)
                else:
                    continue
                original = switch(rows, first, second, joint=False)
                replacement = switch(rows, first, second, joint=True)
                assert all(len(set(row)) == 3 for row in replacement)
                assert permanent(original) - permanent(replacement) == gap >= 2
                cases[case] += 1
    assert set(cases) == {"row", "column", "opposite"}
    print("Strict comparisons by case:", dict(cases))


if __name__ == "__main__":
    check()
