"""Exact two-end expansion and six-cycle checks for one four-cycle."""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random


def permanent(board):
    counts = {0: 1}
    for row in board:
        next_counts = Counter()
        for used, count in counts.items():
            for column, multiplicity in enumerate(row):
                bit = 1 << column
                if multiplicity and not used & bit:
                    next_counts[used | bit] += count * multiplicity
        counts = next_counts
    return counts.get((1 << len(board)) - 1, 0)


def check_expansion(rows, s, t):
    n = len(rows)
    a, b = sorted(rows[s] - {t})
    c, d = [i for i in range(n) if i != s and t in rows[i]]
    central_edges = [(i, j) for i in (c, d) for j in rows[i] & {a, b}]
    if len(central_edges) != 1:
        return None
    central, = central_edges

    original = [[int(y in row and (x, y) != (s, t)) for y in range(n)]
                for x, row in enumerate(rows)]
    keeps_rows = [i for i in range(n) if i not in (s, d)]
    keeps_cols = [i for i in range(n) if i not in (t, b)]
    row_index = {i: k for k, i in enumerate(keeps_rows)}
    col_index = {i: k for k, i in enumerate(keeps_cols)}
    row_index[d] = row_index[c]
    col_index[b] = col_index[a]
    merged = [[0] * (n - 2) for _ in range(n - 2)]
    incoming = []
    outgoing = []
    for x, row in enumerate(original):
        for y, present in enumerate(row):
            if not present or x == s or y == t:
                continue
            i, j = row_index[x], col_index[y]
            merged[i][j] += 1
            if y in (a, b):
                incoming.append((x, y))
            if x in (c, d):
                outgoing.append((x, y))
    assert len(incoming) == len(outgoing) == 4
    assert merged[row_index[c]][col_index[a]] == 1
    assert permanent(merged) == permanent(original)

    adjacent = set()
    cubic = 0
    total = 0
    for col_edge, row_edge in product(incoming, outgoing):
        child = [row.copy() for row in merged]
        for x, y in {col_edge, row_edge}:
            child[row_index[x]][col_index[y]] -= 1
        total += permanent(child)
        if col_edge == row_edge:
            assert col_edge == central
            assert all(sum(row) == 3 for row in child)
            assert list(map(sum, zip(*child))) == [3] * (n - 2)
            cubic += 1
            continue
        i, j = row_index[col_edge[0]], col_index[row_edge[1]]
        assert [sum(row) for row in child] == [3 - (x == i) for x in range(n-2)]
        assert list(map(sum, zip(*child))) == [3 - (y == j) for y in range(n-2)]
        if child[i][j]:
            assert child[i][j] == 1
            adjacent.add((col_edge, row_edge))
    assert cubic == 1
    assert total == 9 * permanent(original)

    # Enumerate paths directly in the original graph, independent of child construction.
    labels = []
    for y in rows[s] - {t}:
        for x in range(n):
            if x == s or y not in rows[x]:
                continue
            for z in rows[x] - {y, t}:
                for w in range(n):
                    if w not in (s, x) and {z, t} <= rows[w]:
                        labels.append(((x, y), (w, z)))
    assert len(set(labels)) == len(labels) and set(labels) <= adjacent
    extra = set()
    for col_edge, row_edge in labels:
        if col_edge == central:
            extra.add((central, (central[0], row_edge[1])))
        if row_edge == central:
            extra.add(((col_edge[0], central[1]), central))
    assert extra.isdisjoint(labels)
    assert set(labels) | extra == adjacent
    return len(labels), len(extra)


def controls():
    rng = Random(8724)
    profiles = Counter()
    for n in range(5, 12):
        for _ in range(180):
            p = list(range(n))
            q = p.copy()
            rng.shuffle(p)
            rng.shuffle(q)
            rows = [frozenset((i, p[i], q[i])) for i in range(n)]
            if any(len(row) != 3 for row in rows):
                continue
            for s, row in enumerate(rows):
                for t in sorted(row):
                    profile = check_expansion(rows, s, t)
                    if profile is not None:
                        profiles[profile] += 1
    assert sum(profiles.values()) > 200
    assert any(mixed == 2 for _, mixed in profiles)
    assert any(k > 0 and mixed == 0 for k, mixed in profiles)
    assert (0, 0) in profiles
    print(f"{sum(profiles.values())} exact expansion controls")
    print(f"{sum(count for (_, mixed), count in profiles.items() if mixed)} "
          "controls with six-cycles sharing the four-cycle's middle edge")


def comparisons():
    lower = {20: 854}
    for j in range(21, 62):
        lower[j] = (4 * lower[j - 1] + 2) // 3
    assert (9 * Fraction(2849, 1000) - 23)**2 < 7
    expected = {59: 1, 60: 2, 61: 2, 62: 3}
    for line in Path(__file__).with_name("witnesses.txt").read_text().splitlines():
        n, witness, *rows = map(int, line.split())
        assert n == len(rows) and all(r.bit_count() == 3 and 0 < r < 1 << n for r in rows)
        assert all(sum(r >> c & 1 for r in rows) == 3 for c in range(n))
        baseline = lower[n - 3]
        adjacent = (3 * lower[n - 4] + 1) // 2

        regular = (3 * baseline + 1) // 2
        assert adjacent > baseline

        def bound(weight):
            deficient = (regular + (15 - weight) * baseline + weight * adjacent + 8) // 9
            return min(4 * lower[n - 2], Fraction(2849 * deficient, 1000))

        threshold = expected[n]
        assert bound(threshold - 1) <= witness < bound(threshold)
        print(n, threshold, witness, int(bound(threshold)))


if __name__ == "__main__":
    controls()
    comparisons()
