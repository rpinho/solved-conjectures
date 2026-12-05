"""Exact controls for the two-end expansion and the six-cycle comparisons."""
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
    if any(rows[i] & {a, b} for i in (c, d)):
        return None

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
    assert merged[row_index[c]][col_index[a]] == 0
    assert permanent(merged) == permanent(original)

    adjacent = set()
    total = 0
    for col_edge, row_edge in product(incoming, outgoing):
        child = [row.copy() for row in merged]
        for x, y in (col_edge, row_edge):
            child[row_index[x]][col_index[y]] -= 1
        i, j = row_index[col_edge[0]], col_index[row_edge[1]]
        assert [sum(row) for row in child] == [3 - (x == i) for x in range(n-2)]
        assert list(map(sum, zip(*child))) == [3 - (y == j) for y in range(n-2)]
        total += permanent(child)
        if child[i][j]:
            adjacent.add((col_edge, row_edge))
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
    assert len(set(labels)) == len(labels) and set(labels) == adjacent
    return (len(labels), len({left for left, _ in labels}),
            len({right for _, right in labels}),
            any(entry > 1 for row in merged for entry in row))


def controls():
    rng = Random(8624)
    profiles = Counter()
    for n in range(5, 12):
        for _ in range(100):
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
    assert any(k > max(left, right) for k, left, right, _ in profiles)
    assert any(k == 0 for k, *_ in profiles)
    assert any(k >= 6 for k, *_ in profiles)
    assert any(parallel for *_, parallel in profiles)
    print(f"{sum(profiles.values())} exact expansion controls")
    print(f"{sum(v for (k, a, b, _), v in profiles.items() if k > max(a, b))} "
          "controls with repeated labels on both sides")


def comparisons():
    lower = {20: 854}
    for j in range(21, 62):
        lower[j] = (4 * lower[j - 1] + 2) // 3
    assert (9 * Fraction(2849, 1000) - 23)**2 < 7
    expected = {57: 3, 58: 4, 59: 5, 60: 6, 61: 6, 62: 7}
    for line in Path(__file__).with_name("witnesses.txt").read_text().splitlines():
        n, witness, *rows = map(int, line.split())
        assert n == len(rows) and all(r.bit_count() == 3 and 0 < r < 1 << n for r in rows)
        assert all(sum(r >> c & 1 for r in rows) == 3 for c in range(n))
        baseline = lower[n - 3]
        adjacent = (3 * lower[n - 4] + 1) // 2

        def bound(k):
            deficient = (16 * baseline + k * (adjacent - baseline) + 8) // 9
            return min(4 * lower[n - 2], Fraction(2849 * deficient, 1000))

        threshold = expected[n]
        assert bound(threshold - 1) <= witness < bound(threshold)
        print(n, threshold, witness, int(bound(threshold)))


if __name__ == "__main__":
    controls()
    comparisons()
