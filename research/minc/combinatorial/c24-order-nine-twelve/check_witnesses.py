"""Recompute witness permanents by Ryser's formula and by the defining sum over permutations."""
import sys
from itertools import permutations, combinations


def read(path):
    lines = open(path).read().split("\n")
    n = int(lines[0].split()[0][2:])
    out, i = {}, 1
    while i < len(lines) and lines[i]:
        kind, value = lines[i].split(":")[0], int(lines[i].split("minimum ")[1].split(",")[0])
        out[kind] = (value, [list(map(int, lines[i + 1 + r].split())) for r in range(n)])
        i += n + 1
    return n, out


def ryser(a):
    n = len(a)
    total = 0
    for size in range(1, n + 1):
        for cols in combinations(range(n), size):
            prod = 1
            for row in a:
                prod *= sum(row[c] for c in cols)
            total += (-1) ** (n - size) * prod
    return total


def defining_sum(a):
    n = len(a)
    support = [[c for c in range(n) if a[r][c]] for r in range(n)]
    total = 0

    def go(r, used, prod):
        nonlocal total
        if r == n:
            total += prod
            return
        for c in support[r]:
            if not used >> c & 1:
                go(r + 1, used | 1 << c, prod * a[r][c])

    go(0, 0, 1)  # equals sum over all n! permutations; zero terms skipped
    return total


def brute_sum(a):
    n = len(a)
    total = 0
    for p in permutations(range(n)):
        prod = 1
        for r in range(n):
            prod *= a[r][p[r]]
            if not prod:
                break
        total += prod
    return total


for path in sys.argv[1:]:
    n, data = read(path)
    for kind, (value, a) in data.items():
        k = sum(a[0])
        assert all(sum(r) == k for r in a) and all(sum(r[c] for r in a) == k for c in range(n))
        assert (max(map(max, a)) >= 2) == (kind == "nonbinary")
        r, d = ryser(a), defining_sum(a)
        b = brute_sum(a) if n <= 9 else None
        assert r == d == value and b in (None, value), (kind, value, r, d, b)
        print(f"{path}: {kind} witness margin {k}: reported {value}, Ryser {r}, permutation sum {d}"
              + (f", all {n}! permutations {b}" if b is not None else ""))
