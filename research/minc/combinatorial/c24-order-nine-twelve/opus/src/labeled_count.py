#!/usr/bin/env python3
"""Independent count of LABELED matrices in L(n,k) (all, and 0/1 only), by dynamic programming.

State: multiset of column residuals, stored as counts a[v] = #columns whose remaining sum is v.
A row is placed by choosing, for every residual class v, how many of its a[v] columns receive
entry e (0 <= e <= min(v, maxent)); the number of labeled ways is a multinomial coefficient.
Exact Python integers, no symmetry reduction, shares no code with enum.c.

usage: labeled_count.py n k  -> prints total, binary, nonbinary labeled counts
"""
import sys
from functools import lru_cache
from math import comb


def count(n, k, maxent):
    @lru_cache(maxsize=None)
    def f(rows_left, a):
        if rows_left == 0:
            return 1 if all(a[v] == 0 for v in range(1, k + 1)) else 0
        total = 0
        # enumerate distributions class by class
        def rec(v, rem, newa, ways):
            nonlocal total
            if v > k:
                if rem == 0:
                    total += ways * f(rows_left - 1, tuple(newa))
                return
            # distribute a[v] columns of residual v among entry values e = 0..min(v, maxent)
            emax = min(v, maxent)
            def dist(e, left, rem2, na, w):
                if e > emax:
                    if left == 0:
                        rec(v + 1, rem2, na, w)
                    return
                if e == emax:
                    m = left
                    if m * e > rem2:
                        return
                    na2 = list(na); na2[v - e] += m
                    dist(e + 1, 0, rem2 - m * e, na2, w * comb(left, m))
                    return
                for m in range(left + 1):
                    if m * e > rem2:
                        break
                    na2 = list(na); na2[v - e] += m
                    dist(e + 1, left - m, rem2 - m * e, na2, w * comb(left, m))
            dist(0, a[v], rem, newa, ways)

        base = [0] * (k + 1)
        base[0] = a[0]
        rec(1, k, base, 1)
        return total

    a0 = [0] * (k + 1)
    a0[k] = n
    return f(n, tuple(a0))


if __name__ == "__main__":
    n, k = int(sys.argv[1]), int(sys.argv[2])
    tot = count(n, k, k)
    b = count(n, k, 1)
    print(f"LABELED n={n} k={k} total={tot} binary={b} nonbinary={tot - b}")
