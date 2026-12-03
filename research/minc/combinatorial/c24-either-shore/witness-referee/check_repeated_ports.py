#!/usr/bin/env python3
"""Brute-force check of the repeated-port completeness reduction.

Run:  python3 -I check_repeated_ports.py [NMAX]      (default NMAX = 7; 8 takes ~2 min)

Side A (direct): enumerate every binary (0/1) shore with n+1 rows, n columns,
all column sums 3, and repeated ports:
  * 2+1 case: row D has row sum 1 (two ports), row S has row sum 2 (one port);
    profile (c_S, c_D, c_D) with c_r = perm(shore minus row r).
  * 3 case:   row D has row sum 0, profile (P,P,P).
Side B (reduction): independently enumerate simple cubic square 0/1 matrices of
order m <= n; for each edge f take (X0,Y0) = (#PM through f, #PM avoiding f)
and apply T(x,y) = (y, x+y) exactly n-m times.  The 3 case uses P = perm(H), m = n.

The script asserts set(A) == set(B) for every n <= NMAX.  It also checks, for
each sampled shore, the forward map and the suppression identity instance by
instance, and reports which profiles need disconnected square graphs.

Symmetry breaking (both sides): only row/column permutations that preserve the
port structure are quotiented out, and profiles are invariant under these.
"""
import sys
from itertools import combinations

sys.setrecursionlimit(10000)


# ------------------------------------------------------------ permanents
def minors(rows, n):
    """rows: list of column bitmasks (square n x n).  Returns (perm, M) with
    M[(r,c)] = permanent of the minor deleting row r and column c (for 1-entries)."""
    full = (1 << n) - 1
    f = [dict() for _ in range(n + 1)]
    f[0][0] = 1
    for i in range(n):
        fi, nxt = f[i], f[i + 1]
        for S, v in fi.items():
            avail = rows[i] & ~S
            while avail:
                b = avail & -avail
                avail ^= b
                nxt[S | b] = nxt.get(S | b, 0) + v
    g = [dict() for _ in range(n + 1)]
    g[n][0] = 1
    for i in range(n - 1, -1, -1):
        gi, nxt = g[i + 1], g[i]
        for S, v in gi.items():
            avail = rows[i] & ~S
            while avail:
                b = avail & -avail
                avail ^= b
                nxt[S | b] = nxt.get(S | b, 0) + v
    P = f[n].get(full, 0)
    M = {}
    for r in range(n):
        m = rows[r]
        while m:
            b = m & -m
            m ^= b
            c = b.bit_length() - 1
            tot = 0
            gr = g[r + 1]
            for S, v in f[r].items():
                if S & b:
                    continue
                w = gr.get(full & ~S & ~b, 0)
                if w:
                    tot += v * w
            M[(r, c)] = tot
    return P, M


def perm_rows(rows, n):
    f = {0: 1}
    for i in range(n):
        nf = {}
        for S, v in f.items():
            avail = rows[i] & ~S
            while avail:
                b = avail & -avail
                avail ^= b
                nf[S | b] = nf.get(S | b, 0) + v
        f = nf
    return f.get((1 << n) - 1, 0)


def perm_multi(A):
    """Permanent of a small integer matrix (list of lists), Laplace with memo."""
    n = len(A)
    memo = {}

    def rec(i, used):
        if i == n:
            return 1
        key = (i, used)
        if key in memo:
            return memo[key]
        t = 0
        for j in range(n):
            if A[i][j] and not used >> j & 1:
                t += A[i][j] * rec(i + 1, used | 1 << j)
        memo[key] = t
        return t

    return rec(0, 0)


def connected(rows, n, nr=None):
    nr = n if nr is None else nr
    seen_r, seen_c = {0}, set()
    st = [("r", 0)]
    while st:
        k, x = st.pop()
        if k == "r":
            for c in range(n):
                if rows[x] >> c & 1 and c not in seen_c:
                    seen_c.add(c)
                    st.append(("c", c))
        else:
            for r in range(nr):
                if rows[r] >> x & 1 and r not in seen_r:
                    seen_r.add(r)
                    st.append(("r", r))
    return len(seen_r) == nr and len(seen_c) == n


# ------------------------------------------------------------ enumeration
def fill(prefix, rest_sums, cap, n, sorted_from, out):
    """Append rows with given sums; rows at index >= sorted_from (all sum 3)
    are kept in non-increasing mask order.  cap = remaining column capacity."""
    i = len(prefix)
    if not rest_sums:
        if all(x == 0 for x in cap):
            out(prefix)
        return
    remaining_rows = len(rest_sums)
    if any(x > remaining_rows for x in cap):
        return
    s = rest_sums[0]
    cols = [c for c in range(n) if cap[c] > 0]
    bound = prefix[-1] if (i > sorted_from and prefix) else None
    for comb in combinations(cols, s):
        m = 0
        for c in comb:
            m |= 1 << c
        if bound is not None and m > bound:
            continue
        for c in comb:
            cap[c] -= 1
        prefix.append(m)
        fill(prefix, rest_sums[1:], cap, n, sorted_from, out)
        prefix.pop()
        for c in comb:
            cap[c] += 1


def squares(n, cb):
    """All simple cubic n x n 0/1 matrices up to row/column permutation
    (with repetitions): row 0 fixed to the top three columns, other rows
    non-increasing.  Every isomorphism class is hit."""
    if n < 3:
        return
    top = (1 << n) - (1 << (n - 3))
    cap = [3] * n
    for c in range(n - 3, n):
        cap[c] -= 1
    fill([top], [3] * (n - 1), cap, n, 0, cb)


def shores_21(n, cb):
    """Binary shores, rows D(sum1)=row0, S(sum2)=row1, others sum 3 sorted.
    Columns normalised: D -> column 0; S -> {0,1} or {1,2}."""
    if n < 2:
        return
    for Smask in (0b11, 0b110):
        if Smask >> n:  # needs columns
            continue
        cap = [3] * n
        cap[0] -= 1
        for c in range(n):
            if Smask >> c & 1:
                cap[c] -= 1
        fill([1, Smask], [3] * (n - 1), cap, n, 2, cb)


# ------------------------------------------------------------ checks
def T(x, y, t):
    for _ in range(t):
        x, y = y, x + y
    return x, y


def main():
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 7

    # Side B ingredients: (X0,Y0) per simple cubic square graph of order m
    base = {}       # m -> set of (X0,Y0)
    base_conn = {}  # m -> set from connected graphs only
    perms = {}      # m -> set of permanents
    perms_conn = {}
    for m in range(1, NMAX + 1):
        B, Bc, P, Pc = set(), set(), set(), set()
        cnt = [0]

        def cb(rows, m=m):
            cnt[0] += 1
            p, M = minors(rows, m)
            con = connected(rows, m)
            P.add(p)
            if con:
                Pc.add(p)
            for (r, c), x in M.items():
                B.add((x, p - x))
                if con:
                    Bc.add((x, p - x))

        squares(m, cb)
        base[m], base_conn[m], perms[m], perms_conn[m] = B, Bc, P, Pc
        print("order %d: %d square representatives, %d (X0,Y0) pairs, perms %s"
              % (m, cnt[0], len(B), sorted(P)), flush=True)

    ok = True
    for n in range(2, NMAX + 1):
        # ---------------- side A: direct shores (2+1)
        A, Aconn = set(), set()
        stats = {"shores": 0, "double": 0}

        def cb(rows, n=n):
            stats["shores"] += 1
            D, S = rows[0], rows[1]
            # c_S: delete row S (index 1); c_D: delete row D (index 0)
            cS = perm_rows([rows[0]] + rows[2:], n)
            cD = perm_rows(rows[1:], n)
            A.add((cS, cD))
            if connected(rows, n, n + 1):
                Aconn.add((cS, cD))
            # forward map instance check: G = delete D, add e = S-v
            v = D.bit_length() - 1
            G = [[(r >> c) & 1 for c in range(n)] for r in rows[1:]]
            G[0][v] += 1
            Gm = G
            X = perm_multi([[Gm[i][j] for j in range(n) if j != v]
                            for i in range(1, n)])  # through the copy e
            Y = perm_multi(Gm) - X                   # avoiding that copy
            assert (X, Y) == (cS, cD), (rows, X, Y, cS, cD)
            if Gm[0][v] == 2:
                stats["double"] += 1
                # suppression: S's other column a, v's other row b
                a = [j for j in range(n) if j != v and Gm[0][j]]
                b = [i for i in range(1, n) if Gm[i][v]]
                assert len(a) == 1 and len(b) == 1
                a, b = a[0], b[0]
                H = [[Gm[i][j] for j in range(n) if j != v]
                     for i in range(1, n)]
                bi, aj = b - 1, a - (1 if a > v else 0)
                H[bi][aj] += 1
                # H is simple or its only double is at (b,a)
                for i in range(n - 1):
                    for j in range(n - 1):
                        assert H[i][j] <= (2 if (i, j) == (bi, aj) else 1)
                Xp = perm_multi([[H[i][j] for j in range(n - 1) if j != aj]
                                 for i in range(n - 1) if i != bi])
                Yp = perm_multi(H) - Xp
                assert (X, Y) == (Yp, Xp + Yp)

        shores_21(n, cb)
        # ---------------- side B
        Bset = set()
        for m in range(3, n + 1):
            for (x, y) in base[m]:
                Bset.add(T(x, y, n - m))
        Bconn = set()
        for m in range(3, n + 1):
            for (x, y) in base_conn[m]:
                Bconn.add(T(x, y, n - m))
        eq = A == Bset
        eqc = Aconn == Bconn
        ok &= eq and eqc
        print("n=%d 2+1: %d shores (%d with S-v double after reduction), "
              "%d profiles; reduction gives %d; equal=%s; "
              "connected-only reduction misses %d; connected shores == "
              "connected-graph reduction: %s"
              % (n, stats["shores"], stats["double"], len(A), len(Bset), eq,
                 len(A - Bconn), eqc), flush=True)
        if not eq:
            print("   only direct:", sorted(A - Bset)[:20])
            print("   only reduction:", sorted(Bset - A)[:20])
        if A - Bconn:
            print("   need disconnected graphs, e.g.", sorted(A - Bconn)[:6])
        # ---------------- 3-on-one-row: rest is a simple cubic square of order n
        A3 = set()
        if n >= 3:
            squares(n, lambda rows: A3.add(perm_rows(rows, n)))
        eq3 = A3 == perms.get(n, set())
        ok &= eq3
        print("n=%d 3-on-row: %d values of P; connected-only misses %d"
              % (n, len(A3), len(A3 - perms_conn.get(n, set()))), flush=True)

    print("ALL SETS EQUAL" if ok else "MISMATCH FOUND")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
