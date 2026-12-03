#!/usr/bin/env python3
"""Independent checker for the Minc Conjecture 24 cubic-permanent brief.

Exact integer arithmetic only.  Run:  python3 -I check_c24.py
Every claim is asserted; the script exits non-zero if any check fails.

Conventions
  * A matrix is a list of rows; each row is a dict {column: multiplicity}.
  * Row masks: bit j (least-significant = column 0) set  <=>  entry 1 in column j.
  * Rows and columns are the two colour classes of the bipartite (multi)graph;
    the permanent counts perfect matchings (with multiplicity for the double edge).
"""
import itertools
import random
import sys
from collections import deque


# ---------------------------------------------------------------- utilities
def bits(m):
    return [j for j in range(m.bit_length()) if m >> j & 1]


def from_masks(masks):
    return [{j: 1 for j in bits(m)} for m in masks]


def ncols(M):
    return 1 + max(c for row in M for c in row)


def transpose(M, nc=None):
    nc = ncols(M) if nc is None else nc
    T = [dict() for _ in range(nc)]
    for r, row in enumerate(M):
        for c, w in row.items():
            T[c][r] = w
    return T


def submatrix(M, drop_rows=(), drop_cols=()):
    nc = ncols(M)
    keep_c = [c for c in range(nc) if c not in set(drop_cols)]
    idx = {c: k for k, c in enumerate(keep_c)}
    out = []
    for r, row in enumerate(M):
        if r in set(drop_rows):
            continue
        out.append({idx[c]: w for c, w in row.items() if c in idx})
    return out, len(keep_c)


def to_masks(M):
    out = []
    for row in M:
        m = 0
        for c, w in row.items():
            assert w == 1, "to_masks only for 0/1 rows"
            m |= 1 << c
        out.append(m)
    return out


# ------------------------------------------------------- permanent: method 1
def perm_frontier(M, nc, order=None):
    """Row-by-row DP; state = set of used columns that still have unprocessed
    neighbours.  A column whose last neighbouring row has been processed must
    already be used, otherwise the partial matching is discarded."""
    n = len(M)
    if n != nc:
        return 0
    order = list(range(n)) if order is None else order
    last = {}
    for step, r in enumerate(order):
        for c in M[r]:
            last[c] = step
    if len(last) < nc:
        return 0
    states = {0: 1}
    for step, r in enumerate(order):
        closing = [c for c in M[r] if last[c] == step]
        new = {}
        for used, cnt in states.items():
            for c, w in M[r].items():
                if used >> c & 1:
                    continue
                u = used | (1 << c)
                ok = True
                for cc in closing:
                    if not (u >> cc & 1):
                        ok = False
                        break
                    u &= ~(1 << cc)
                if ok:
                    new[u] = new.get(u, 0) + cnt * w
        # columns closed at this step but not adjacent to r cannot exist
        states = new
        if not states:
            return 0
    assert set(states) <= {0}
    return states.get(0, 0)


def bfs_order(M, nc):
    """A different row order (BFS on the bipartite graph) for method 2."""
    T = transpose(M, nc)
    seen, order = set(), []
    for s in range(len(M)):
        if s in seen:
            continue
        q = deque([s])
        seen.add(s)
        while q:
            r = q.popleft()
            order.append(r)
            for c in sorted(M[r]):
                for r2 in sorted(T[c]):
                    if r2 not in seen:
                        seen.add(r2)
                        q.append(r2)
    return order


# ------------------------------------------------------- permanent: method 2
def perm_columns(M, nc):
    """Column-wise frontier DP on the transpose in BFS order."""
    if len(M) != nc:
        return 0
    T = transpose(M, nc)
    return perm_frontier(T, len(M), bfs_order(T, len(M)))


# ------------------------------------------------------- permanent: method 3
def perm_ryser(M, nc):
    n = len(M)
    if n != nc:
        return 0
    A = [[row.get(c, 0) for c in range(n)] for row in M]
    total = 0
    for S in range(1, 1 << n):
        cols = [c for c in range(n) if S >> c & 1]
        p = 1
        for i in range(n):
            s = sum(A[i][c] for c in cols)
            if s == 0:
                p = 0
                break
            p *= s
        if p:
            total += (-1) ** (n - len(cols)) * p
    return (-1) ** n * total


def perm(M, nc, ryser_limit=14):
    a = perm_frontier(M, nc)
    b = perm_columns(M, nc)
    assert a == b, (a, b)
    if len(M) <= ryser_limit:
        c = perm_ryser(M, nc)
        assert a == c, (a, c)
    return a


# --------------------------------------------------- edge connectivity tools
def edge_list(M):
    """Undirected multigraph edges: row r -> vertex ('r',r), col c -> ('c',c)."""
    E = []
    for r, row in enumerate(M):
        for c, w in row.items():
            E += [(("r", r), ("c", c))] * w
    return E


def connected(V, E, skip=()):
    adj = {v: [] for v in V}
    for k, (u, v) in enumerate(E):
        if k in skip:
            continue
        adj[u].append(v)
        adj[v].append(u)
    start = next(iter(V))
    seen = {start}
    st = [start]
    while st:
        u = st.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                st.append(v)
    return len(seen) == len(V)


def maxflow_unit(V, E, s, t):
    """Edmonds-Karp on the undirected multigraph (each edge capacity 1 both ways)."""
    cap = {}
    adj = {v: set() for v in V}
    for u, v in E:
        cap[(u, v)] = cap.get((u, v), 0) + 1
        cap[(v, u)] = cap.get((v, u), 0) + 1
        adj[u].add(v)
        adj[v].add(u)
    flow = 0
    while True:
        par = {s: None}
        q = deque([s])
        while q and t not in par:
            u = q.popleft()
            for v in adj[u]:
                if v not in par and cap[(u, v)] > 0:
                    par[v] = u
                    q.append(v)
        if t not in par:
            return flow
        v = t
        while par[v] is not None:
            u = par[v]
            cap[(u, v)] -= 1
            cap[(v, u)] += 1
            v = u
        flow += 1


def edge_connectivity(M, nc):
    V = [("r", r) for r in range(len(M))] + [("c", c) for c in range(nc)]
    E = edge_list(M)
    s = V[0]
    return min(maxflow_unit(V, E, s, t) for t in V[1:]), V, E


def no_cut_below_3_bruteforce(V, E):
    m = len(E)
    if not connected(V, E):
        return False
    for i in range(m):
        if not connected(V, E, {i}):
            return False
    for i, j in itertools.combinations(range(m), 2):
        if not connected(V, E, {i, j}):
            return False
    return True


# ===================================================================== build
LEFT_MASKS = [768, 192, 48, 896, 524, 266, 161, 82, 69, 38, 25]
SEED_MASKS = [96, 80, 12, 82, 44, 41, 19, 7]
BLOCK_MASKS = [273, 7, 194, 56, 296, 196, 132, 259, 48]
NBLOCKS = 2


def degrees(M, nc):
    rd = [sum(row.values()) for row in M]
    cd = [0] * nc
    for row in M:
        for c, w in row.items():
            cd[c] += w
    return rd, cd


def build_left():
    L = from_masks(LEFT_MASKS)
    nc = ncols(L)
    rd, cd = degrees(L, nc)
    assert (len(L), nc) == (11, 10)
    assert rd == [2, 2, 2] + [3] * 8, rd
    assert cd == [3] * nc, cd
    return L, nc  # ports: rows 0,1,2


def build_exterior():
    seed = from_masks(SEED_MASKS)
    sr, sc = len(seed), ncols(seed)
    assert (sr, sc) == (8, 7)
    srd, scd = degrees(seed, sc)
    assert srd == [2, 2, 2] + [3] * 5 and scd == [3] * sc, (srd, scd)
    X = transpose(seed, sc)           # 7 rows x 8 columns, port columns 0,1,2
    nr, nc = sc, sr
    blk = from_masks(BLOCK_MASKS)
    brd, bcd = degrees(blk, 9)
    assert brd == [3] * 6 + [2, 3, 2], brd
    assert bcd == [3, 3, 3, 2, 3, 3, 2, 3, 3], bcd
    # the two internal edges into column 0
    old_rows = sorted(r for r in range(nr) if 0 in X[r])
    assert old_rows == [5, 6], old_rows
    for r in old_rows:
        del X[r][0]
    # chain: old rows -> (col3, col6) of block 1; block rows (6, 8) -> (col3, col6)
    # of the next block; last block's rows (6, 8) -> exterior column 0.
    sources = [(r, None) for r in old_rows]  # (row index in X)
    for b in range(NBLOCKS):
        roff, coff = len(X), nc
        for row in blk:
            X.append({coff + c: w for c, w in row.items()})
        nc += 9
        for (r, _), c_in in zip(sources, (3, 6)):
            X[r][coff + c_in] = 1
        sources = [(roff + 6, None), (roff + 8, None)]
    for r, _ in sources:
        X[r][0] = 1
    nr = len(X)
    rd, cd = degrees(X, nc)
    assert (nr, nc) == (25, 26)
    assert rd == [3] * nr, rd
    assert cd[:3] == [2, 2, 2] and cd[3:] == [3] * (nc - 3), cd
    return X, nc  # ports: columns 0,1,2


def join(L, lnc, X, xnc, subdivide=True):
    """Rows: L rows, X rows, [r'].  Columns: L cols, X cols, [c'].
    Port i joins L-row i to X-column i; port 0 optionally subdivided as
    Lrow0 - c' = r' - Xcol0 with the c'r' edge doubled."""
    lr = len(L)
    M = [dict(row) for row in L] + [{lnc + c: w for c, w in row.items()} for row in X]
    nc = lnc + xnc
    for i in range(3):
        if i == 0 and subdivide:
            cprime, rprime = nc, len(M)
            nc += 1
            M[0][cprime] = 1
            M.append({lnc + 0: 1, cprime: 2})
        else:
            M[i][lnc + i] = 1
    assert len(M) == nc
    rd, cd = degrees(M, nc)
    assert rd == [3] * nc and cd == [3] * nc, "core must be cubic"
    return M, nc


def binary_shore(k, pick=lambda cols: cols[0]):
    """Row-heavy cap-deleted K3,3 (3 port rows x 2 columns, all ones) with k
    column insertions; returns the transposed (column-heavy) shore with port
    columns 0,1,2."""
    S = [{0: 1, 1: 1} for _ in range(3)]
    nc = 2
    for _ in range(k):
        v = pick(list(range(nc)))
        nbrs = [r for r in range(len(S)) if v in S[r]]
        assert len(nbrs) == 3
        new_cols = [v, nc, nc + 1]
        nc += 2
        for r, c in zip(nbrs, new_cols):   # old edges, one to each new column
            del S[r][v]
            S[r][c] = 1
        for _ in range(2):                 # two new rows joined to all three
            S.append({c: 1 for c in new_cols})
    rd, cd = degrees(S, nc)
    assert rd == [2, 2, 2] + [3] * (len(S) - 3) and cd == [3] * nc
    T = transpose(S, nc)
    return T, len(S)


def port_cofactors_rows(L, nc):
    return [perm(*submatrix(L, drop_rows=[i])) for i in range(3)]


def port_cofactors_cols(X, nc):
    return [perm(*submatrix(X, drop_cols=[i])) for i in range(3)]


# ===================================================================== main
def main():
    out = []
    say = lambda *a: (print(*a), out.append(" ".join(str(x) for x in a)))

    L, lnc = build_left()
    X, xnc = build_exterior()
    say("left shore  : %d rows x %d cols, ports rows 0,1,2" % (len(L), lnc))
    say("exterior    : %d rows x %d cols, ports cols 0,1,2" % (len(X), xnc))
    say("exterior row masks:", to_masks(X))

    # port-count formula (edge count of a shore): 3R - pR = 3C - pC
    for name, M, nc, pR, pC in (("left", L, lnc, 3, 0), ("exterior", X, xnc, 0, 3)):
        R = len(M)
        assert 3 * R - pR == 3 * nc - pC == sum(len(r) for r in M)
        say("%-8s pR - pC = %d = 3(R-C) = %d" % (name, pR - pC, 3 * (R - nc)))

    a = port_cofactors_rows(L, lnc)
    b = port_cofactors_cols(X, xnc)
    say("left port cofactors     a =", a, " a0 vs a1+a2:", a[0], a[1] + a[2])
    say("exterior port cofactors b =", b, " b0 vs b1+b2:", b[0], b[1] + b[2])

    # suppressed core (direct port joins)
    S, snc = join(L, lnc, X, xnc, subdivide=False)
    pS = perm(S, snc)
    assert pS == sum(x * y for x, y in zip(a, b))
    say("suppressed core %dx%d permanent = %d = sum a_i b_i" % (len(S), snc, pS))
    say("suppressed core row masks:", to_masks(S))

    # full core with digon-subdivided port 0
    F, fnc = join(L, lnc, X, xnc, subdivide=True)
    pF = perm(F, fnc)
    assert pF == a[0] * b[0] + 2 * (a[1] * b[1] + a[2] * b[2])
    say("full core %dx%d permanent = %d = a0 b0 + 2(a1 b1 + a2 b2)" % (len(F), fnc, pF))

    # 3-edge-connectivity of the suppressed core
    lam, V, E = edge_connectivity(S, snc)
    simple = all(w == 1 for row in S for w in row.values())
    brute = no_cut_below_3_bruteforce(V, E)
    assert lam == 3 and brute and simple
    say("suppressed core: simple cubic bipartite, |V|=%d |E|=%d, edge connectivity = %d"
        " (max-flow), no 1- or 2-edge cut (brute force): %s" % (len(V), len(E), lam, brute))
    lamF, VF, EF = edge_connectivity(F, fnc)
    say("(for reference: digon-subdivided core has edge connectivity %d)" % lamF)

    # binary replacement: multiplier per insertion
    for k in range(0, 5):
        T, tnc = binary_shore(k)
        cof = port_cofactors_cols(T, tnc)
        assert cof == [2 ** (k + 1)] * 3, (k, cof)
    rng = random.Random(24)
    for trial in range(5):  # insertion site does not matter
        k = rng.randint(1, 6)
        T, tnc = binary_shore(k, pick=lambda cols: rng.choice(cols))
        assert port_cofactors_cols(T, tnc) == [2 ** (k + 1)] * 3
    say("binary insertion multiplier = 2 exactly (checked k=0..4 and random sites)")

    # Corrected replacement (follow-up brief): same order as the 37x37 expanded
    # board, whole left 11x10 shore kept, replacement is 27 rows x 26 cols in
    # construction orientation (3x2 + 2 per insertion => k = 12), i.e. 26 x 27
    # column-heavy; ports on construction rows 0,1,2; all 26 columns internal.
    # Glued directly (no second subdivision of port zero).
    k = 12
    assert (3 + 2 * k, 2 + 2 * k) == (27, 26)
    B, bnc = binary_shore(k)
    assert (len(B), bnc) == (26, 27), (len(B), bnc)
    Bc = transpose(B, bnc)  # construction orientation
    crd, ccd = degrees(Bc, len(B))
    assert (len(Bc), len(B)) == (27, 26)
    assert crd == [2, 2, 2] + [3] * 24 and ccd == [3] * 26, (crd, ccd)
    beta = port_cofactors_cols(B, bnc)
    assert beta == [2 ** 13] * 3, beta
    say("replacement: %d insertions -> %d x %d construction (%d x %d column-heavy),"
        " 26 internal cols, port cofactors %s" % (k, len(Bc), len(B), len(B), bnc, beta))
    R, rn = join(L, lnc, B, bnc, subdivide=False)
    assert rn == fnc == 37
    rrd, rcd = degrees(R, rn)
    assert rrd == [3] * rn and rcd == [3] * rn
    assert all(w == 1 for row in R for w in row.values())
    pR = perm(R, rn)
    assert pR == 2 ** 13 * sum(a)
    lamR, VR, ER = edge_connectivity(R, rn)
    assert lamR == 3 and no_cut_below_3_bruteforce(VR, ER)
    say("left + replacement: %dx%d simple cubic, edge conn %d, perm = %d = 2^13 * %d"
        % (rn, rn, lamR, pR, sum(a)))
    assert pR < pF
    say("compare with expanded board %d: replacement LOWER by %d (ratio %d/%d)"
        % (pF, pF - pR, pR, pF))

    # the deduction: abstract check over all orderings of a finite grid
    # Shore X failing (X as source, other shore Y as exterior) implies
    #   x0 < x1 + x2  and  y0 >= y1 + y2.
    # If both fail: a0 < a1+a2 (A source) and a0 >= a1+a2 (A exterior when B is
    # source) -- contradiction.  Exhaustive check on a small grid:
    for A3 in itertools.product(range(4), repeat=3):
        for B3 in itertools.product(range(4), repeat=3):
            failA_allowed = A3[0] < A3[1] + A3[2] and B3[0] >= B3[1] + B3[2]
            failB_allowed = B3[0] < B3[1] + B3[2] and A3[0] >= A3[1] + A3[2]
            assert not (failA_allowed and failB_allowed)
    say("deduction: 'both shores fail' forces a0 < a1+a2 and a0 >= a1+a2 -> impossible (verified)")
    say("ALL CHECKS PASSED")
    with open("check_c24.out", "w") as f:
        f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
