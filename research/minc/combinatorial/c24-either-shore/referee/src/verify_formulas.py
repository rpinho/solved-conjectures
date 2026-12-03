"""Independent check of the boundary-matching formulas by brute-force permanents of real glued graphs.
   per(G)  = a*x0 + b*x1 + c*x2
   per(G') = a*x0 + 2*b*x1 + 2*c*x2    (port 0 subdivided by a new column k, new row rho, double edge k=rho)
   Also checks the C enumerator's cofactor triples against direct minors."""
import random, itertools, sys
from mincl import *
random.seed(20261203)
checked = 0
for nS in range(3, 8):
    for nT in range(3, 8):
        PS = load_profiles(nS); PT = load_profiles(nT)
        for trial in range(40):
            ps = random.choice(PS); pt = random.choice(PT)
            MS = mat_from_rows(ps[4], nS); cS = ps[5]
            # --- check C profile against direct minors (cap column cS) ---
            nb = [r for r in range(nS) if MS[r][cS]]
            assert len(nb) == 3
            def shore_minor(M, n, cap, r):
                return perm([[M[i][j] for j in range(n) if j != cap] for i in range(n) if i != r])
            x = [shore_minor(MS, nS, cS, r) for r in nb]
            assert sorted(x) == [ps[0], ps[1], ps[2]], (x, ps[:3])
            # T: transpose, cap row rT
            MT = mat_from_rows(pt[4], nT); rT = pt[5]  # C 'cap' is a column; transposing gives rows: use as cap ROW of transposed? just use cap column of T and treat T^t
            MTt = [[MT[i][j] for i in range(nT)] for j in range(nT)]  # rows of MTt = columns of MT
            # T shore := MTt with row rT deleted (rows nT-1, cols nT); ports = columns adjacent to row rT
            ports_T = [j for j in range(nT) if MTt[rT][j]]
            y = [perm([[MTt[i][j] for j in range(nT) if j != u] for i in range(nT) if i != rT]) for u in ports_T]
            assert sorted(y) == [pt[0], pt[1], pt[2]]
            sigma = random.sample(range(3), 3)  # S port i glued to T port sigma[i]
            # ---- build glued matrix: rows = S rows (nS) + T rows (nT-1); cols = S cols w/o cap (nS-1) + T cols (nT)
            def build(expand):
                R = nS + (nT - 1) + (1 if expand else 0)
                C = (nS - 1) + nT + (1 if expand else 0)
                G = [[0] * C for _ in range(R)]
                scols = [j for j in range(nS) if j != cS]
                for r in range(nS):
                    for k, j in enumerate(scols): G[r][k] = MS[r][j]
                trows = [i for i in range(nT) if i != rT]
                off_r = nS; off_c = nS - 1
                for k, i in enumerate(trows):
                    for j in range(nT): G[off_r + k][off_c + j] = MTt[i][j]
                kcol = off_c + nT; rho = nS + nT - 1
                for i in range(3):
                    r = nb[i]; u = off_c + ports_T[sigma[i]]
                    if expand and i == 0:
                        G[r][kcol] = 1; G[rho][kcol] = 2; G[rho][u] = 1
                    else:
                        G[r][u] = 1
                return G
            G = build(False); Gx = build(True)
            # sanity: degrees (multi-edges counted) all 3
            for M in (G, Gx):
                assert all(sum(r) == 3 for r in M), "row deg"
                assert all(sum(M[i][j] for i in range(len(M))) == 3 for j in range(len(M[0]))), "col deg"
            yy = [y[sigma[i]] for i in range(3)]   # cofactors (a,b,c) seen by S ports 0,1,2
            a, b, c = yy
            p0 = perm(G); p1 = perm(Gx)
            assert p0 == x[0]*a + x[1]*b + x[2]*c, (p0, x, yy)
            assert p1 == x[0]*a + 2*x[1]*b + 2*x[2]*c, (p1, x, yy)
            checked += 1
print("formulas verified on", checked, "random glued graphs (sizes up to", 7 + 7 - 1 + 1, "rows)")
