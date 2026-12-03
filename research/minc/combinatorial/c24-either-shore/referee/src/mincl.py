"""Shared exact-integer helpers (pure Python, no third-party deps)."""
import os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'out')

def perm(M):
    """Exact permanent of an integer square matrix (list of rows) by subset DP over columns."""
    n = len(M)
    if n == 0: return 1
    f = {0: 1}
    for r in range(n):
        g = {}
        row = [(c, M[r][c]) for c in range(len(M[r])) if M[r][c]]
        for S, v in f.items():
            for c, w in row:
                b = 1 << c
                if not S & b:
                    g[S | b] = g.get(S | b, 0) + v * w
        f = g
    return sum(f.values())

def load_profiles(n):
    """Rows: (u,v,w,flags,rows_masks,cap,count). flags: 1 any, 2 connected, 4 3-edge-connected."""
    res = []
    with open(os.path.join(OUT, 'prof_n%d.txt' % n)) as fh:
        for line in fh:
            t = line.split()
            u, v, w, fl = map(int, t[:4])
            rows = [int(x, 16) for x in t[4].split(',')]
            res.append((u, v, w, fl, rows, int(t[5]), int(t[6])))
    return res

def mat_from_rows(rows, n):
    return [[(m >> c) & 1 for c in range(n)] for m in rows]
