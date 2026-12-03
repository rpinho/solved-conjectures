"""Independent checker for the cubic-shore substitution / binary-replacement claims.

Graph model: bipartite multigraph, vertices tagged 'R' or 'C', edges as a list of
(u, v) pairs (repeats = parallel edges).  A *shore* is a graph with one more row
than columns plus an ordered list of 3 port rows (repeats allowed); port 0 is the
subdivided cut edge.  An *exterior* is a graph with one more column than rows plus
3 port columns.  Two independent exact counters are used:
  * cof_dp   : row-by-row DP over column bitmasks (for shore cofactors)
  * ryser    : Ryser inclusion-exclusion on the assembled square biadjacency matrix
"""
from functools import lru_cache
from itertools import permutations, product, combinations
from fractions import Fraction
import random

class G:
    def __init__(self):
        self.side = {}      # vertex -> 'R'/'C'
        self.edges = []     # list of (row, col)
        self.ports = []     # list of port vertices (ordered)
        self._n = 0
    def new(self, s):
        v = self._n; self._n += 1; self.side[v] = s; return v
    def rows(self): return [v for v, s in self.side.items() if s == 'R']
    def cols(self): return [v for v, s in self.side.items() if s == 'C']
    def add(self, a, b):
        if self.side[a] == 'C': a, b = b, a
        assert self.side[a] == 'R' and self.side[b] == 'C'
        self.edges.append((a, b))
    def copy(self):
        h = G(); h.side = dict(self.side); h.edges = list(self.edges)
        h.ports = list(self.ports); h._n = self._n; return h
    def degree(self, v):
        return sum((a == v) + (b == v) for a, b in self.edges) + self.ports.count(v)

def count_pm(rows, cols, edges):
    """# perfect matchings of bipartite multigraph rows x cols (row-by-row DP)."""
    if len(rows) != len(cols): return 0
    ci = {c: i for i, c in enumerate(cols)}
    adj = {r: [] for r in rows}
    for a, b in edges:
        if a in adj and b in ci: adj[a].append(ci[b])   # multiplicity kept
    rows = sorted(rows, key=lambda r: len(adj[r]))
    @lru_cache(None)
    def f(i, used):
        if i == len(rows): return 1
        return sum(f(i + 1, used | 1 << j) for j in adj[rows[i]] if not used >> j & 1)
    return f(0, 0)

def cof(sh):
    """port cofactor vector s_i = #PM(shore - port_i)."""
    R, C = sh.rows(), sh.cols()
    assert len(R) == len(C) + 1
    return tuple(count_pm([r for r in R if r != p], C, sh.edges) for p in sh.ports)

def ryser(M):
    n = len(M)
    if n == 0: return 1
    total = 0
    # Gray-code Ryser
    rowsum = [0] * n; sign_n = (-1) ** n; s = 0; prev = 0
    for k in range(1, 1 << n):
        g = k ^ (k >> 1); diff = g ^ prev; j = diff.bit_length() - 1; prev = g
        add = 1 if g >> j & 1 else -1
        for i in range(n): rowsum[i] += add * M[i][j]
        p = 1
        for x in rowsum:
            p *= x
            if p == 0: break
        total += (-1) ** bin(g).count('1') * p
    return sign_n * total

def check_shore(sh, name=''):
    """row-heavy shore: each row degree 3 counting port stubs, each col degree 3."""
    for v in sh.side: assert sh.degree(v) == 3, (name, v, sh.degree(v))
    assert len(sh.rows()) == len(sh.cols()) + 1

def is_simple(edges): return len(set(edges)) == len(edges)

# ---------------------------------------------------------------- builders
def K32():
    sh = G(); r = [sh.new('R') for _ in range(3)]; c = [sh.new('C') for _ in range(2)]
    for a in r:
        for b in c: sh.add(a, b)
    sh.ports = r[:]; return sh

def from_masks(masks, cap=0):
    """capped square graph from row masks -> (shore with cap removed, ports = cap rows)."""
    n = len(masks); sh = G(); r = [sh.new('R') for _ in range(n)]
    cmap = {}
    for b in range(n):
        if b != cap: cmap[b] = sh.new('C')
    for i, m in enumerate(masks):
        for b in range(n):
            if m >> b & 1:
                if b == cap: sh.ports.append(r[i])
                else: sh.add(r[i], cmap[b])
    return sh

def absorb(sh):
    """double-subdivide cut edge 0 and absorb new col c', row r' into the shore."""
    h = sh.copy(); p0 = h.ports[0]
    c1 = h.new('C'); r1 = h.new('R')
    h.add(p0, c1); h.add(r1, c1); h.add(r1, c1)
    h.ports[0] = r1; return h

def substitute(sh, v, frag, perm=None):
    """replace vertex v of sh by fragment frag (a shore-like graph whose 3 ports are
    the deficient vertices; its 'R' side takes v's side).  v's three incidences
    (edges with multiplicity, then port stubs) go to frag ports in order perm."""
    h = G(); h._n = sh._n; h.side = {u: s for u, s in sh.side.items() if u != v}
    flip = sh.side[v] == 'C'
    m = {}
    for u, s in frag.side.items():
        m[u] = h.new(('C' if s == 'R' else 'R') if flip else s)
    for a, b in frag.edges: h.add(m[a], m[b])
    fports = [m[p] for p in frag.ports]
    if perm is not None: fports = [fports[i] for i in perm]
    inc = 0
    for a, b in sh.edges:
        if a == v or b == v:
            other = b if a == v else a
            h.add(fports[inc], other); inc += 1
        else: h.add(a, b)
    newports = []
    for p in sh.ports:
        if p == v: newports.append(fports[inc]); inc += 1
        else: newports.append(p)
    assert inc == 3, inc
    h.ports = newports
    return h

def assemble(sh, ext, subdivide=False):
    """glue row-heavy shore sh with exterior ext (column-heavy, ports are cols).
    returns square 0/1/2 matrix."""
    side = {}; edges = []; n = 0; mA = {}; mB = {}
    for u, s in sh.side.items(): mA[u] = n; side[n] = s; n += 1
    for u, s in ext.side.items(): mB[u] = n; side[n] = s; n += 1
    edges += [(mA[a], mA[b]) for a, b in sh.edges] + [(mB[a], mB[b]) for a, b in ext.edges]
    for i in range(3):
        x, y = mA[sh.ports[i]], mB[ext.ports[i]]
        if subdivide and i == 0:
            c1 = n; side[n] = 'C'; n += 1; r1 = n; side[n] = 'R'; n += 1
            edges += [(x, c1), (r1, c1), (r1, c1), (r1, y)]
        else: edges.append((x, y))
    R = [v for v in range(n) if side[v] == 'R']; C = [v for v in range(n) if side[v] == 'C']
    ri = {v: i for i, v in enumerate(R)}; ci = {v: i for i, v in enumerate(C)}
    M = [[0] * len(C) for _ in R]
    for a, b in edges: M[ri[a]][ci[b]] += 1
    return M, edges, n

def edge_conn_ge3(edges, n):
    def connected(skip):
        adj = {v: [] for v in range(n)}
        for k, (a, b) in enumerate(edges):
            if k in skip: continue
            adj[a].append(b); adj[b].append(a)
        seen = {0}; st = [0]
        while st:
            u = st.pop()
            for w in adj[u]:
                if w not in seen: seen.add(w); st.append(w)
        return len(seen) == n
    if not connected(()): return False, ()
    for k in range(len(edges)):
        if not connected((k,)): return False, (k,)
    for k, l in combinations(range(len(edges)), 2):
        if not connected((k, l)): return False, (k, l)
    return True, None

def exterior_from_shore(sh):
    """transpose a row-heavy shore into a column-heavy exterior."""
    e = sh.copy(); e.side = {u: ('C' if s == 'R' else 'R') for u, s in sh.side.items()}
    e.edges = [(b, a) for a, b in sh.edges]; return e
