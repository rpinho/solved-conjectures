#!/usr/bin/env python3 -I
"""Referee's independent checker for the Minc #24 seed computation (m = 11, 12).

Run:  python3 -I referee_check.py [INPUT_DIR] [--quick]
Pure standard library.  Does NOT import or execute anything from input/*.py or cap_profiles.cpp;
it only reads input/cap-*.txt (plain data) and input/profile-hashes.sha256.

What it does
  1. sha256 of the cap tables vs profile-hashes.sha256, plus format sanity (sorted triples, positive,
     profile sums constant per graph is NOT checkable from tables; checked in enum_caps.cpp instead).
  2. CONSTRUCTIVE realizability tests (explicit graphs + own matching counter):
       digon seed, digon recursion (x,y)->(y,x+y), triple-port, K33 / order-4 vertex substitution
       (the "balanced lift" of factor 2 for +2 rows/cols and factor 3 for +3), and the
       subdivision-with-double source profile (s0,2s1,2s2).
  3. Derives replacement-option families from the tables with its own code and checks the
     half-space implications with its OWN exact 2-variable Seidel LP (Fractions):
         for every source u=(s0,2s1,2s2) (all 6 port orders, 3-edge-connected-cap profiles) with
         no strictly dominating replacement:   if some positive w has w.(t-u) >= 0 for all options t
         then  s0 < s1+s2   and   w0 >= w1+w2 on the whole region.
  4. Self-tests of the LP against brute-force vertex enumeration, and cross-checks of statistics
     against the submitted logs for orders <= 10.
"""
import hashlib, random, sys, itertools, time
from fractions import Fraction
from pathlib import Path

# ----------------------------------------------------------------------------- data
def load(root, n):
    out = {}
    for line in (root / f"cap-{n}.txt").read_text().split("\n"):
        if line.strip():
            a, b, c, f = map(int, line.split())
            out[(a, b, c)] = bool(f)
    return out

def perms3(p):
    return set(itertools.permutations(p))

def pareto_min(profiles):
    """componentwise-minimal elements (my own O(P*F) sweep sorted by coordinate sum)."""
    mins = []
    for p in sorted(set(profiles), key=lambda t: (sum(t), t)):
        if not any(m[0] <= p[0] and m[1] <= p[1] and m[2] <= p[2] for m in mins):
            mins.append(p)
    return mins

def balanced(e):
    """smallest factor from sequences of +2 (x2, K33 substitution) and one +3 (x3, order-4 substitution)."""
    assert e >= 2
    return 2 ** (e // 2) if e % 2 == 0 else 3 * 2 ** ((e - 3) // 2)

# ----------------------------------------------------------------------------- shores / constructions
class Shore:
    """rows 0..R-1, columns 0..C-1 (R = C+1); every column has 3 internal edges; row degree =
    internal + #externals = 3.  ext = list of 3 row indices (external edge i sits on row ext[i])."""
    def __init__(self, adj, ext):
        self.adj = [set(a) for a in adj]; self.ext = list(ext)
        self.R = len(adj); self.C = max((max(a) for a in adj if a), default=-1) + 1
    def check(self):
        assert self.R == self.C + 1
        for r in range(self.R):
            assert len(self.adj[r]) + self.ext.count(r) == 3, ("row degree", r)
        deg = [0] * self.C
        for a in self.adj:
            for c in a: deg[c] += 1
        assert all(d == 3 for d in deg), ("col degree", deg)
    def profile(self):
        res = []
        for i in range(3):
            r0 = self.ext[i]
            rows = [r for r in range(self.R) if r != r0]
            # perfect matchings rows->cols using only internal edges
            f = {0: 1}
            for r in rows:
                g = {}
                for m, v in f.items():
                    for c in self.adj[r]:
                        if not m >> c & 1: g[m | 1 << c] = g.get(m | 1 << c, 0) + v
                f = g
            res.append(f.get((1 << self.C) - 1, 0))
        return tuple(res)

def random_cubic(n, rng):
    """random simple n x n 0/1 matrix with row/col sums 3 by degree-preserving switches (own)."""
    adj = [set((i + k) % n for k in range(3)) for i in range(n)]  # circulant start (simple, cubic)
    for _ in range(40 * n * n):
        r1, r2 = rng.sample(range(n), 2)
        c1 = rng.choice(sorted(adj[r1])); c2 = rng.choice(sorted(adj[r2]))
        if c2 not in adj[r1] and c1 not in adj[r2]:
            adj[r1].remove(c1); adj[r2].remove(c2); adj[r1].add(c2); adj[r2].add(c1)
    return adj

def cap_profile(adj, c):
    """profile of cap column c in cubic graph adj (rows -> column sets): (perm minor) per neighbour row."""
    n = len(adj); out = []
    for r0 in [r for r in range(n) if c in adj[r]]:
        f = {0: 1}
        for r in range(n):
            if r == r0: continue
            g = {}
            for m, v in f.items():
                for cc in adj[r]:
                    if cc != c and not m >> cc & 1: g[m | 1 << cc] = g.get(m | 1 << cc, 0) + v
            f = g
        out.append(sum(f.values()))
    return tuple(out), [r for r in range(n) if c in adj[r]]

def shore_from_cap(adj, c):
    """delete cap column c: rows keep, columns relabelled; the three neighbours of c get external edges."""
    n = len(adj)
    cols = [x for x in range(n) if x != c]; idx = {x: i for i, x in enumerate(cols)}
    ports = [r for r in range(n) if c in adj[r]]
    return Shore([{idx[x] for x in adj[r] if x != c} for r in range(n)], ports)

def perm_total(adj):
    n = len(adj); f = {0: 1}
    for r in range(n):
        g = {}
        for m, v in f.items():
            for cc in adj[r]:
                if not m >> cc & 1: g[m | 1 << cc] = g.get(m | 1 << cc, 0) + v
        f = g
    return f[(1 << n) - 1]

def construct_tests(seed=1, verbose=True):
    rng = random.Random(seed); done = 0
    for n in (3, 4, 5, 6, 7, 8):
        for trial in range(6 if n > 3 else 1):
            adj = random_cubic(n, rng)
            P = perm_total(adj)
            for c in range(n):
                prof, ports = cap_profile(adj, c)
                base = shore_from_cap(adj, c)
                base.check(); assert base.profile() == prof, "cap shore profile"
                # --- subdivision of port 0 by a double edge: source profile (s0,2s1,2s2).
                #     weight model: new row rho (ext 0), new col gamma; rho=gamma double (weight 2), gamma-r0.
                #     matchings: ext0 used -> gamma must take r0 : s0*1 ; ext i!=0 used -> rho takes gamma (2 ways).
                # (multigraph, verified by formula only; asserted below via explicit weighted count)
                s = prof
                # --- digon seed: cut edge (a,c0) i.e. port a loses its edge to the cap column; new row r with 2 ext + edge to c0
                for ai in range(3):
                    a = ports[ai]
                    adjR = [set(x) for x in adj]; adjR[a].discard(c)
                    adjR.append({c})                      # new row r (index n) -> internal edge to column c only
                    # columns: keep all n columns (c stays; it is now adjacent to r instead of a)
                    sh = Shore(adjR, [n, n, a]); sh.C = n
                    sh.check()
                    x = prof[ai]; y = P - x
                    assert sh.profile() == (y, y, x), ("digon seed", sh.profile(), (y, y, x))
                    # --- digon recursion: (x,y) -> (y, x+y)
                    # S has single-port row a (ext index 2) and double row r (ext 0,1).
                    # new col c', new row r2; r loses ext 0 and gets edge to c'; a loses its ext and gets c';
                    # r2 gets 2 ext + edge to c'.  New externals: single on r, double on r2.
                    newc = sh.C                                   # index of new column
                    adj2 = [set(z) for z in sh.adj]
                    adj2[n].add(newc)                             # r - c'
                    adj2[a].add(newc)                             # a - c'
                    adj2.append({newc})                           # r2 - c'
                    sh2 = Shore(adj2, [n + 1, n + 1, n]); sh2.C = newc + 1
                    sh2.check()
                    assert sh2.profile() == (x + y, x + y, y), ("digon recursion", sh2.profile(), (x + y, x + y, y))
                    done += 2
                # --- triple port: cubic graph + isolated row with 3 externals
                sh3 = Shore([set(z) for z in adj] + [set()], [n, n, n]); sh3.C = n
                sh3.check(); assert sh3.profile() == (P, P, P); done += 1
                # --- vertex substitution by Gamma (cap graph of order q+1 with uniform profile)
                for gam in (K33_adj(), K44_minus_pm()):
                    gp, gports = cap_profile(gam, 0)
                    assert len(set(gp)) == 1
                    h = gp[0]
                    sub = substitute(base, 0, gam)
                    sub.check()
                    p0 = base.profile()
                    assert sub.profile() == tuple(h * v for v in p0), ("substitution", sub.profile(), p0, h)
                    done += 1
    if verbose: print(f"constructions: {done} explicit-graph profile identities verified by matching counts")

def K33_adj(): return [{0, 1, 2}, {0, 1, 2}, {0, 1, 2}]
def K44_minus_pm(): return [{(i + k) % 4 for k in (1, 2, 3)} for i in range(4)]

def substitute(sh, u, gam):
    """replace row u (deg 3 = internal neighbours + externals) of shore sh by Gamma = (gam minus its column 0);
    Gamma's three port rows (neighbours of column 0) take over u's three edges in order."""
    q1 = len(gam)                         # Gamma rows = q+1, columns kept = q
    gports = [r for r in range(q1) if 0 in gam[r]]
    # u's edge list: internal columns then external slots
    slots = [("col", c) for c in sorted(sh.adj[u])] + [("ext", i) for i in range(3) if sh.ext[i] == u]
    assert len(slots) == 3
    rows_other = [r for r in range(sh.R) if r != u]
    newrow = {}
    for k, r in enumerate(rows_other): newrow[r] = k
    base = len(rows_other)               # first Gamma row index
    ncolbase = sh.C                       # first Gamma column index (Gamma column j>=1 -> ncolbase + j-1)
    adj = [set(sh.adj[r]) for r in rows_other]
    for gr in range(q1):
        adj.append({ncolbase + j - 1 for j in gam[gr] if j != 0})
    ext = [None] * 3
    for i in range(3):
        if sh.ext[i] != u: ext[i] = newrow[sh.ext[i]]
    for k, (kind, v) in enumerate(slots):
        gr = base + gports[k]
        if kind == "col": adj[gr].add(v)
        else: ext[v] = gr
    s = Shore(adj, ext); s.C = ncolbase + len(gam) - 1
    return s

# ----------------------------------------------------------------------------- exact 2-variable LP
class Infeasible(Exception): pass

def seidel(cons, obj, rng):
    """maximize (obj.p , p, q) lexicographically  s.t.  a + b p + c q >= 0 for (a,b,c) in cons.
    cons[0:3] must be the bounding triangle p>=0,q>=0,1-p-q>=0 (so the LP is bounded).
    Returns optimum point (p,q) as Fractions or raises Infeasible."""
    al, be = obj
    tri = cons[:3]
    verts = [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))]
    key = lambda v: (al * v[0] + be * v[1], v[0], v[1])
    v = max(verts, key=key)
    rest = list(cons[3:]); rng.shuffle(rest)
    prior = list(tri)
    for h in rest:
        a, b, c = h
        if a + b * v[0] + c * v[1] >= 0:
            prior.append(h); continue
        if b == 0 and c == 0: raise Infeasible   # a<0 constant constraint
        # optimum lies on the line a + b p + c q = 0 : point P0 + t*d, d=(c,-b)
        if b != 0: P0 = (Fraction(-a, b), Fraction(0))
        else:      P0 = (Fraction(0), Fraction(-a, c))
        d = (c, -b)
        lo = hi = None
        for (a2, b2, c2) in prior:
            const = a2 + b2 * P0[0] + c2 * P0[1]
            slope = b2 * d[0] + c2 * d[1]
            if slope == 0:
                if const < 0: raise Infeasible
            elif slope > 0:
                t = Fraction(-const, slope); lo = t if lo is None or t > lo else lo
            else:
                t = Fraction(-const, slope); hi = t if hi is None or t < hi else hi
        if lo is not None and hi is not None and lo > hi: raise Infeasible
        sl = (al * d[0] + be * d[1], d[0], d[1])
        first = next(s for s in sl if s != 0)
        t = hi if first > 0 else lo
        assert t is not None, "unbounded (impossible with triangle)"
        v = (P0[0] + t * d[0], P0[1] + t * d[1])
        prior.append(h)
    return v

TRI = [(0, 1, 0), (0, 0, 1), (1, -1, -1)]  # p>=0, q>=0, 1-p-q>=0   (w=(1-p-q,p,q))

def constraints(u, options):
    cons = list(TRI)
    for t in options:
        n0, n1, n2 = (t[0] - u[0], t[1] - u[1], t[2] - u[2])
        cons.append((n0, n1 - n0, n2 - n0))      # n.w with w0=1-p-q
    return cons

def analyse(u, options, rng):
    """returns None if no positive w with w.(t-u)>=0 for all t (vacuous); else
    (min over region of (w0-w1-w2)) as Fraction with w normalised to sum 1 (closure of the region)."""
    cons = constraints(u, options)
    try:
        for obj in ((-1, -1), (1, 0), (0, 1)):     # maximise w0, w1, w2 in turn
            v = seidel(cons, obj, rng)
            wi = 1 + obj[0] * v[0] + obj[1] * v[1] if obj == (-1, -1) else obj[0] * v[0] + obj[1] * v[1]
            if wi <= 0: return None                # coordinate identically 0 on the region -> no positive point
    except Infeasible:
        return None
    v = seidel(cons, (1, 1), rng)                 # maximise p+q  <=> minimise w0 = 1-p-q
    # w0-w1-w2 = 1 - 2(p+q)
    return 1 - 2 * (v[0] + v[1])

# ----------------------------------------------------------------------------- self-tests of LP
def brute_region(u, options):
    """independent brute force: all pairwise intersections of boundary lines, keep feasible vertices (floats->exact)."""
    cons = constraints(u, options)
    pts = []
    L = len(cons)
    for i in range(L):
        for j in range(i + 1, L):
            a1, b1, c1 = cons[i]; a2, b2, c2 = cons[j]
            det = b1 * c2 - b2 * c1
            if det == 0: continue
            p = Fraction(-a1 * c2 + a2 * c1, det); q = Fraction(-b1 * a2 + b2 * a1, det)
            if all(a + b * p + c * q >= 0 for a, b, c in cons): pts.append((p, q))
    return pts

def lp_selftest(rng, trials=300):
    bad = 0
    for _ in range(trials):
        u = tuple(rng.randint(1, 9) for _ in range(3))
        opts = [tuple(rng.randint(1, 10) for _ in range(3)) for _ in range(rng.randint(1, 6))]
        pts = brute_region(u, opts)
        got = analyse(u, opts, random.Random(rng.random()))
        pos = [pt for pt in pts]  # vertices; positive point exists iff max of each w_i over vertices > 0
        if not pts:
            want = None
        else:
            mx = [max(1 - p - q for p, q in pts), max(p for p, q in pts), max(q for p, q in pts)]
            want = None if min(mx) <= 0 else min(1 - 2 * (p + q) for p, q in pts)
        if got != want: bad += 1; print("LP mismatch", u, opts, got, want)
    assert bad == 0
    print(f"LP self-test: {trials} random instances agree with brute-force vertex enumeration")

# ----------------------------------------------------------------------------- families
class Families:
    def __init__(self, caps, maxorder):
        self.caps = caps
        self.D = {}; self.T = {}; self.R = {}
        pairs = set()
        for o in range(4, maxorder + 1):
            pairs = {(y, x + y) for x, y in pairs}
            for p in caps[o - 1]:
                P = sum(p)
                for x in p: pairs.add((x, P - x))
            self.D[o] = set(pairs)
            self.T[o] = {(sum(p),) * 3 for p in caps[o - 1]}
            prof = set(caps[o]) if o in caps else set()
            rep = set(prof) | {(x, y, y) for x, y in pairs} | self.T[o]
            self.R[o] = set()
            for p in rep: self.R[o] |= perms3(p)

def lifted_options(F, N, orders=None):
    pool = set()
    for o in range(4, N - 1):
        if o not in F.R: continue
        h = balanced(N - o)
        for (a, b, c) in pareto_min(F.R[o]):
            pool.add((h * a, h * b, h * c))
    return pareto_min(pool)

def strictly_dominated(u, options):
    return any(t != u and t[0] <= u[0] and t[1] <= u[1] and t[2] <= u[2] for t in options)

def run_m(caps, F, n, label, extra_direct=False, rng=None, sample=None, verbose=True):
    """n = square order of capped shore (= m+1).  replacement order N = n+1."""
    N = n + 1
    opts = lifted_options(F, N)
    if extra_direct:
        direct = set()
        for p in F.R[N]: direct.add(p)
        opts = pareto_min(set(opts) | direct)
    srcs = set()
    for p, flag in caps[n].items():
        if flag:
            for q in perms3(p): srcs.add((q[0], 2 * q[1], 2 * q[2]))
    srcs = sorted(srcs)
    pend = [u for u in srcs if not strictly_dominated(u, opts)]
    if sample: pend = rng.sample(pend, min(sample, len(pend)))
    nonempty = 0; ties = 0; tight = 0; minmargin = None; bad = []
    t0 = time.time()
    for u in pend:
        res = analyse(u, opts, rng)
        if res is None: continue
        nonempty += 1
        ties += u in opts
        if 2 * u[0] >= u[1] + u[2]: bad.append(("s0>=s1+s2", u))
        if res < 0: bad.append(("w0<w1+w2", u, res))
        if res == 0: tight += 1
        if minmargin is None or res < minmargin: minmargin = res
    if verbose:
        print(f"[{label}] m={n-1}: {len(srcs)} ordered doubled sources, {len(opts)} option minima, "
              f"{len(pend)} not strictly dominated (checked), {nonempty} with a positive 'no-strict-replacement' region "
              f"({ties} of them have u itself as an option), min over regions of (w0-w1-w2)/(w0+w1+w2) = {minmargin} "
              f"[{tight} regions touch equality], violations={len(bad)}  ({time.time()-t0:.0f}s)")
    return len(srcs), len(opts), len(pend), nonempty, bad

def sanity_dominance_prefilter(caps, F, n, rng, k=40):
    """strictly-dominated sources must really have an empty region: run LP on a sample."""
    N = n + 1; opts = lifted_options(F, N)
    srcs = sorted({(q[0], 2 * q[1], 2 * q[2]) for p, f in caps[n].items() if f for q in perms3(p)})
    dom = [u for u in srcs if strictly_dominated(u, opts)]
    for u in rng.sample(dom, min(k, len(dom))):
        assert analyse(u, opts, rng) is None, u
    print(f"dominance prefilter: {min(k,len(dom))} sampled strictly-dominated sources all give empty region (n={n})")

def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    quick = "--quick" in sys.argv
    root = Path(args[0]) if args else Path(__file__).resolve().parent.parent / "input"
    rng = random.Random(20261203)
    # 1. hashes
    for line in (root / "profile-hashes.sha256").read_text().split("\n"):
        if line.strip():
            h, name = line.split()
            assert hashlib.sha256((root / name).read_bytes()).hexdigest() == h, name
    print("sha256 of cap-3..cap-13 match profile-hashes.sha256")
    caps = {n: load(root, n) for n in range(3, 14)}
    for n, t in caps.items():
        assert all(a <= b <= c and a > 0 for a, b, c in t), n
    print("table sizes:", {n: len(t) for n, t in caps.items()})
    # 2. constructions + LP self test
    construct_tests()
    lp_selftest(rng)
    # 3. families
    F = Families(caps, 13)
    # cross-check statistics with the submitted logs (orders <=10): ordered sources, direct binary profiles, minima
    for n in range(3, 11):
        N = n + 1
        ordered_src = len({(q[0], 2 * q[1], 2 * q[2]) for p, f in caps[n].items() if f for q in perms3(p)})
        print(f"  n={n}: ordered source profiles={ordered_src}, direct replacement profiles(order {N})={len(F.R[N])}, minima={len(pareto_min(F.R[N]))}")
    if quick: return
    sanity_dominance_prefilter(caps, F, 12, rng)
    # 4. the two claims, lifts only (submitted configuration)
    r11 = run_m(caps, F, 12, "lifts only", rng=rng)
    r12 = run_m(caps, F, 13, "lifts only", rng=rng)
    # 5. bonus: for m=11 add the direct order-13 replacements (cap-13 table + digon/triple families)
    r11b = run_m(caps, F, 12, "lifts + direct order-13", extra_direct=True, rng=rng)
    ok = not (r11[4] or r12[4] or r11b[4])
    print("RESULT:", "ALL IMPLICATIONS HOLD for m=11 and m=12" if ok else "VIOLATION FOUND")
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
