"""Exact classification of weights (a,b,c) > 0 for which the EXPANDED source shore is at least as cheap as
every binary replacement.   usage: python3 classify.py p
   Source profiles : s' = (x_s0, 2 x_s1, 2 x_s2)  for every attainable 3-edge-connected capped shore (n=p+1)
                     and every labelling s (port s0 is the subdivided one).
   Replacement set Z: all permutations of attainable cofactor triples of simple cubic bipartite n=p+2 shores
                     (variants: 'any' graph, 'conn' connected, '3ec' 3-edge-connected).
   Cost of profile z at weights w: w.z.   Source OK  <=>  w.(z - s') >= 0 for all z in Z.
   Feasible weights = polygon in the simplex w0+w1+w2=1 (exact Fractions)."""
import sys, itertools, json
from fractions import Fraction as F
from math import gcd
from mincl import *

def perms(t): return set(itertools.permutations(t))

def pareto(points):
    pts = sorted(set(points), key=lambda t: (sum(t), t))
    mins = []
    for p in pts:
        if not any(all(m[i] <= p[i] for i in range(3)) for m in mins):
            mins.append(p)
    return mins

def dot(a, b): return sum(x*y for x, y in zip(a, b))

def clip(poly, d):
    """keep {v : d.v >= 0}; poly = list of vertex tuples (Fractions)."""
    if not poly: return []
    f = [dot(d, v) for v in poly]
    out = []
    m = len(poly)
    for i in range(m):
        A, B, fa, fb = poly[i], poly[(i+1) % m], f[i], f[(i+1) % m]
        if fa >= 0: out.append(A)
        if (fa > 0 and fb < 0) or (fa < 0 and fb > 0):
            t = fa/(fa-fb)
            out.append(tuple(A[k] + (B[k]-A[k])*t for k in range(3)))
    ded = []
    for v in out:
        if not ded or ded[-1] != v: ded.append(v)
    if len(ded) > 1 and ded[0] == ded[-1]: ded.pop()
    # drop non-consecutive duplicates
    res = []
    for v in ded:
        if v not in res: res.append(v)
    return res

TRI = [(F(1), F(0), F(0)), (F(0), F(1), F(0)), (F(0), F(0), F(1))]

def region(s, Zpar):
    poly = list(TRI); cut = []
    for z in Zpar:
        d = tuple(z[i]-s[i] for i in range(3))
        if all(x >= 0 for x in d): continue   # z >= s' componentwise: never binding
        before = poly
        poly = clip(poly, d)
        if poly != before: cut.append(d)
        if not poly: break
    return poly, cut

def prim(d):
    g = 0
    for x in d: g = gcd(g, abs(x))
    return tuple(x//g for x in d) if g else d

def infeasible_certificate(s, cutd):
    """Motzkin: no w>0 with D w>=0  <=>  exists y>=0,y!=0, lam>=0 with y + D^T lam = 0.
    Search <=3 vectors among e_i and cutting d's with a nonneg zero combination involving some e_i... Return (lam_by_d, y)."""
    vecs = [('e', i, tuple(1 if j == i else 0 for j in range(3))) for i in range(3)] + [('d', k, d) for k, d in enumerate(cutd)]
    for r in (1, 2, 3):
        for comb in itertools.combinations(range(len(vecs)), r):
            vs = [vecs[i][2] for i in comb]
            # solve sum c_i v_i = 0, c>=0, c!=0
            if r == 1:
                if all(x == 0 for x in vs[0]) : pass
                continue
            if r == 2:
                a, b = vs
                # a*c1 + b*c2 = 0 -> parallel opposite
                sol = None
                for i in range(3):
                    if a[i] != 0 or b[i] != 0:
                        if a[i] == 0 or b[i] == 0: sol = None; break
                if all(a[i]*b[j] == a[j]*b[i] for i in range(3) for j in range(3)):
                    i0 = next(i for i in range(3) if a[i] != 0)
                    if a[i0]*b[i0] < 0: sol = (abs(b[i0]), abs(a[i0]))
                if sol is None: continue
                c = sol
            else:
                a, b, cc = vs
                # null vector of 3x3 matrix [a b cc] (columns) via cross products
                def cross(u, v): return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])
                n1 = cross(b, cc); det = dot(a, n1)
                if det != 0: continue
                # rank 2 -> null vector: use a x b, b x cc, a x cc
                cand = None
                for u, v, idx in ((a, b, (0, 1)), (b, cc, (1, 2)), (a, cc, (0, 2))):
                    nv = cross(u, v)
                    if any(nv): cand = (idx, nv); break
                if cand is None: continue
                # solve c1 a + c2 b + c3 cc = 0 directly by trying c3=1 / elimination via fractions
                import fractions
                M = [[F(vs[j][i]) for j in range(3)] for i in range(3)]
                # null space via gaussian elimination
                piv = []; R = [row[:] for row in M]; rr = 0
                for col in range(3):
                    p = next((i for i in range(rr, 3) if R[i][col] != 0), None)
                    if p is None: continue
                    R[rr], R[p] = R[p], R[rr]
                    R[rr] = [x/R[rr][col] for x in R[rr]]
                    for i in range(3):
                        if i != rr and R[i][col] != 0:
                            R[i] = [x - R[i][col]*y for x, y in zip(R[i], R[rr])]
                    piv.append(col); rr += 1
                free = [c for c in range(3) if c not in piv]
                if len(free) != 1: continue
                fcol = free[0]
                vec = [F(0)]*3; vec[fcol] = F(1)
                for r_i, pc in enumerate(piv): vec[pc] = -R[r_i][fcol]
                if all(x >= 0 for x in vec) : pass
                elif all(x <= 0 for x in vec): vec = [-x for x in vec]
                else: continue
                den = 1
                for x in vec: den = den*x.denominator//gcd(den, x.denominator)
                c = tuple(int(x*den) for x in vec)
            if any(vecs[i][0] == 'e' for i, ci in zip(comb, c) if ci > 0) and any(vecs[i][0] == 'd' for i, ci in zip(comb, c) if ci > 0):
                y = [0, 0, 0]; lam = []
                for i, ci in zip(comb, c):
                    if vecs[i][0] == 'e': y[vecs[i][1]] += ci
                    else: lam.append((cutd[vecs[i][1]], ci))
                return lam, tuple(y)
            if all(vecs[i][0] == 'e' for i, ci in zip(comb, c) if ci > 0): continue
    return None

def convex_dominance_cert(s, lam):
    """lam=[(d,ci)] with d=z-s'. sum ci d <= 0 componentwise (!=0): integer certificate that a convex combination of
       replacement profiles z_i (weights ci) is <= s' coordinatewise with a strict coordinate."""
    tot = tuple(sum(ci*d[k] for d, ci in lam) for k in range(3))
    return tot

def main(p, variants=('any', 'conn', '3ec')):
    X = [(u, v, w) for (u, v, w, fl, *_r) in load_profiles(p+1) if fl & 4]
    Bprof = load_profiles(p+2)
    sources = set()
    for (u, v, w) in X:
        for s in perms((u, v, w)):
            sources.add((s[0], 2*s[1], 2*s[2]))
    sources = sorted(sources)
    res = {'p': p, 'n_source_shore_profiles(sorted)': len(X), 'n_source_expanded_profiles': len(sources), 'variants': {}}
    bit = {'any': 1, 'conn': 2, '3ec': 4}
    for var in variants:
        Zs = [(u, v, w) for (u, v, w, fl, *_r) in Bprof if fl & bit[var]]
        Zall = sorted(set(q for t in Zs for q in perms(t)))
        Zpar = pareto(Zall)
        out = {'n_binary_profiles_sorted': len(Zs), 'n_binary_profiles_labelled': len(Zall), 'n_pareto_labelled': len(Zpar), 'sources': []}
        nonempty_pos = 0
        for s in sources:
            poly, cut = region(s, Zpar)
            rec = {'source': s}
            if not poly:
                rec['status'] = 'EMPTY'
            else:
                cen = tuple(sum(v[k] for v in poly)/len(poly) for k in range(3))
                if min(cen) > 0: rec['status'] = 'POSITIVE_REGION'; nonempty_pos += 1
                else: rec['status'] = 'BOUNDARY_ONLY'
                rec['vertices'] = [tuple(str(x) for x in v) for v in poly]
                # facet constraints: primitive d tight at >=2 distinct vertices
                facets = set()
                for z in Zpar:
                    d = tuple(z[i]-s[i] for i in range(3))
                    if all(x >= 0 for x in d): continue
                    if sum(1 for v in poly if dot(d, v) == 0) >= 2: facets.add(prim(d))
                rec['facet_constraints_d(z-s)'] = sorted(facets)
                # redundancy/validity certificate vs FULL labelled replacement set (not only Pareto)
                den = 1
                for v in poly:
                    for x in v: den = den*x.denominator//gcd(den, x.denominator)
                iv = [tuple(int(x*den) for x in v) for v in poly]       # integer vertices (scaled)
                ok = all(z[0]*v[0]+z[1]*v[1]+z[2]*v[2] >= (s[0]*v[0]+s[1]*v[1]+s[2]*v[2]) for v in iv for z in Zall)
                rec['verified_against_all_labelled_binary_profiles'] = ok
                assert ok
                rec['dim'] = 0 if len(poly) == 1 else (1 if len(poly) == 2 or all(
                    (poly[1][0]-poly[0][0])*(poly[i][1]-poly[0][1]) == (poly[1][1]-poly[0][1])*(poly[i][0]-poly[0][0]) for i in range(2, len(poly))) else 2)
            if rec['status'] != 'POSITIVE_REGION':
                # Motzkin certificate of: no strictly positive weight works
                allcut = [tuple(z[i]-s[i] for i in range(3)) for z in Zpar if not all(z[i]-s[i] >= 0 for i in range(3))]
                cand = cut if cut else allcut
                cert = infeasible_certificate(s, cand) or infeasible_certificate(s, allcut)
                if cert is None:
                    rec['certificate'] = None
                else:
                    lam, y = cert
                    rec['certificate'] = {'sum_c_i*(z_i - s)': convex_dominance_cert(s, lam), 'y': y,
                                          'z_i_with_c_i': [(tuple(d[k]+s[k] for k in range(3)), ci) for d, ci in lam]}
            out['sources'].append(rec)
        out['n_sources_with_positive_region'] = nonempty_pos
        res['variants'][var] = out
    return res

if __name__ == '__main__':
    p = int(sys.argv[1])
    r = main(p)
    json.dump(r, open(os.path.join(OUT, 'classify_p%d.json' % p), 'w'), indent=1, default=str)
    for var, o in r['variants'].items():
        print(p, var, 'binary labelled', o['n_binary_profiles_labelled'], 'pareto', o['n_pareto_labelled'],
              'sources', len(o['sources']), 'with positive region', o['n_sources_with_positive_region'])
