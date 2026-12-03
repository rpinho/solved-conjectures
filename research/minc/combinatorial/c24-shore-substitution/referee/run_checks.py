import random
from itertools import product, permutations, combinations
from shore import *

A_MASKS = (11, 13, 21, 22, 26)   # complement of C10
B_MASKS = (11, 21, 21, 14, 26)   # complement of C4+C6
A = from_masks(A_MASKS); B = from_masks(B_MASKS)
def say(*a):
    print(*a)

# --- graph class of the two cap graphs
for nm, masks in (('A', A_MASKS), ('B', B_MASKS)):
    rows = [{b for b in range(5) if m >> b & 1} for m in masks]
    M = [[1 if b in r else 0 for b in range(5)] for r in rows]
    edges = [(i, 5 + b) for i, r in enumerate(rows) for b in r]
    ok3, cut = edge_conn_ge3(edges, 10)
    say(f'{nm}: rowsums', [sum(r) for r in M], 'colsums', [sum(M[i][j] for i in range(5)) for j in range(5)],
        'simple', is_simple(edges), 'per(Ryser)', ryser(M), '3-edge-conn', ok3,
        'cap cofactors', cof(from_masks(masks)))
    # every cap choice and transposed (column-fragment) cofactors
    allc = []
    for cap in range(5): allc.append(cof(from_masks(masks, cap)))
    MT = [[M[i][j] for i in range(5)] for j in range(5)]
    masksT = [sum(MT[j][i] << i for i in range(5)) for j in range(5)]
    allr = [cof(from_masks(masksT, cap)) for cap in range(5)]
    say(f'   cofactors for each cap column {allc}; each cap row {allr}')
fA, fB = cof(A), cof(B)

# --- seed K_{3,2}
S = K32(); check_shore(S); s = cof(S); X = absorb(S)
say('K32 cofactors', s, ' absorbed (expanded) profile', cof(X), ' predicted', (s[0], 2*s[1], 2*s[2]))

# --- all binary replacements of size 4 rows x 3 cols
def binary_replacements(nr, nc):
    res = []
    for ports in product(range(nr), repeat=3):
        need = [3 - ports.count(r) for r in range(nr)]
        if min(need) < 0: continue
        # enumerate 0/1 matrices with row sums need, col sums 3
        def rec(i, colrem, rowsets):
            if i == nr:
                if all(c == 0 for c in colrem): yield list(rowsets)
                return
            for cs in combinations(range(nc), need[i]):
                if all(colrem[c] > 0 for c in cs):
                    cr = list(colrem)
                    for c in cs: cr[c] -= 1
                    yield from rec(i + 1, cr, rowsets + [cs])
        for rs in rec(0, [3] * nc, []):
            sh = G(); R = [sh.new('R') for _ in range(nr)]; C = [sh.new('C') for _ in range(nc)]
            for i, cs in enumerate(rs):
                for c in cs: sh.add(R[i], C[c])
            sh.ports = [R[p] for p in ports]
            res.append(sh)
    return res
reps = binary_replacements(4, 3)
vecs = sorted({cof(r) for r in reps})
vecs_distinct = sorted({cof(r) for r in reps if len(set(r.ports)) == 3})
say('4x3 binary replacements:', len(reps), 'cofactor vectors', vecs)
say('   with distinct port endpoints only:', vecs_distinct)
target = (s[0], 2*s[1], 2*s[2])
def dot(a, b): return sum(x*y for x, y in zip(a, b))
# weak descent everywhere? strict somewhere/nowhere? scan rational grid
worst = None
for w in product(range(1, 9), repeat=3):
    m = min(dot(v, w) for v in vecs); t = dot(target, w)
    assert m <= t
    md = min(dot(v, w) for v in vecs_distinct)
    if m == t and worst is None: worst = w
say('K32: weak descent at every grid w (via', [v for v in vecs if v == target], '); no strict descent e.g. at w =', worst,
    '; distinct-port-only replacements fail weak descent at w=(3,1,1):',
    min(dot(v, (3,1,1)) for v in vecs_distinct), '>', dot(target, (3,1,1)))

# --- Part 1: balanced substitution scales profile, incl. port-carrying vertices
def all_subs(sh, frag, verts, rng, k):
    h = sh
    for _ in range(k):
        cands = [v for v in h.side]
        v = rng.choice(cands)
        h = substitute(h, v, frag, perm=rng.sample(range(3), 3))
    return h
rng = random.Random(1)
for trial in range(40):
    k = rng.randint(1, 3)
    h = S; prod_f = 1
    log = []
    for _ in range(k):
        v = rng.choice(list(h.side)); log.append((h.side[v], v in h.ports))
        h = substitute(h, v, B, perm=rng.sample(range(3), 3)); prod_f *= 4
    check_shore(h)
    assert len(set(h.ports)) == 3
    c = cof(h); assert c == tuple(prod_f * x for x in s), (c, prod_f)
    assert cof(absorb(h)) == tuple(prod_f * x for x in target)
say('Part1: 40 random iterated balanced (B) substitutions into K32 incl. port rows and columns: profile scales exactly by 4^k')

# lift of the coincident-port replacement (2,4,4) and every other 4x3 replacement by B at every vertex
cnt = 0
for r in reps:
    base = cof(r)
    for v in r.side:
        for perm in permutations(range(3)):
            h = substitute(r, v, B, perm); check_shore(h)
            assert cof(h) == tuple(4 * x for x in base); cnt += 1
say(f'Part1/2: B attached at every vertex of every 4x3 replacement with every port order ({cnt} cases): cofactors = 4*base exactly')

# --- Part 2: unbalanced A (4,5,4) >= 4 with strict
res = []
for v in S.side:
    for perm in permutations(range(3)):
        h = substitute(S, v, A, perm); check_shore(h)
        c = cof(h); tgt = (c[0], 2*c[1], 2*c[2])
        res.append((S.side[v], perm, c, tgt))
        assert all(x >= 4*y for x, y in zip(c, s)) and c != tuple(4*y for y in s)
        lift = (8, 16, 16)   # = 4*(2,4,4)
        assert all(x >= y for x, y in zip(tgt, lift)) and tgt != lift   # strict for every w>0
say('Part2: A substituted in K32 (each vertex, each port order) gives profiles',
    sorted({r[2] for r in res}), '; expanded targets', sorted({r[3] for r in res}),
    'all dominate lifted replacement (8,16,16) coordinatewise with a strict coordinate')

# iterated mixed substitution with A or B anywhere
for trial in range(30):
    h = S; Bprod = 1; usedA = False
    for _ in range(rng.randint(1, 3)):
        frag = rng.choice([A, B]); usedA |= frag is A
        h = substitute(h, rng.choice(list(h.side)), frag, rng.sample(range(3), 3)); Bprod *= 4
    c = cof(h); tgt = (c[0], 2*c[1], 2*c[2]); lift = tuple(Bprod * x for x in target)
    assert all(x >= y for x, y in zip(tgt, lift))
    if usedA: assert tgt != lift
say('Part2: 30 random iterated A/B substitutions: expanded target >= 4^k*(2,4,4), strict whenever A used')

# --- Part 3: full-graph permanents by Ryser (separate recurrence)
exteriors = {'K23': exterior_from_shore(K32()), 'A^T': exterior_from_shore(A), 'B^T': exterior_from_shore(B)}
cases = []
X1 = substitute(S, S.ports[0], A, (0, 1, 2))                 # A at port row carrying subdivided edge
X2 = substitute(S, [v for v in S.side if S.side[v] == 'C'][0], A, (1, 0, 2))  # A at a column
dbl = [r for r in reps if cof(r) == (2, 4, 4)][0]
for xn, Xs in (('K32', S), ('K32[A@port0]', X1), ('K32[A@col]', X2)):
    for en, E in exteriors.items():
        Mg, eg, ng = assemble(Xs, E)
        Ms, es, ns = assemble(Xs, E, subdivide=True)
        t = cof(exterior_from_shore(E))  # exterior cofactors (transpose back)
        cs = cof(Xs)
        pg, ps = ryser(Mg), ryser(Ms)
        assert pg == dot(cs, t) and ps == dot((cs[0], 2*cs[1], 2*cs[2]), t)
        # replacement shore: dbl for K32; dbl with B at the doubled vertex otherwise
        if xn == 'K32': Rp = dbl
        else:
            Rp = substitute(dbl, dbl.ports[1], B, (0, 1, 2)) if xn.endswith('port0]') else substitute(dbl, [v for v in dbl.side if dbl.side[v]=='C'][0], B, (0,1,2))
        Mr, er, nr = assemble(Rp, E)
        pr = ryser(Mr)
        cub = all(sum(row) == 3 for row in Mr) and all(sum(Mr[i][j] for i in range(len(Mr))) == 3 for j in range(len(Mr)))
        c3G, _ = edge_conn_ge3(eg, ng); c3R, cutR = edge_conn_ge3(er, nr)
        say(f'  {xn:13s} | ext {en:3s} t={t} | n(G)={len(Mg)} per(G)={pg} | n(G\')={len(Ms)} per(G\')={ps} | '
            f'replacement n={len(Mr)} per={pr} simple={is_simple(er)} cubic={cub} 3ec={c3R} G 3ec={c3G} | {"strict" if pr < ps else ("equal" if pr == ps else "WORSE")}')
