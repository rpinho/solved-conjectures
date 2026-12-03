#!/usr/bin/env python3
"""Standalone exact check of the 'splice at the marked cap edge' extension.

Everything is computed from explicit bipartite (multi)graphs by exact
permanents (bitmask DP over columns, Python integers).  No profile formula is
trusted: every claimed identity is compared with a direct permanent.

Conventions
-----------
* A board is a bipartite multigraph: rows, cols, Counter{(row, col): mult}.
* An L-type shore has |rows| = |cols| + 1 and three port ROWS (labels 0,1,2,
  possibly coincident in a replacement).  Capping adds one column joined to the
  ports by labelled edges; profile s_i = perm(shore minus port_i row).
* An R-type shore has |cols| = |rows| + 1 and three port COLS.
* Cut edge i joins L.port[i] to R.port[i].
* "Strict replacement" = binary replacement with permanent strictly SMALLER
  than the source with the double (minimum-permanent direction).  This is the
  only reading consistent with the stated seed property: (3,3,3) beats
  (2,4,4) iff w0 < w1 + w2.

Run:  python3 -I splice_check.py
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("  FAIL:", msg)
    return cond


# ---------------------------------------------------------------- permanents
def perm(rows, cols, E):
    rows, cols = list(rows), list(cols)
    assert len(rows) == len(cols), (len(rows), len(cols))
    ci = {c: k for k, c in enumerate(cols)}
    adj = []
    for r in rows:
        adj.append([(ci[c], m) for (rr, c), m in E.items() if rr == r and c in ci and m])
    dp = {0: 1}
    for r_adj in adj:
        nd = {}
        for mask, v in dp.items():
            for k, m in r_adj:
                if not mask >> k & 1:
                    nm = mask | 1 << k
                    nd[nm] = nd.get(nm, 0) + v * m
        dp = nd
    return sum(dp.values())


def remove_one(seq, x):
    seq = list(seq)
    seq.remove(x)
    return seq


class Shore:
    """kind 'L': ports are rows; kind 'R': ports are cols."""

    def __init__(self, kind, rows, cols, E, ports):
        self.kind, self.rows, self.cols = kind, list(rows), list(cols)
        self.E, self.ports = Counter(E), list(ports)
        if kind == "L":
            assert len(self.rows) == len(self.cols) + 1
        else:
            assert len(self.cols) == len(self.rows) + 1

    def profile(self):
        if self.kind == "L":
            return tuple(perm(remove_one(self.rows, p), self.cols, self.E) for p in self.ports)
        return tuple(perm(self.rows, remove_one(self.cols, p), self.E) for p in self.ports)

    def transpose(self):
        E = Counter({(c, r): m for (r, c), m in self.E.items()})
        return Shore("R" if self.kind == "L" else "L", self.cols, self.rows, E, self.ports)


def is_simple_cubic(rows, cols, E):
    deg = Counter()
    for (r, c), m in E.items():
        if m != 1:
            return False
        deg[r] += 1
        deg[c] += 1
    return all(deg[v] == 3 for v in list(rows) + list(cols))


# ---------------------------------------------------------------- gadgets
def k33(tag):
    rows = [f"{tag}r{i}" for i in range(3)]
    cols = [f"{tag}c{j}" for j in range(3)]
    return rows, cols, Counter({(r, c): 1 for r in rows for c in cols})


def seed_L(tag):
    """K3,3 capped shore: K3,3 minus one column. Profile (2,2,2)."""
    rows = [f"{tag}P{i}" for i in range(3)]
    cols = [f"{tag}C{j}" for j in range(2)]
    return Shore("L", rows, cols, {(r, c): 1 for r in rows for c in cols}, rows)


def seed_R(tag):
    return seed_L(tag).transpose()


def splice(sh, H, f):
    """Splice H at cap edge 0 of shore sh: delete f=(hr,hc) of H, join the old
    near endpoint of label 0 to the opposite-colour endpoint of f, the other
    endpoint of f becomes the new label-0 port (= new edge to the old cap)."""
    Hr, Hc, HE = H
    hr, hc = f
    HE = Counter(HE)
    assert HE[(hr, hc)] == 1
    del HE[(hr, hc)]
    E = Counter(sh.E)
    E.update(HE)
    p0 = sh.ports[0]
    if sh.kind == "L":          # p0 is a row: p0 -- hc stays inside, hr is new port
        E[(p0, hc)] += 1
        new_port = hr
    else:                       # p0 is a col: hr -- p0 inside, hc is new port
        E[(hr, p0)] += 1
        new_port = hc
    return Shore(sh.kind, sh.rows + Hr, sh.cols + Hc, E, [new_port] + sh.ports[1:])


def board(L, R, double=True):
    """Full board; if double, cut edge 0 is subdivided u - a = b - v."""
    rows, cols = L.rows + R.rows, L.cols + R.cols
    E = Counter(L.E)
    E.update(R.E)
    for i in (1, 2):
        E[(L.ports[i], R.ports[i])] += 1
    if double:
        rows, cols = rows + ["b"], cols + ["a"]
        E[(L.ports[0], "a")] += 1
        E[("b", "a")] += 2
        E[("b", R.ports[0])] += 1
    else:
        E[(L.ports[0], R.ports[0])] += 1
    return rows, cols, E


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def old_vec(s):
    return (s[0], 2 * s[1], 2 * s[2])


# --------------------------------------------- seed binary replacements (4x3)
def matrices(row_sums, ncols, col_sums):
    """All 0/1 matrices with given row/col sums (rows as tuples of col sets)."""
    out = []

    def rec(i, rem, acc):
        if i == len(row_sums):
            if all(x == 0 for x in rem):
                out.append(tuple(acc))
            return
        for S in combinations(range(ncols), row_sums[i]):
            if all(rem[j] > 0 for j in S):
                r2 = list(rem)
                for j in S:
                    r2[j] -= 1
                rec(i + 1, r2, acc + [frozenset(S)])
    rec(0, list(col_sums), [])
    return out


def seed_replacements(tag):
    """All binary replacements of (K3,3 seed shore + {a,b}): 4 rows x 3 cols,
    near rows n=(n0,n1,n2) may coincide, row i interior degree 3-#labels."""
    reps = []
    for near in product(range(4), repeat=3):
        lab = Counter(near)
        rs = [3 - lab[i] for i in range(4)]
        for M in matrices(rs, 3, [3, 3, 3]):
            rows = [f"{tag}q{i}" for i in range(4)]
            cols = [f"{tag}k{j}" for j in range(3)]
            E = {(rows[i], cols[j]): 1 for i in range(4) for j in M[i]}
            reps.append((near, M, Shore("L", rows, cols, E, [rows[n] for n in near])))
    return reps


# ---------------------------------------------------------------- main checks
def main():
    print("== 0. H = K3,3, f = (r0,c0)")
    H1 = k33("H1")
    f1 = ("H1r0", "H1c0")
    x = perm(remove_one(H1[0], "H1r0"), remove_one(H1[1], "H1c0"), H1[2])
    y = perm(*H1) - x
    print(f"  x={x} y={y}")
    check((x, y) == (2, 4), "K33 x,y")

    s_seed = seed_L("L").profile()
    print("== 1. seed profile", s_seed)
    check(s_seed == (2, 2, 2), "seed profile")

    # seed replacement given in the task
    near = (0, 3, 3)
    M = (frozenset({0, 1}), frozenset({0, 1, 2}), frozenset({0, 1, 2}), frozenset({2}))
    rows = [f"Sq{i}" for i in range(4)]
    cols = [f"Sk{j}" for j in range(3)]
    Qtask = Shore("L", rows, cols, {(rows[i], cols[j]): 1 for i in range(4) for j in M[i]},
                  [rows[n] for n in near])
    print("  task replacement profile", Qtask.profile())
    check(Qtask.profile() == (2, 4, 4), "task replacement profile")

    reps = seed_replacements("S")
    prof = Counter(r[2].profile() for r in reps)
    print(f"  all {len(reps)} seed replacements (4x3, coincident near rows allowed);"
          f" profile multiset: {dict(sorted(prof.items()))}")

    # ------------------------------------------------------------------
    for name, spl_L, spl_R in [("single splice (L only)", True, False),
                               ("double splice (both shores)", True, True)]:
        print(f"\n== 2. example: {name}")
        L = seed_L("L")
        R = seed_R("R")
        H2 = k33("H2")
        f2 = ("H2r0", "H2c0")
        if spl_L:
            L = splice(L, H1, f1)
        if spl_R:
            R = splice(R, H2, f2)
        s, w = L.profile(), R.profile()
        print(f"  L profile s={s}  R profile w={w}")
        check(s == (x * 2, y * 2, y * 2) if spl_L else s == (2, 2, 2), "L profile formula")
        check(w == ((x * 2, y * 2, y * 2) if spl_R else (2, 2, 2)), "R profile formula")
        # bare board sanity: simple cubic, perm = s.w
        br, bc, bE = board(L, R, double=False)
        check(is_simple_cubic(br, bc, bE), "board simple cubic")
        check(perm(br, bc, bE) == dot(s, w), "tight cut: perm = s.w")
        # source with double
        sr, sc, sE = board(L, R, double=True)
        P_src = perm(sr, sc, sE)
        print(f"  source permanent (with double) = {P_src};  (s0,2s1,2s2).w = {dot(old_vec(s), w)}")
        check(P_src == dot(old_vec(s), w), "old count formula")
        # double placed instead on the OLD cut edge p0--H1c0 (inside 2-edge chain)
        if spl_L:
            E2 = Counter(bE)
            E2[("LP0", "H1c0")] -= 1
            E2 += Counter({("LP0", "a"): 1, ("b", "a"): 2, ("b", "H1c0"): 1})
            P_alt = perm(br + ["b"], bc + ["a"], +E2)
            print(f"  same double on old-cut edge p0-h: permanent {P_alt}")
            check(P_alt == P_src, "double position inside 2-edge chain irrelevant to count")

        rho = Fraction(x, y)
        for side in ("L", "R"):
            if side == "L":
                A, B, sA_seed, splicedA, Hs = L, R, (2, 2, 2), spl_L, (H1, f1)
            else:   # transpose: R becomes an L-type shore
                A, B, sA_seed, splicedA, Hs = R.transpose(), L.transpose(), (2, 2, 2), spl_R, (k33("H2"), f2[::-1])
                # transposed H2: rows/cols swap; rebuild K33 with swapped roles
                Hr, Hc, HE = k33("H2")
                Hs = (Hc, Hr, Counter({(c, r): 1 for (r, c) in HE})), ("H2c0", "H2r0")
            sA, wA = A.profile(), B.profile()
            oldA = dot(old_vec(sA), wA)
            check(oldA == P_src, f"{side}: old count matches source")
            best = None
            n_strict = n_tie = 0
            liftprof = Counter()
            for near, M, Q in seed_replacements("Z"):
                q = Q.profile()
                Ql = splice(Q, *Hs) if splicedA else Q
                ql = Ql.profile()
                expect = (x * q[0], y * q[1], y * q[2]) if splicedA else q
                check(ql == expect, f"{side}: lifted profile {near} {q} -> {ql}")
                # validity of the lifted replacement as a full binary board
                rr, rc, rE = board(Ql, B, double=False)
                check(is_simple_cubic(rr, rc, rE), f"{side}: lifted board simple cubic {near}")
                check(len(rr) == len(sr) and len(rc) == len(sc), "vertex counts match source")
                P_rep = perm(rr, rc, rE)
                check(P_rep == dot(ql, wA), f"{side}: replacement perm = q.w")
                liftprof[ql] += 1
                if P_rep < P_src:
                    n_strict += 1
                elif P_rep == P_src:
                    n_tie += 1
                if best is None or P_rep < best[0]:
                    best = (P_rep, near, M, ql)
            sp = "lifted " if splicedA else ""
            print(f"  side {side} absorbs double: s={sA} w={wA}; {sp}replacement profiles "
                  f"{dict(sorted(liftprof.items()))}")
            print(f"    strict {n_strict}, tie {n_tie}, of {sum(liftprof.values())};"
                  f" best permanent {best[0]} < {P_src}? {best[0] < P_src}"
                  f"  (near rows {best[1]}, rows {[sorted(r) for r in best[2]]}, profile {best[3]})")
            # claimed inequalities, as they would read on failure
            r_ = rho if splicedA else Fraction(1)
            print(f"    rho={r_}: s0 < rho(s1+s2)? {sA[0] < r_ * (sA[1] + sA[2])};"
                  f"  w0 >= (w1+w2)/rho? {wA[0] >= (wA[1] + wA[2]) / r_}"
                  f"  -> failure conditions {'consistent' if wA[0] >= (wA[1]+wA[2])/r_ else 'violated, so a strict replacement must exist'}")

        # the specific task replacement, lifted
        if spl_L:
            Ql = splice(Qtask, H1, f1)
            ql = Ql.profile()
            rr, rc, rE = board(Ql, R, double=False)
            print(f"  task replacement lifted: profile {ql}, permanent {perm(rr, rc, rE)} vs source {P_src}"
                  f" ({'TIE' if perm(rr, rc, rE) == P_src else 'differs'})")

    # ------------------------------------------------------------------
    print("\n== 3. lifted board == seed replacement seen across the OLD cut")
    L = splice(seed_L("L"), H1, f1)
    R = seed_R("R")
    near, M, Q = seed_replacements("Z")[0]
    Ql = splice(Q, H1, f1)
    a = board(Ql, R, double=False)
    Rbig = Shore("R", R.rows + H1[0], R.cols + H1[1], Counter(R.E) + Counter(H1[2]) - Counter({f1: 1}), R.ports)
    Rbig.E[("H1r0", R.ports[0])] += 1
    Rbig.ports = ["H1c0"] + R.ports[1:]
    b = board(Q, Rbig, double=False)
    check(a[2] == b[2], "identical edge sets")
    print(f"  identical edge sets: {a[2] == b[2]};  exterior across old cut has profile "
          f"{Rbig.profile()} = (x w0, y w1, y w2)")

    # ------------------------------------------------------------------
    print("\n== 4. coincident near endpoints at the spliced label")
    for near, M, Q in seed_replacements("C"):
        if near[0] in (near[1], near[2]):
            q = Q.profile()
            ql = splice(Q, H1, f1).profile()
            check(ql == (x * q[0], y * q[1], y * q[2]), "parallel-cap lift")
    print("  all seed replacements with label 0 sharing its near row lift with profile (x q0, y q1, y q2)")

    # ------------------------------------------------------------------
    print("\n== 5. x <= y is NOT automatic: an edge of a simple cubic bipartite graph with x > y")
    # Seed K3,3 shore spliced at cap edge 1 twice and cap edge 2 once, glued to K3,3 seed.
    S = seed_L("G")
    for k, lab in enumerate([1, 1, 2]):
        S.ports[0], S.ports[lab] = S.ports[lab], S.ports[0]
        Hr, Hc, HE = k33(f"G{k}")
        S = splice(S, (Hr, Hc, HE), (f"G{k}r0", f"G{k}c0"))
        S.ports[0], S.ports[lab] = S.ports[lab], S.ports[0]
    Rg = seed_R("GR")
    gr, gc, gE = board(S, Rg, double=False)
    check(is_simple_cubic(gr, gc, gE), "x>y example simple cubic")
    e = (S.ports[0], Rg.ports[0])
    xg = perm(remove_one(gr, e[0]), remove_one(gc, e[1]), gE)
    yg = perm(gr, gc, gE) - xg
    print(f"  graph on {len(gr)}+{len(gc)} vertices, edge {e}: x={xg}, y={yg}, x>y: {xg > yg}")

    # ------------------------------------------------------------------
    print("\n== 6. balanced vertex substitution interleaved (K3,3 minus a row, profile (2,2,2))")

    def substitute_col(sh, v, tag):
        """Replace column v (3 distinct row neighbours) by K3,3 minus one row."""
        nbrs = sorted(r for (r, c), m in sh.E.items() if c == v for _ in range(m))
        assert len(nbrs) == 3 and len(set(nbrs)) == 3
        Dr = [f"{tag}d{i}" for i in range(2)]
        Dc = [f"{tag}e{j}" for j in range(3)]
        E = Counter({k: m for k, m in sh.E.items() if k[1] != v})
        E.update({(r, c): 1 for r in Dr for c in Dc})
        for r, c in zip(nbrs, Dc):
            E[(r, c)] += 1
        return Shore(sh.kind, sh.rows + Dr, [c for c in sh.cols if c != v] + Dc, E, sh.ports)

    L = substitute_col(splice(seed_L("L"), H1, f1), "LC0", "V")   # splice, then substitute
    R = seed_R("R")
    s, w = L.profile(), R.profile()
    sr, sc, sE = board(L, R)
    P_src = perm(sr, sc, sE)
    check(s == (8, 16, 16) and P_src == dot(old_vec(s), w), "substitution scales source")
    ok = True
    for near, M, Q in seed_replacements("W"):
        Ql = substitute_col(splice(Q, H1, f1), "Wk1", "V")   # lift: same ops, any column of Q
        rr, rc, rE = board(Ql, R, double=False)
        ok &= is_simple_cubic(rr, rc, rE) and Ql.profile() == tuple(2 * t for t in splice(Q, H1, f1).profile())
        ok &= perm(rr, rc, rE) == dot(Ql.profile(), w)
    check(ok, "substitution lift")
    print(f"  s={s}, source perm {P_src}; every lifted replacement profile scales by 2 and perm = q.w: {ok}")

    print("\nRESULT:", "ALL CHECKS PASSED" if not FAIL else f"{len(FAIL)} FAILURES")
    return 1 if FAIL else 0


if __name__ == "__main__":
    raise SystemExit(main())
