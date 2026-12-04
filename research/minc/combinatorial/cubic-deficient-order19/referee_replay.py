#!/usr/bin/env python3
"""python3 -I lift.py seeds.json CUTOFF [--build]
seeds.json: list of n x n matrices (row 0, col 0 deficient). Pure stdlib."""
import sys, json

def is_V(M):
    n = len(M)
    rs = [sum(r) for r in M]; cs = [sum(M[i][j] for i in range(n)) for j in range(n)]
    return (all(x >= 0 for r in M for x in r) and rs[0] == 2 and cs[0] == 2
            and all(x == 3 for x in rs[1:]) and all(x == 3 for x in cs[1:]))

def cofactors(M):
    n = len(M); full = (1 << n) - 1
    pc = [0] * (1 << n)
    for x in range(1, 1 << n): pc[x] = pc[x >> 1] + (x & 1)
    rows = [[(j, M[r][j]) for j in range(n) if M[r][j]] for r in range(n)]
    H = [0] * (1 << n); H[full] = 1
    for D in range(full - 1, -1, -1):
        t = 0
        for j, a in rows[pc[D]]:
            if not (D >> j) & 1: t += a * H[D | (1 << j)]
        H[D] = t
    return H[0], [H[1 << m] for m in range(n)]

def values(M):
    p, C = cofactors(M)
    v = {('S', m): p + C[m] for m in range(1, len(M))}
    v[('Z', 0)] = p + C[0]; v[('D', 0)] = 2 * p; v[('D0', 0)] = 2 * (p + C[0])
    return p, v

def splits(c, su, sw):
    out = []
    def rec(r, u, ru):
        if r == len(c):
            if ru == su: out.append((tuple(u), tuple(ci - ui for ci, ui in zip(c, u))))
            return
        for x in range(min(c[r], su - ru) + 1):
            u.append(x); rec(r + 1, u, ru + x); u.pop()
    rec(0, [], 0)
    if su == sw:
        seen, res = set(), []
        for u, w in out:
            k = min(u, w)
            if k not in seen: seen.add(k); res.append((u, w))
        return res
    return out

def build(M, kind, m=0):
    n = len(M); out = []
    if kind in ('S', 'Z'):
        B = [r[:] for r in M]; B[0][m] += 1
        c = [B[r][m] for r in range(n)]
        su, sw = (2, 2) if kind == 'S' else (1, 2)
        for u, w in splits(c, su, sw):
            A = [[0] * (n + 1) for _ in range(n + 1)]
            for r in range(n):
                for j in range(n): A[r + 1][j] = B[r][j]
                A[r + 1][m] = u[r]; A[r + 1][n] = w[r]
            A[0][m] += 1; A[0][n] += 1
            out.append(A)
    elif kind == 'D':
        A = [[0] * (n + 1) for _ in range(n + 1)]
        for r in range(n):
            for j in range(n): A[r + 1][j] = M[r][j]
        A[0][n] = 2; A[1][n] = 1; out.append(A)
    else:  # D0
        B = [r[:] for r in M]; B[0][0] += 1
        A = [[0] * (n + 1) for _ in range(n + 1)]; A[0][0] = 2
        for r in range(n):
            for j in range(n): A[r + 1][j + 1] = B[r][j]
        out.append(A)
    return out

def per_ryser(A):  # independent check, Gray code
    n = len(A); rs = [0] * n; tot = 0; prev = 0
    for g in range(1, 1 << n):
        gray = g ^ (g >> 1); d = gray ^ prev; j = d.bit_length() - 1
        s = 1 if gray & d else -1
        for i in range(n): rs[i] += s * A[i][j]
        pr = 1
        for i in range(n):
            pr *= rs[i]
            if not pr: break
        tot += (-1) ** bin(gray).count('1') * pr; prev = gray
    return (-1) ** n * tot

def main():
    seeds = json.load(open(sys.argv[1])); cut = int(sys.argv[2])
    best = None; hits = 0; kmin = {}
    for idx, M in enumerate(seeds):
        assert is_V(M), f"seed {idx} not in V(n)"
        p, v = values(M)
        for (kind, m), P in v.items():
            kmin[kind] = min(kmin.get(kind, P), P)
            if P <= cut: hits += 1; print("HIT", idx, kind, m, P)
            if best is None or P < best[0]: best = (P, idx, kind, m)
    print("seeds", len(seeds), "hits<=cutoff", hits, "min per kind", kmin, "overall", best)
    if "--build" in sys.argv and best:
        P, idx, kind, m = best
        for A in build(seeds[idx], kind, m):
            assert is_V(A) and per_ryser(A) == P
        print("built board(s) verified: V(n+1) and Ryser permanent =", P)

if __name__ == "__main__": main()
