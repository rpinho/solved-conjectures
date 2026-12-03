/*
 * enum.c -- orderly enumeration of L(n,k) up to independent row/column permutations.
 *
 * L(n,k) = n x n matrices, nonnegative integer entries, all row and column sums equal k.
 *
 * Canonical form: for a matrix A, let can(A) be the lexicographically MAXIMAL row-major
 * word among all matrices sigma*A*tau (sigma, tau row/column permutations).
 * We generate matrices row by row and keep a prefix of r rows only if that r x n prefix is
 * itself lexicographically maximal among all row/column permutations of itself.
 * See REPORT.md for the proof that every orbit's canonical form survives (and that exactly
 * one representative per orbit is output).
 *
 * For each output representative we compute
 *   - its permanent (exact int64, subset dynamic programming),
 *   - |Aut(A)| (number of pairs (sigma,tau) with sigma A tau = A), from the canonicity search,
 *   - orbit size (n!)^2/|Aut(A)|, accumulated in 128-bit to cross-check against an independent
 *     count of all labeled matrices.
 *
 * Usage: enum n k maxent splitdepth njobs job [hist]
 *   maxent  : largest allowed entry (k for all of L(n,k), 1 for the 0/1 class only)
 *   splitdepth/njobs/job : canonical prefixes with splitdepth rows are numbered in DFS order;
 *             this process handles those with index % njobs == job (splitdepth 0 => no split).
 *   hist    : if 1, print per-permanent-value histogram of orbit counts and labeled counts.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 12
typedef unsigned __int128 u128;

static int n, k, maxent, splitdepth, njobs, job, dohist, skiplast = 1;
static uint8_t M[MAXN][MAXN];   /* current matrix (rows 0..r-1 valid) */
static int res[MAXN];           /* column residuals k - colsum */
static int64_t fact[MAXN + 1];

/* ---------- statistics ---------- */
typedef struct {
    uint64_t count;          /* number of orbit representatives evaluated */
    u128 labeled;            /* sum of orbit sizes */
    int64_t minperm;
    uint64_t nmin;           /* representatives attaining min */
    uint8_t argmin[MAXN][MAXN];
    int64_t maxperm;
} classstat;
static classstat cls[2];      /* 0 = 0/1 matrices, 1 = some entry >= 2 */
static uint64_t prefixcount[MAXN + 1];
static uint64_t canoncalls, canonnodes, maxnodes;
static uint64_t splitidx;
static uint64_t ryser_checked;

/* histogram: permanent value -> (orbits, labeled) ; permanent <= k^n <= 4^9 or 3^12 */
#define HMAX 600000
static uint64_t *horb[2];
static u128 *hlab[2];

static void print128(FILE *f, u128 x) {
    char buf[64]; int p = 63; buf[p] = 0;
    if (x == 0) { fputc('0', f); return; }
    while (x) { buf[--p] = '0' + (int)(x % 10); x /= 10; }
    fputs(buf + p, f);
}

/* ---------- permanent by subset DP ----------
 * dp[S] = sum over injections of rows 0..|S|-1 onto column set S of prod entries.
 * All quantities are nonnegative and bounded by prod of row sums = k^n (see REPORT.md). */
static int64_t permanent(uint8_t A[MAXN][MAXN]) {
    static int64_t dp[1 << MAXN];
    int full = (1 << n) - 1;
    memset(dp, 0, sizeof(int64_t) * (full + 1));
    dp[0] = 1;
    int nzc[MAXN][MAXN], nzv[MAXN][MAXN], nnz[MAXN];
    for (int i = 0; i < n; i++) {
        nnz[i] = 0;
        for (int c = 0; c < n; c++) if (A[i][c]) { nzc[i][nnz[i]] = c; nzv[i][nnz[i]] = A[i][c]; nnz[i]++; }
    }
    for (int S = 0; S < full; S++) {
        int64_t v = dp[S];
        if (!v) continue;
        int i = __builtin_popcount(S);
        for (int t = 0; t < nnz[i]; t++) {
            int c = nzc[i][t];
            if (!(S >> c & 1)) dp[S | (1 << c)] += v * nzv[i][t];
        }
    }
    return dp[full];
}

/* ---------- canonicity test ----------
 * P = rows 0..R-1 of M (an R x n matrix whose identity row order already gives a doubly
 * lexicographically ordered matrix).  For a sequence of distinct rows s_0..s_{j-1}, the
 * lexicographically largest matrix obtainable by permuting columns is computed greedily:
 * sort row s_0 decreasingly, which partitions columns into blocks of equal value; sort s_1
 * decreasingly inside each block; and so on.  We search over all sequences, pruning a branch as
 * soon as its refined row is smaller than P's row at that depth; we report "not canonical" as
 * soon as some refined row is larger.  Branches s_j = i and s_j = i' are merged when the
 * transposition (i i') of rows extends to an automorphism of P (equal subtrees). */
static int R;
static uint64_t colpack[MAXN];
static uint64_t nodes;

static int swap_equiv(int a, int b) {
    uint64_t v[2 * MAXN], w[2 * MAXN];
    int d = 0;
    for (int c = 0; c < n; c++) {
        if (M[a][c] != M[b][c]) {
            uint64_t x = colpack[c];
            uint64_t ea = (x >> (4 * a)) & 15, eb = (x >> (4 * b)) & 15;
            uint64_t y = x & ~((uint64_t)15 << (4 * a)) & ~((uint64_t)15 << (4 * b));
            y |= ea << (4 * b); y |= eb << (4 * a);
            v[d] = x; w[d] = y; d++;
        }
    }
    if (d == 0) return 1;
    /* multiset equality of v and w (insertion sort, d <= n) */
    for (int i = 1; i < d; i++) {
        uint64_t t = v[i]; int j = i - 1;
        while (j >= 0 && v[j] > t) { v[j + 1] = v[j]; j--; }
        v[j + 1] = t;
        t = w[i]; j = i - 1;
        while (j >= 0 && w[j] > t) { w[j + 1] = w[j]; j--; }
        w[j + 1] = t;
    }
    for (int i = 0; i < d; i++) if (v[i] != w[i]) return 0;
    return 1;
}

/* compare refined row of candidate i (given column order ord and block starts bs) with P[j].
 * returns +1 if larger, -1 if smaller, 0 equal */
static int cmp_refined(int i, int j, const int *ord, const uint8_t *bs) {
    int a = 0;
    while (a < n) {
        int b = a + 1;
        while (b < n && !bs[b]) b++;
        int cnt[8] = {0};
        for (int p = a; p < b; p++) cnt[M[i][ord[p]]]++;
        int p = a;
        for (int v = maxent; v >= 0; v--) {
            for (int t = 0; t < cnt[v]; t++, p++) {
                int q = M[j][p];
                if (v != q) return v > q ? 1 : -1;
            }
        }
        a = b;
    }
    return 0;
}

static void refine(int i, const int *ord, const uint8_t *bs, int *nord, uint8_t *nbs) {
    int a = 0;
    while (a < n) {
        int b = a + 1;
        while (b < n && !bs[b]) b++;
        int p = a;
        for (int v = maxent; v >= 0; v--) {
            int first = 1;
            for (int q = a; q < b; q++) if (M[i][ord[q]] == v) {
                nord[p] = ord[q]; nbs[p] = first ? 1 : 0; first = 0; p++;
            }
        }
        a = b;
    }
}

/* returns number of row sequences (extending current) whose refinement equals P, or -1 if some
 * sequence gives a larger matrix. */
static int64_t search(int j, unsigned used, const int *ord, const uint8_t *bs) {
    nodes++;
    if (j == R) return 1;
    int eq[MAXN], ne = 0;
    for (int i = 0; i < R; i++) {
        if (used >> i & 1) continue;
        int c = cmp_refined(i, j, ord, bs);
        if (c > 0) return -1;
        if (c == 0) eq[ne++] = i;
    }
    int rep[MAXN], mult[MAXN], nr = 0;
    for (int t = 0; t < ne; t++) {
        int i = eq[t], found = 0;
        for (int u = 0; u < nr; u++) if (swap_equiv(rep[u], i)) { mult[u]++; found = 1; break; }
        if (!found) { rep[nr] = i; mult[nr] = 1; nr++; }
    }
    int64_t total = 0;
    int nord[MAXN]; uint8_t nbs[MAXN];
    for (int u = 0; u < nr; u++) {
        refine(rep[u], ord, bs, nord, nbs);
        int64_t s = search(j + 1, used | (1u << rep[u]), nord, nbs);
        if (s < 0) return -1;
        total += (int64_t)mult[u] * s;
    }
    return total;
}

static int64_t canon(int rows) {
    R = rows;
    for (int c = 0; c < n; c++) {
        uint64_t x = 0;
        for (int i = 0; i < R; i++) x |= (uint64_t)M[i][c] << (4 * i);
        colpack[c] = x;
    }
    int ord[MAXN]; uint8_t bs[MAXN];
    for (int c = 0; c < n; c++) { ord[c] = c; bs[c] = (c == 0); }
    nodes = 0;
    int64_t r = search(0, 0, ord, bs);
    canoncalls++; canonnodes += nodes; if (nodes > maxnodes) maxnodes = nodes;
    return r;
}

/* ---------- leaves ---------- */
static void leaf(int64_t leaves) {
    /* |Aut| = (#row perms sigma s.t. some tau gives sigma A tau = A) * (#tau for fixed sigma)
     * and #tau = prod over classes of identical columns of (size)! */
    int64_t aut = leaves;
    int c = 0;
    while (c < n) {
        int d = c + 1;
        while (d < n) {
            int same = 1;
            for (int i = 0; i < n; i++) if (M[i][d] != M[i][c]) { same = 0; break; }
            if (!same) break;
            d++;
        }
        aut *= fact[d - c];
        c = d;
    }
    int64_t nf2 = fact[n] * fact[n];
    if (aut <= 0 || nf2 % aut != 0) { fprintf(stderr, "ERROR: |Aut|=%lld does not divide (n!)^2\n", (long long)aut); exit(2); }
    int64_t orbit = nf2 / aut;

    int nb = 0;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (M[i][j] >= 2) nb = 1;
    int64_t p = permanent(M);
#ifdef LEAF_RYSER
    {   /* independent second evaluation of EVERY leaf: Ryser's formula, Gray-code order */
        int64_t rs[MAXN] = {0}, tot = 0;
        for (uint32_t t = 1; t < (1u << n); t++) {
            int j = __builtin_ctz(t); uint32_t g = t ^ (t >> 1); int add = (g >> j) & 1;
            for (int i = 0; i < n; i++) rs[i] += add ? M[i][j] : -(int64_t)M[i][j];
            int64_t pr = 1; for (int i = 0; i < n; i++) pr *= rs[i];
            tot += ((n - __builtin_popcount(g)) & 1) ? -pr : pr;
        }
        if (tot != p) { fprintf(stderr, "PERMANENT MISMATCH dp=%lld ryser=%lld\n", (long long)p, (long long)tot); exit(3); }
        ryser_checked++;
    }
#endif
    classstat *s = &cls[nb];
    s->count++;
    s->labeled += (u128)orbit;
    if (s->count == 1 || p < s->minperm) {
        s->minperm = p; s->nmin = 0; memcpy(s->argmin, M, sizeof(M));
    }
    if (p == s->minperm) s->nmin++;
    if (s->count == 1 || p > s->maxperm) s->maxperm = p;
    if (dohist) {
        if (p >= HMAX) { fprintf(stderr, "hist overflow\n"); exit(2); }
        horb[nb][p]++; hlab[nb][p] += (u128)orbit;
    }
}

/* ---------- row generation ---------- */
static void descend(int r, const uint8_t *same);

/* the row under construction is built directly in M[r]; deeper rows never touch M[r] */
#define X (M[r])
static void genrow(int r, int c, int rem, int tight, const uint8_t *same, const int *suffixcap) {
    if (c == n) {
        if (rem) return;
        /* place row */
        for (int j = 0; j < n; j++) res[j] -= X[j];
        int ok = 1;
        /* necessary completability: each residual <= maxent * (rows left) */
        int left = n - r - 1;
        for (int j = 0; j < n; j++) if (res[j] > maxent * left) { ok = 0; break; }
        if (ok) {
            /* Prefix tests at depths n-skiplast..n-1 are skipped (skiplast=1 by default: the last row is
             * forced).  Skipping a (pure pruning) prefix test there
             * cannot lose orbits, and the full matrix is tested exactly at depth n. */
            int64_t lv = (r + 1 < n && r + 1 >= n - skiplast && r + 1 != splitdepth) ? 0 : canon(r + 1);
            if (lv >= 0) {
                prefixcount[r + 1]++;
                int go = 1;
                if (splitdepth > 0 && r + 1 == splitdepth) {
                    go = (int)(splitidx % (uint64_t)njobs) == job;
                    splitidx++;
                }
                if (go) {
                    if (r + 1 == n) leaf(lv);
                    else {
                        uint8_t ns[MAXN];
                        ns[0] = 0;
                        for (int j = 1; j < n; j++) ns[j] = same[j] && X[j] == X[j - 1];
                        descend(r + 1, ns);
                    }
                }
            }
        }
        for (int j = 0; j < n; j++) res[j] += X[j];
        return;
    }
    int hi = maxent;
    if (res[c] < hi) hi = res[c];
    if (rem < hi) hi = rem;
    if (c > 0 && same[c] && X[c - 1] < hi) hi = X[c - 1];
    if (tight && r > 0 && M[r - 1][c] < hi) hi = M[r - 1][c];
    for (int v = hi; v >= 0; v--) {
        if (rem - v > suffixcap[c + 1]) break;   /* remaining columns cannot absorb the rest */
        X[c] = (uint8_t)v;
        genrow(r, c + 1, rem - v, tight && r > 0 && v == M[r - 1][c], same, suffixcap);
    }
}

static void descend(int r, const uint8_t *same) {
    int suffixcap[MAXN + 1];   /* max total the columns c..n-1 can still take in this row */
    suffixcap[n] = 0;
    for (int c = n - 1; c >= 0; c--) suffixcap[c] = suffixcap[c + 1] + (res[c] < maxent ? res[c] : maxent);
    genrow(r, 0, k, 1, same, suffixcap);
}

int main(int argc, char **argv) {
    if (argc < 7) { fprintf(stderr, "usage: enum n k maxent splitdepth njobs job [hist]\n"); return 1; }
    n = atoi(argv[1]); k = atoi(argv[2]); maxent = atoi(argv[3]);
    splitdepth = atoi(argv[4]); njobs = atoi(argv[5]); job = atoi(argv[6]);
    dohist = argc > 7 ? atoi(argv[7]) : 0;
    if (argc > 8) skiplast = atoi(argv[8]);
    if (n < 1 || n > MAXN || k < 1 || k > 7 || maxent < 1 || maxent > k) { fprintf(stderr, "bad args\n"); return 1; }
    fact[0] = 1; for (int i = 1; i <= MAXN; i++) fact[i] = fact[i - 1] * i;
    if (dohist) for (int b = 0; b < 2; b++) { horb[b] = calloc(HMAX, sizeof(uint64_t)); hlab[b] = calloc(HMAX, sizeof(u128)); }
    for (int c = 0; c < n; c++) res[c] = k;
    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    uint8_t same[MAXN]; same[0] = 0; for (int c = 1; c < n; c++) same[c] = 1;
    descend(0, same);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double el = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("RUN n=%d k=%d maxent=%d split=%d njobs=%d job=%d skiplast=%d seconds=%.3f\n", n, k, maxent, splitdepth, njobs, job, skiplast, el);
    printf("CANON calls=%llu nodes=%llu maxnodes=%llu\n", (unsigned long long)canoncalls, (unsigned long long)canonnodes, (unsigned long long)maxnodes);
    printf("RYSERCHECKED %llu\n", (unsigned long long)ryser_checked);
    printf("PREFIX");
    for (int r = 1; r <= n; r++) printf(" %llu", (unsigned long long)prefixcount[r]);
    printf("\n");
    const char *nm[2] = {"binary", "nonbinary"};
    for (int b = 0; b < 2; b++) {
        classstat *s = &cls[b];
        printf("CLASS %s count=%llu labeled=", nm[b], (unsigned long long)s->count);
        print128(stdout, s->labeled);
        if (s->count) {
            printf(" min=%lld nmin=%llu max=%lld\n", (long long)s->minperm, (unsigned long long)s->nmin, (long long)s->maxperm);
            printf("ARGMIN %s", nm[b]);
            for (int i = 0; i < n; i++) { printf(" "); for (int j = 0; j < n; j++) printf("%d", s->argmin[i][j]); }
            printf("\n");
        } else printf(" min=NA nmin=0 max=NA\n");
        if (dohist) for (int p = 0; p < HMAX; p++) if (horb[b][p]) {
            printf("HIST %s %d %llu ", nm[b], p, (unsigned long long)horb[b][p]);
            print128(stdout, hlab[b][p]); printf("\n");
        }
    }
    return 0;
}
