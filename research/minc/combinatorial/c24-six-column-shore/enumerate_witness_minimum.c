/* Exhaustive search over binary left shores: 8 rows x 7 internal columns, every column of
 * degree 3, row r of internal degree 3-d_r with d_r ports (sum d_r = 3), ports to far
 * columns 0,1,2 with exterior cofactors E0,E1,E2 (args).  Value = sum_j P(row of port j) * E_j,
 * P(r) = permanent of the 7x7 shore with row r deleted.
 * Columns are enumerated as a non-decreasing sequence of weight-3 row-masks (kills column
 * permutations; repeated columns allowed).  Row-permutation duplicates are kept.
 * Prints the minimum and every (shore, port assignment) with value <= threshold.
 * Usage: enum_shores E0 E1 E2 threshold
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef long long ll;
static int cm[56], ncm = 0;
static ll E[3], thr;
static int col[7], rs[8];
static ll dp[8][256];
static ll best = 1LL << 60;
static ll leaves = 0, nout = 0;

static void emit(ll val, const int *portrow) {
    /* row masks (bit k = column k) and the 3 port rows */
    int rm[8] = {0};
    for (int k = 0; k < 7; k++)
        for (int r = 0; r < 8; r++)
            if (cm[col[k]] >> r & 1) rm[r] |= 1 << k;
    printf("HIT %lld rows", val);
    for (int r = 0; r < 8; r++) printf(" %d", rm[r]);
    printf(" ports %d %d %d\n", portrow[0], portrow[1], portrow[2]);
    nout++;
}

static void leaf(void) {
    leaves++;
    ll P[8];
    int d[8], defrows[3], nd = 0;
    for (int r = 0; r < 8; r++) {
        P[r] = dp[7][0xff & ~(1 << r)];
        d[r] = 3 - rs[r];
        for (int t = 0; t < d[r]; t++) defrows[nd++] = r; /* multiset of port rows */
    }
    if (nd != 3) { fprintf(stderr, "bad deficiency\n"); exit(1); }
    /* try every assignment of far columns to the port-row multiset */
    static const int perms[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    ll vals[6]; ll mn = 1LL << 60;
    for (int p = 0; p < 6; p++) {
        int pr[3];
        for (int j = 0; j < 3; j++) pr[j] = defrows[perms[p][j]];
        ll v = 0;
        for (int j = 0; j < 3; j++) v += P[pr[j]] * E[j];
        vals[p] = v;
        if (v < mn) mn = v;
    }
    if (mn < best) best = mn;
    /* emit distinct assignments at or below threshold */
    for (int p = 0; p < 6; p++) {
        if (vals[p] > thr) continue;
        int pr[3];
        for (int j = 0; j < 3; j++) pr[j] = defrows[perms[p][j]];
        int dup = 0;
        for (int q = 0; q < p; q++) {
            int same = 1;
            for (int j = 0; j < 3; j++) if (defrows[perms[q][j]] != pr[j]) same = 0;
            if (same) dup = 1;
        }
        if (!dup) emit(vals[p], pr);
    }
}

static void rec(int k, int start) {
    if (k == 7) { leaf(); return; }
    for (int i = start; i < ncm; i++) {
        int m = cm[i], ok = 1;
        for (int r = 0; r < 8; r++) if ((m >> r & 1) && rs[r] == 3) { ok = 0; break; }
        if (!ok) continue;
        for (int r = 0; r < 8; r++) if (m >> r & 1) rs[r]++;
        /* column DP: dp[k+1][S] = sum_{r in S∩m} dp[k][S\r], |S| = k+1 */
        memset(dp[k + 1], 0, sizeof dp[k + 1]);
        for (int S = 0; S < 256; S++) {
            if (!dp[k][S]) continue;
            for (int r = 0; r < 8; r++)
                if ((m >> r & 1) && !(S >> r & 1)) dp[k + 1][S | 1 << r] += dp[k][S];
        }
        col[k] = i;
        rec(k + 1, i);
        for (int r = 0; r < 8; r++) if (m >> r & 1) rs[r]--;
    }
}

int main(int argc, char **argv) {
    if (argc != 5) { fprintf(stderr, "usage: %s E0 E1 E2 threshold\n", argv[0]); return 2; }
    for (int j = 0; j < 3; j++) E[j] = atoll(argv[j + 1]);
    thr = atoll(argv[4]);
    for (int m = 0; m < 256; m++) if (__builtin_popcount(m) == 3) cm[ncm++] = m;
    memset(dp, 0, sizeof dp);
    dp[0][0] = 1;
    rec(0, 0);
    printf("LEAVES %lld\nMIN %lld\nHITS %lld\n", leaves, best, nout);
    return 0;
}
