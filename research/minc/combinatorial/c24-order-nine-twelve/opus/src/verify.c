/*
 * verify.c -- independent recomputation of the permanent of given matrices.
 * Input lines: n followed by n row strings of digits (as printed by enum's ARGMIN lines,
 * e.g. "3 120 012 201").  For each matrix: checks row/column sums, prints
 *   - Ryser's formula  perm(A) = (-1)^n sum_{S subset cols} (-1)^{|S|} prod_i sum_{j in S} a_ij
 *     (Gray-code order, signed 64-bit),
 *   - the defining sum over all n! permutations (explicit recursion over every permutation,
 *     products that contain a zero factor are still visited; nothing is skipped).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 12
static int n, A[MAXN][MAXN];

static int64_t ryser(void) {
    int64_t rs[MAXN] = {0}, total = 0;
    uint32_t gray = 0;
    for (uint32_t t = 1; t < (1u << n); t++) {
        int j = __builtin_ctz(t);
        uint32_t ng = t ^ (t >> 1);
        int add = (ng >> j) & 1;
        gray = ng;
        for (int i = 0; i < n; i++) rs[i] += add ? A[i][j] : -A[i][j];
        int64_t pr = 1;
        for (int i = 0; i < n; i++) pr *= rs[i];
        int sz = __builtin_popcount(gray);
        total += ((n - sz) % 2 == 0) ? pr : -pr;
    }
    return total;
}

static int used[MAXN];
static int64_t nvisited;
static int64_t defsum(int i, int64_t prod) {
    if (i == n) { nvisited++; return prod; }
    int64_t s = 0;
    for (int j = 0; j < n; j++) if (!used[j]) {
        used[j] = 1;
        s += defsum(i + 1, prod * A[i][j]);
        used[j] = 0;
    }
    return s;
}

int main(void) {
    char buf[64];
    while (scanf("%d", &n) == 1) {
        int k = -1, ok = 1;
        for (int i = 0; i < n; i++) {
            if (scanf("%63s", buf) != 1 || (int)strlen(buf) != n) { fprintf(stderr, "bad input\n"); return 1; }
            for (int j = 0; j < n; j++) A[i][j] = buf[j] - '0';
        }
        for (int i = 0; i < n; i++) {
            int rsum = 0, csum = 0;
            for (int j = 0; j < n; j++) { rsum += A[i][j]; csum += A[j][i]; }
            if (k < 0) k = rsum;
            if (rsum != k || csum != k) ok = 0;
        }
        int maxe = 0;
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (A[i][j] > maxe) maxe = A[i][j];
        nvisited = 0;
        memset(used, 0, sizeof(used));
        int64_t d = defsum(0, 1);
        printf("VERIFY n=%d k=%d margins_ok=%d max_entry=%d ryser=%lld permsum=%lld permutations_visited=%lld\n",
               n, k, ok, maxe, (long long)ryser(), (long long)d, (long long)nvisited);
    }
    return 0;
}
