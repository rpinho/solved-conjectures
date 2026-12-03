/*
 * brute.c -- brute force over ALL labeled matrices of L(n,k) for tiny n (no symmetry reduction).
 * Permanent = defining sum over all n! permutations (Heap's algorithm), no pruning.
 * Prints labeled counts, minima, and the histogram  permanent -> number of labeled matrices
 * for the 0/1 class and the nonbinary class.
 * usage: brute n k
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAXN 6
#define HMAX 50000
static int n, k;
static int A[MAXN][MAXN], col[MAXN];
static int perms[720][MAXN], nperm;
static uint64_t hist[2][HMAX];

static void genperms(void) {
    int p[MAXN], c[MAXN];
    for (int i = 0; i < n; i++) { p[i] = i; c[i] = 0; }
    memcpy(perms[nperm++], p, sizeof(p));
    int i = 0;
    while (i < n) {
        if (c[i] < i) {
            int j = (i % 2 == 0) ? 0 : c[i];
            int t = p[j]; p[j] = p[i]; p[i] = t;
            memcpy(perms[nperm++], p, sizeof(p));
            c[i]++; i = 0;
        } else { c[i] = 0; i++; }
    }
}

static long long perm_def(void) {
    long long s = 0;
    for (int t = 0; t < nperm; t++) {
        long long pr = 1;
        for (int i = 0; i < n; i++) pr *= A[i][perms[t][i]];
        s += pr;
    }
    return s;
}

static void rec(int r, int c, int rem) {
    if (r == n) {
        int nb = 0;
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (A[i][j] >= 2) nb = 1;
        long long p = perm_def();
        if (p >= HMAX) { fprintf(stderr, "overflow hist\n"); exit(2); }
        hist[nb][p]++;
        return;
    }
    if (c == n) { if (rem == 0) rec(r + 1, 0, k); return; }
    if (c == n - 1) {
        if (rem > k - col[c]) return;
        /* last column of the row takes the remainder */
        A[r][c] = rem; col[c] += rem;
        if (r < n - 1 || col[c] == k) {
            int ok = 1;
            if (r == n - 1) for (int j = 0; j < n; j++) if (col[j] != k) ok = 0;
            if (ok) rec(r + 1, 0, k);
        }
        col[c] -= rem; A[r][c] = 0;
        return;
    }
    for (int v = 0; v <= rem && v <= k - col[c]; v++) {
        A[r][c] = v; col[c] += v;
        rec(r, c + 1, rem - v);
        col[c] -= v;
    }
    A[r][c] = 0;
}

int main(int argc, char **argv) {
    if (argc < 3) return 1;
    n = atoi(argv[1]); k = atoi(argv[2]);
    if (n < 1 || n > MAXN) return 1;
    genperms();
    rec(0, 0, k);
    const char *nm[2] = {"binary", "nonbinary"};
    for (int b = 0; b < 2; b++) {
        uint64_t tot = 0; long long mn = -1;
        for (int p = 0; p < HMAX; p++) if (hist[b][p]) { tot += hist[b][p]; if (mn < 0) mn = p; }
        printf("BRUTE %s n=%d k=%d labeled=%llu min=%lld\n", nm[b], n, k, (unsigned long long)tot, mn);
        for (int p = 0; p < HMAX; p++) if (hist[b][p]) printf("BHIST %s %d %llu\n", nm[b], p, (unsigned long long)hist[b][p]);
    }
    return 0;
}
