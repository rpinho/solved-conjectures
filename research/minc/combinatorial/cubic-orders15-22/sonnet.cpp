#include <algorithm>
#include <cstdio>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
typedef unsigned long long u64;

static int N;
static u64 FULL;
static u64 R[64];

static u64 rec(u64 used, u64 done) {
    int best = -1, bc = 100;
    u64 bav = 0, cover = 0;
    bool any = false;
    for (int r = 0; r < N; r++) {
        if (done >> r & 1) continue;
        any = true;
        u64 av = R[r] & ~used & FULL;
        int c = __builtin_popcountll(av);
        if (c == 0) return 0;
        cover |= av;
        if (c < bc) { bc = c; best = r; bav = av; }
    }
    if (!any) return 1;
    u64 freeCols = FULL & ~used;
    if ((cover & freeCols) != freeCols) return 0;
    u64 total = 0;
    u64 nd = done | (1ULL << best);
    while (bav) {
        u64 b = bav & (~bav + 1);
        bav ^= b;
        total += rec(used | b, nd);
    }
    return total;
}

static u64 permanent(int n, const vector<u64>& rows) {
    N = n;
    FULL = (n >= 64) ? ~0ULL : ((1ULL << n) - 1);
    for (int i = 0; i < n; i++) R[i] = rows[i];
    return rec(0, 0);
}

static u64 circulantMin(int n) {
    vector<int> units;
    for (int u = 1; u < n; u++) if (std::gcd(u, n) == 1) units.push_back(u);
    u64 best = ~0ULL;
    for (int a = 1; a < n; a++) {
        for (int b = a + 1; b < n; b++) {
            // canonical check
            bool canon = true;
            int S[3] = {0, a, b};
            for (int u : units) {
                int T[3];
                for (int i = 0; i < 3; i++) T[i] = (int)((long long)u * S[i] % n);
                for (int e = 0; e < 3 && canon; e++) {
                    int x[3];
                    for (int i = 0; i < 3; i++) x[i] = ((T[i] - T[e]) % n + n) % n;
                    sort(x, x + 3); // x[0]==0
                    if (make_pair(x[1], x[2]) < make_pair(a, b)) canon = false;
                }
                if (!canon) break;
            }
            if (!canon) continue;
            vector<u64> rows(n);
            for (int i = 0; i < n; i++) {
                u64 m = 0;
                for (int k = 0; k < 3; k++) m |= 1ULL << ((i + S[k]) % n);
                rows[i] = m;
            }
            u64 p = permanent(n, rows);
            best = min(best, p);
        }
    }
    return best;
}

int main() {
    string line;
    while (getline(cin, line)) {
        istringstream ss(line);
        int n;
        if (!(ss >> n)) continue;
        vector<u64> rows;
        u64 x;
        while ((int)rows.size() < n && (ss >> x)) rows.push_back(x);
        if ((int)rows.size() != n || n < 3 || n > 62) {
            printf("%d invalid-input\n", n);
            continue;
        }
        bool fits = true;
        for (u64 m : rows) if (m >> n) fits = false;
        if (!fits) { printf("%d mask-exceeds-order\n", n); continue; }

        int rmin = 99, rmax = 0, cmin = 99, cmax = 0;
        for (int i = 0; i < n; i++) {
            int c = __builtin_popcountll(rows[i]);
            rmin = min(rmin, c); rmax = max(rmax, c);
        }
        for (int j = 0; j < n; j++) {
            int c = 0;
            for (int i = 0; i < n; i++) c += (rows[i] >> j) & 1;
            cmin = min(cmin, c); cmax = max(cmax, c);
        }
        u64 wp = permanent(n, rows);
        u64 cm = circulantMin(n);
        printf("%d witness_perm=%llu circ_min=%llu rows[%d,%d] cols[%d,%d] %s\n",
               n, wp, cm, rmin, rmax, cmin, cmax,
               wp < cm ? "BEATER" : "not-beater");
    }
    return 0;
}
