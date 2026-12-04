#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
typedef unsigned long long u64;
typedef vector<uint8_t> Mat;
struct M {
    int n;
    Mat a;
    int at(int i, int j) const { return a[i * n + j]; }
};
static u64 perm(const M &matrix) {
    static vector<u64> current, next;
    static vector<char> touched;
    static vector<unsigned> active, following;
    const unsigned states = 1u << matrix.n;
    if (current.size() < states) {
        current.resize(states);
        next.resize(states);
        touched.resize(states);
    }
    active.clear();
    active.push_back(0);
    current[0] = 1;
    for (int row = 0; row < matrix.n; ++row) {
        following.clear();
        vector<pair<unsigned, int>> edges;
        for (int col = 0; col < matrix.n; ++col) {
            if (matrix.at(row, col))
                edges.emplace_back(1u << col, matrix.at(row, col));
        }
        for (const unsigned used : active) {
            const u64 count = current[used];
            current[used] = 0;
            for (const auto &[bit, multiplicity] : edges) {
                if (used & bit)
                    continue;
                const unsigned mask = used | bit;
                if (!touched[mask]) {
                    touched[mask] = 1;
                    next[mask] = 0;
                    following.push_back(mask);
                }
                next[mask] += count * multiplicity;
            }
        }
        for (const unsigned mask : following) {
            touched[mask] = 0;
            current[mask] = next[mask];
        }
        active.swap(following);
    }
    const u64 result = current[states - 1];
    current[states - 1] = 0;
    return result;
}
struct Canon {
    int n;
    const Mat *a;
    Mat best;
    bool have;
    long nodes, limit;
    void refine(vector<int> &col) {
        int N = 2 * n;
        while (true) {
            vector<pair<vector<int>, int>> sig(N);
            for (int v = 0; v < N; v++) {
                vector<int> s{col[v]}, nb;
                if (v < n) {
                    for (int j = 0; j < n; j++) {
                        int e = (*a)[v * n + j];
                        if (e)
                            nb.push_back(col[n + j] * 8 + e);
                    }
                } else {
                    for (int i = 0; i < n; i++) {
                        int e = (*a)[i * n + (v - n)];
                        if (e)
                            nb.push_back(col[i] * 8 + e);
                    }
                }
                sort(nb.begin(), nb.end());
                s.insert(s.end(), nb.begin(), nb.end());
                sig[v] = {s, v};
            }
            vector<int> ord(N);
            iota(ord.begin(), ord.end(), 0);
            sort(ord.begin(), ord.end(), [&](int x, int y) { return sig[x].first < sig[y].first; });
            vector<int> nc(N);
            int c = 0;
            for (int k = 0; k < N; k++) {
                if (k && sig[ord[k]].first != sig[ord[k - 1]].first)
                    c = k;
                nc[ord[k]] = c;
            }
            set<int> o(col.begin(), col.end()), q(nc.begin(), nc.end());
            col = nc;
            if (o.size() == q.size())
                break;
        }
    }
    void leaf(const vector<int> &col) {
        vector<int> rows(n), cols(n);
        iota(rows.begin(), rows.end(), 0);
        iota(cols.begin(), cols.end(), 0);
        sort(rows.begin(), rows.end(), [&](int x, int y) { return col[x] < col[y]; });
        sort(cols.begin(), cols.end(), [&](int x, int y) { return col[n + x] < col[n + y]; });
        Mat m(n * n);
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                m[i * n + j] = (*a)[rows[i] * n + cols[j]];
        if (!have || m < best) {
            best = m;
            have = true;
        }
    }
    void search(vector<int> col) {
        if (nodes++ > limit && have)
            return;
        refine(col);
        int N = 2 * n;
        map<int, vector<int>> cells;
        for (int v = 0; v < N; v++)
            cells[col[v]].push_back(v);
        int tc = -1;
        size_t bs = 1e9;
        for (auto &kv : cells)
            if (kv.second.size() > 1 && kv.second.size() < bs) {
                bs = kv.second.size();
                tc = kv.first;
            }
        if (tc < 0) {
            leaf(col);
            return;
        }
        auto &cell = cells[tc];
        vector<int> tried;
        for (int v : cell) {
            bool tw = false;
            for (int t : tried) {
                bool same = true;
                if (v < n) {
                    for (int j = 0; j < n && same; j++)
                        if ((*a)[v * n + j] != (*a)[t * n + j])
                            same = false;
                } else {
                    for (int i = 0; i < n && same; i++)
                        if ((*a)[i * n + (v - n)] != (*a)[i * n + (t - n)])
                            same = false;
                }
                if (same) {
                    tw = true;
                    break;
                }
            }
            if (tw)
                continue;
            tried.push_back(v);
            vector<int> c2 = col;
            for (int u = 0; u < N; u++)
                if (c2[u] > tc)
                    c2[u] += 1;
            for (int u : cell)
                if (u != v)
                    c2[u] = tc + 1;
            c2[v] = tc;
            search(c2);
        }
    }
};
static string canon(const M &m) {
    Canon c;
    c.n = m.n;
    c.a = &m.a;
    c.have = false;
    c.nodes = 0;
    c.limit = 20000;
    int n = m.n;
    vector<int> col(2 * n), key(2 * n);
    for (int i = 0; i < n; i++) {
        int s = 0, t = 0;
        for (int j = 0; j < n; j++) {
            s += m.at(i, j);
            t += m.at(j, i);
        }
        key[i] = s;
        key[n + i] = 100 + t;
    }
    vector<int> ord(2 * n);
    iota(ord.begin(), ord.end(), 0);
    sort(ord.begin(), ord.end(), [&](int x, int y) { return key[x] < key[y]; });
    int cc = 0;
    for (int k = 0; k < 2 * n; k++) {
        if (k && key[ord[k]] != key[ord[k - 1]])
            cc = k;
        col[ord[k]] = cc;
    }
    c.search(col);
    return string(c.best.begin(), c.best.end());
}
static M fromKey(const string &s, int n) {
    M m;
    m.n = n;
    m.a.assign(s.begin(), s.end());
    return m;
}
static void defic(const M &m, int &r, int &c) {
    r = c = -1;
    for (int i = 0; i < m.n; i++) {
        int s = 0, t = 0;
        for (int j = 0; j < m.n; j++) {
            s += m.at(i, j);
            t += m.at(j, i);
        }
        if (s == 2)
            r = i;
        if (t == 2)
            c = i;
    }
}
static void enumMats(int n, const vector<int> &rs, vector<int> cs, function<void(const M &)> cb) {
    M m;
    m.n = n;
    m.a.assign(n * n, 0);
    function<void(int, int, int)> rec = [&](int i, int j, int rem) {
        if (i == n) {
            for (int x : cs)
                if (x)
                    return;
            cb(m);
            return;
        }
        if (j == n - 1) {
            if (rem > cs[j])
                return;
            m.a[i * n + j] = rem;
            cs[j] -= rem;
            rec(i + 1, 0, i + 1 < n ? rs[i + 1] : 0);
            cs[j] += rem;
            m.a[i * n + j] = 0;
            return;
        }
        for (int e = 0; e <= min(rem, cs[j]); e++) {
            m.a[i * n + j] = e;
            cs[j] -= e;
            rec(i, j + 1, rem - e);
            cs[j] += e;
        }
        m.a[i * n + j] = 0;
    };
    rec(0, 0, rs[0]);
}
static map<string, u64> bruteList(int n, u64 T) {
    vector<int> rs(n, 3), cs(n, 3);
    rs[0] = 2;
    cs[0] = 2;
    map<string, u64> out;
    enumMats(n, rs, cs, [&](const M &m) {
        u64 p = perm(m);
        if (p <= T)
            out[canon(m)] = p;
    });
    return out;
}
static void extendSeed(const M &seed, u64 cutoff, map<string, u64> &out) {
    const int k = seed.n, n = k + 1;
    int dr, dc;
    defic(seed, dr, dc);
    for (int m = 0; m < k; ++m) {
        if (m == dc)
            continue;
        M augmented = seed;
        ++augmented.a[dr * k + m];
        const u64 value = perm(augmented);
        if (value > cutoff)
            continue;
        vector<int> count(k), split(k, 0);
        for (int i = 0; i < k; ++i)
            count[i] = augmented.at(i, m);
        set<vector<int>> done;
        function<void(int, int)> enumerate = [&](int i, int left) {
            if (i != k) {
                for (int e = 0; e <= min(count[i], left); ++e) {
                    split[i] = e;
                    enumerate(i + 1, left - e);
                }
                split[i] = 0;
                return;
            }
            if (left)
                return;
            vector<int> complement(k);
            for (int t = 0; t < k; ++t)
                complement[t] = count[t] - split[t];
            if (done.count(complement) || !done.insert(split).second)
                return;
            M result{n, Mat(n * n, 0)};
            for (int r = 0; r < k; ++r) {
                for (int c = 0; c < k; ++c)
                    result.a[r * n + c] = seed.at(r, c);
                result.a[r * n + m] = split[r];
                result.a[r * n + k] = complement[r];
            }
            result.a[k * n + m] = result.a[k * n + k] = 1;
            out[canon(result)] = value;
        };
        enumerate(0, 2);
    }
}
static u64 cubicMin(const map<string, u64> &L, int n, u64 *bm) {
    u64 b = ~0ULL, bb = ~0ULL;
    for (auto &kv : L) {
        M S = fromKey(kv.first, n);
        int dr, dc;
        defic(S, dr, dc);
        S.a[dr * n + dc]++;
        u64 p = perm(S);
        b = min(b, p);
        bool bin = true;
        for (auto x : S.a)
            if (x > 1)
                bin = false;
        if (bin)
            bb = min(bb, p);
    }
    if (bm)
        *bm = bb;
    return b;
}
int main(int argc, char **argv) {
    if (argc < 2)
        return 2;
    string mode = argv[1];
    if (mode == "check") {
        if (argc != 4)
            return 2;
        int n = atoi(argv[2]);
        u64 T = atoll(argv[3]);
        auto base = bruteList(n - 1, 3 * T / 4);
        map<string, u64> out;
        for (auto &kv : base)
            extendSeed(fromKey(kv.first, n - 1), T, out);
        auto tr = bruteList(n, T);
        size_t miss = 0, extra = 0;
        for (auto &kv : tr)
            if (!out.count(kv.first))
                miss++;
        for (auto &kv : out)
            if (!tr.count(kv.first))
                extra++;
        printf("n=%d T=%llu rec=%zu brute=%zu missing=%zu extra=%zu\n", n, T, out.size(), tr.size(),
               miss, extra);
        return 0;
    }
    if (mode == "file") {
        if (argc != 5)
            return 2;
        int last = atoi(argv[2]);
        u64 T = atoll(argv[3]), value;
        if (last < 10 || last > 20)
            return 2;
        ifstream input(argv[4]);
        string digits;
        map<string, u64> boards;
        while (input >> value >> digits) {
            if (digits.size() != 100 || value > T)
                return 2;
            M m{10, {}};
            for (char e : digits) {
                if (e < '0' || e > '3')
                    return 2;
                m.a.push_back(e - '0');
            }
            if (perm(m) != value)
                return 2;
            boards.emplace(canon(m), value);
        }
        if (!input.eof() || boards.empty())
            return 2;
        for (int n = 10; n <= last; n++) {
            u64 v = ~0ULL;
            for (auto &kv : boards)
                v = min(v, kv.second);
            printf("n=%d cutoff=%llu classes=%zu v=%llu\n", n, T, boards.size(), v);
            u64 u = cubicMin(boards, n, nullptr);
            if (2 * u / 3 <= T) {
                set<string> winners;
                for (auto &kv : boards) {
                    M m = fromKey(kv.first, n);
                    int dr, dc;
                    defic(m, dr, dc);
                    m.a[dr * n + dc]++;
                    if (perm(m) == u)
                        winners.insert(canon(m));
                }
                printf("n=%d u=%llu canonical_minimizers=%zu\n", n, u, winners.size());
            }
            fflush(stdout);
            if (n == last)
                break;
            T = min((4 * T + 3) / 3, (3 * v + 1) / 2 - 1);
            map<string, u64> next;
            for (auto &kv : boards)
                if (kv.second <= 3 * T / 4)
                    extendSeed(fromKey(kv.first, n), T, next);
            if (next.empty()) {
                printf("n=%d v>=%llu\n", n + 1, T + 1);
                break;
            }
            boards.swap(next);
        }
        return 0;
    }
    return 2;
}
