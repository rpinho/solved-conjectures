// c24_vlow.cpp -- exact low-permanent classification for V(n) and U(n).
// Written from scratch for an independent review; no external code.
//   V(n): n x n nonnegative integer matrices, one row and one column of sum 2,
//         all other line sums 3 (stored with both deficient lines at index 0).
//   U(n): n x n nonnegative integer matrices with all line sums 3.
// Build: c++ -O2 -std=c++17 -o c24_vlow c24_vlow.cpp
// Usage: ./c24_vlow N T [--brute K] [--list k]... [--stdin M TM]
//                       [--restricted] [--relabel R] [--no-backward] [--horizon H]
// With T_N = T and T_{k-1} = floor(3*T_k/4), level k is the COMPLETE set of
// row/column-permutation classes of V(k) matrices with perm <= T_k
// (Theorem A: four reverse expansions 1a,1b,2a,2b; no cutoff condition needed).
// --restricted: at levels where 2*T_k < 3*v(k-1) is certified, use only 2b (Theorem B).
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <map>
#include <memory>
#include <random>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

constexpr int MAXN = 24;
using ll = long long;
constexpr ll INF = 4000000000000000000LL;

struct Mat {
  int n = 0;
  uint8_t a[MAXN][MAXN];
  Mat() { std::memset(a, 0, sizeof a); }
  explicit Mat(int nn) : n(nn) { std::memset(a, 0, sizeof a); }
};

[[noreturn]] void die(const std::string& msg) {
  std::fflush(stdout);
  std::fprintf(stderr, "FATAL: %s\n", msg.c_str());
  std::exit(2);
}

int rowSum(const Mat& M, int r) { int s = 0; for (int j = 0; j < M.n; ++j) s += M.a[r][j]; return s; }
int colSum(const Mat& M, int c) { int s = 0; for (int i = 0; i < M.n; ++i) s += M.a[i][c]; return s; }

bool inV(const Mat& M) {
  if (M.n < 1) return false;
  for (int i = 0; i < M.n; ++i) {
    const int want = (i == 0) ? 2 : 3;
    if (rowSum(M, i) != want || colSum(M, i) != want) return false;
  }
  return true;
}
bool inU(const Mat& M) {
  if (M.n < 1) return false;
  for (int i = 0; i < M.n; ++i)
    if (rowSum(M, i) != 3 || colSum(M, i) != 3) return false;
  return true;
}
// Move the unique deficient row/column to index 0; false if not a relabeled V(n).
bool toV(Mat& M) {
  int dr = -1, dc = -1;
  for (int i = 0; i < M.n; ++i) {
    const int rs = rowSum(M, i), cs = colSum(M, i);
    if (rs == 2) { if (dr >= 0) return false; dr = i; } else if (rs != 3) return false;
    if (cs == 2) { if (dc >= 0) return false; dc = i; } else if (cs != 3) return false;
  }
  if (dr < 0 || dc < 0) return false;
  for (int j = 0; j < M.n; ++j) std::swap(M.a[0][j], M.a[dr][j]);
  for (int i = 0; i < M.n; ++i) std::swap(M.a[i][0], M.a[i][dc]);
  return true;
}
bool isBinary(const Mat& M) {
  for (int i = 0; i < M.n; ++i)
    for (int j = 0; j < M.n; ++j)
      if (M.a[i][j] > 1) return false;
  return true;
}
[[maybe_unused]] std::string encode(const Mat& M) {
  std::string s((size_t)M.n * M.n, '\0');
  for (int i = 0; i < M.n; ++i)
    for (int j = 0; j < M.n; ++j) s[(size_t)i * M.n + j] = (char)M.a[i][j];
  return s;
}
Mat decode(const std::string& s, int n) {
  if ((int)s.size() != n * n) die("decode: bad key length");
  Mat M(n);
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < n; ++j) M.a[i][j] = (uint8_t)s[(size_t)i * n + j];
  return M;
}

// ---------------- permanent: returns min(perm, cap+1), exact when <= cap -------------
struct PermSolver {
  int deg[MAXN];
  int col[MAXN][MAXN];
  int w[MAXN][MAXN];
  ll cap = 0;
  ll rec(uint32_t rowsLeft, uint32_t colsUsed) const {
    if (!rowsLeft) return 1;
    int best = -1, bestCnt = MAXN + 1;
    for (uint32_t m = rowsLeft; m; m &= m - 1) {
      const int r = __builtin_ctz(m);
      int cnt = 0;
      for (int t = 0; t < deg[r]; ++t)
        if (!((colsUsed >> col[r][t]) & 1u)) ++cnt;
      if (cnt == 0) return 0;
      if (cnt < bestCnt) { bestCnt = cnt; best = r; }
    }
    ll total = 0;
    const uint32_t rl = rowsLeft & ~(1u << best);
    for (int t = 0; t < deg[best]; ++t) {
      const int c = col[best][t];
      if ((colsUsed >> c) & 1u) continue;
      const ll sub = rec(rl, colsUsed | (1u << c));
      if (!sub) continue;
      total += (ll)w[best][t] * sub;
      if (total > cap) return cap + 1;  // saturation is exact-preserving (see review)
    }
    return total;
  }
};
ll permCapped(const Mat& M, ll cap) {
  PermSolver P;
  P.cap = cap;
  for (int r = 0; r < M.n; ++r) {
    P.deg[r] = 0;
    for (int c = 0; c < M.n; ++c)
      if (M.a[r][c]) { P.col[r][P.deg[r]] = c; P.w[r][P.deg[r]] = M.a[r][c]; ++P.deg[r]; }
  }
  const uint32_t all = (M.n >= 32) ? 0xffffffffu : ((1u << M.n) - 1u);
  const ll v = P.rec(all, 0);
  return v > cap ? cap + 1 : v;
}

// ------------- canonical form under independent row/column permutations -------------
// Exhaustive individualisation-refinement tree (no automorphism pruning); key = lex-min
// leaf certificate. Each leaf is a relabeled copy, so equal keys => isomorphic.
class Canonizer {
 public:
  std::string canon(const Mat& M) {
    M_ = &M; n_ = M.n; have_ = false; leaves_ = 0; best_.clear();
    std::vector<int> rc(n_), cc(n_);
    for (int i = 0; i < n_; ++i) { rc[i] = rowSum(M, i); cc[i] = colSum(M, i); }
    search(rc, cc);
    if (leaves_ > maxLeaves_) maxLeaves_ = leaves_;
    return best_;
  }
  ll maxLeaves() const { return maxLeaves_; }

 private:
  static constexpr ll kLeafLimit = 50000000;
  const Mat* M_ = nullptr;
  int n_ = 0;
  bool have_ = false;
  std::string best_;
  ll leaves_ = 0, maxLeaves_ = 0;

  static int distinct(std::vector<int> v) {
    std::sort(v.begin(), v.end());
    return (int)(std::unique(v.begin(), v.end()) - v.begin());
  }
  void recolor(std::vector<int>& self, const std::vector<int>& other, bool rows) const {
    std::vector<std::pair<std::vector<int>, int>> sig(n_);
    std::vector<std::pair<int, int>> t;
    for (int x = 0; x < n_; ++x) {
      t.clear();
      for (int y = 0; y < n_; ++y) {
        const int v = rows ? M_->a[x][y] : M_->a[y][x];
        if (v) t.emplace_back(other[y], v);
      }
      std::sort(t.begin(), t.end());
      std::vector<int> s;
      s.reserve(1 + 2 * t.size());
      s.push_back(self[x]);
      for (const auto& p : t) { s.push_back(p.first); s.push_back(p.second); }
      sig[x] = std::make_pair(std::move(s), x);
    }
    std::sort(sig.begin(), sig.end());
    int rank = -1;
    for (int i = 0; i < n_; ++i) {
      if (i == 0 || sig[i].first != sig[i - 1].first) ++rank;
      self[sig[i].second] = rank;
    }
  }
  void refine(std::vector<int>& rc, std::vector<int>& cc) const {
    int nr = distinct(rc), nc = distinct(cc);
    for (;;) {
      recolor(rc, cc, true);
      recolor(cc, rc, false);
      const int nr2 = distinct(rc), nc2 = distinct(cc);
      if (nr2 == nr && nc2 == nc) return;
      nr = nr2; nc = nc2;
    }
  }
  int firstNonSingleton(const std::vector<int>& col) const {
    std::vector<int> cnt(n_, 0);
    for (int x : col) ++cnt[x];
    for (int c = 0; c < n_; ++c) if (cnt[c] > 1) return c;
    return -1;
  }
  void search(std::vector<int> rc, std::vector<int> cc) {
    refine(rc, cc);
    for (int side = 0; side < 2; ++side) {
      const std::vector<int>& col = (side == 0) ? rc : cc;
      const int target = firstNonSingleton(col);
      if (target < 0) continue;
      for (int x = 0; x < n_; ++x) {
        if (col[x] != target) continue;
        std::vector<int> nrc = rc, ncc = cc;
        std::vector<int>& nc = (side == 0) ? nrc : ncc;
        for (int y = 0; y < n_; ++y) nc[y] = 2 * col[y] + ((col[y] == target && y != x) ? 1 : 0);
        search(std::move(nrc), std::move(ncc));
      }
      return;
    }
    if (++leaves_ > kLeafLimit) die("canonical labelling exceeded leaf limit");
    std::vector<int> rowAt(n_), colAt(n_);
    for (int i = 0; i < n_; ++i) { rowAt[rc[i]] = i; colAt[cc[i]] = i; }
    std::string cert((size_t)n_ * n_, '\0');
    for (int i = 0; i < n_; ++i)
      for (int j = 0; j < n_; ++j) cert[(size_t)i * n_ + j] = (char)M_->a[rowAt[i]][colAt[j]];
    if (!have_ || cert < best_) { best_.swap(cert); have_ = true; }
  }
};

// ------------------------------------ levels ------------------------------------------
struct Level {
  int k = 0;
  ll T = -1;
  std::unordered_map<std::string, int> index;
  std::vector<const std::string*> keys;  // node pointers are stable; Level is never moved
  std::vector<ll> perms;
  std::vector<int> cases;
  Level() = default;
  Level(const Level&) = delete;
  Level& operator=(const Level&) = delete;
  size_t size() const { return keys.size(); }
  Mat board(size_t i) const { return decode(*keys[i], k); }
};

// 0=1a (2 at regular col), 1=1b (2 at deficient col), 2=2a (1,1 incl. deficient), 3=2b
int caseOf(const Mat& B) {
  int nz[MAXN], c = 0;
  for (int j = 0; j < B.n; ++j) if (B.a[0][j]) nz[c++] = j;
  if (c == 1 && B.a[0][nz[0]] == 2) return nz[0] == 0 ? 1 : 0;
  if (c == 2) return (nz[0] == 0 || nz[1] == 0) ? 2 : 3;
  die("caseOf: malformed deficient row");
}
ll minPerm(const Level& L) { ll m = INF; for (ll p : L.perms) m = std::min(m, p); return m; }

void addBoard(Level& L, Canonizer& cz, const Mat& B, ll p) {
  const std::string key = cz.canon(B);
  auto it = L.index.find(key);
  if (it != L.index.end()) {
    if (L.perms[it->second] != p) die("equal canonical forms with different permanents");
    return;
  }
  const Mat C = decode(key, B.n);
  if (!inV(C)) die("canonical form lost the deficient-lines-at-0 normalisation");
  if (caseOf(C) != caseOf(B)) die("canonical form changed the case");
  auto res = L.index.emplace(key, (int)L.keys.size());
  L.keys.push_back(&res.first->first);
  L.perms.push_back(p);
  L.cases.push_back(caseOf(C));
}

void splits(const int* x, int n, int s, std::vector<std::vector<int>>& out) {
  std::vector<int> y(n, 0);
  std::function<void(int, int)> go = [&](int r, int rem) {
    if (r == n) { if (rem == 0) out.push_back(y); return; }
    const int hi = std::min(x[r], rem);
    for (int t = 0; t <= hi; ++t) { y[r] = t; go(r + 1, rem - t); }
    y[r] = 0;
  };
  go(0, s);
}

void generate(const Level& S, Level& L, ll T, bool only2b, Canonizer& cz, ll& candidates) {
  const int m = S.k, k = m + 1;
  if (k > MAXN) die("order exceeds MAXN");
  L.k = k; L.T = T; candidates = 0;
  auto consider = [&](const Mat& B, ll expect, int gcase) {
    ++candidates;
    if (!inV(B)) die("generator produced a matrix outside V(n)");
    if (caseOf(B) != gcase) die("generator produced an unexpected case");
    const ll p = permCapped(B, T);
    if (p != expect) die("expansion/merge identity failed");
    addBoard(L, cz, B, p);
  };
  for (size_t i = 0; i < S.size(); ++i) {
    const Mat s = S.board(i);
    const ll ps = S.perms[i];
    for (int c = 1; c < m; ++c) {  // ---- 2b
      Mat C = s;
      C.a[0][c] += 1;
      const ll pc = permCapped(C, T);  // perm B = perm C for every split
      if (pc > T) continue;
      int x[MAXN];
      for (int r = 0; r < m; ++r) x[r] = C.a[r][c];
      std::vector<std::vector<int>> ys;
      splits(x, m, 2, ys);
      for (const std::vector<int>& y : ys) {
        std::vector<int> z(m);
        for (int r = 0; r < m; ++r) z[r] = x[r] - y[r];
        // (y,z) and (z,y) give boards differing by a column swap: keep y >= z.
        if (std::lexicographical_compare(y.begin(), y.end(), z.begin(), z.end())) continue;
        Mat B(k);
        for (int r = 0; r < m; ++r) {
          for (int j = 0; j < m; ++j) B.a[r + 1][j] = (j == c) ? (uint8_t)y[r] : C.a[r][j];
          B.a[r + 1][m] = (uint8_t)z[r];
        }
        B.a[0][c] = 1;
        B.a[0][m] = 1;
        consider(B, pc, 3);
      }
    }
    if (only2b) continue;
    Mat M = s;
    M.a[0][0] += 1;  // M in U(m)
    const ll pm = permCapped(M, T);
    if (pm <= T) {  // ---- 2a
      for (int c = 0; c < m; ++c)
        for (int r = 0; r < m; ++r) {
          if (!M.a[r][c]) continue;
          Mat B(k);
          int dst = 1;
          for (int j = 0; j < m; ++j) {
            if (j == c) continue;
            for (int rr = 0; rr < m; ++rr) B.a[rr + 1][dst] = M.a[rr][j];
            ++dst;
          }
          for (int rr = 0; rr < m; ++rr) {
            B.a[rr + 1][0] = (uint8_t)(rr == r ? 1 : 0);
            B.a[rr + 1][m] = (uint8_t)(M.a[rr][c] - (rr == r ? 1 : 0));
          }
          B.a[0][0] = 1;
          B.a[0][m] = 1;
          consider(B, pm, 2);
        }
    }
    if (2 * ps <= T) {  // ---- 1a
      Mat B(k);
      for (int r = 0; r < m; ++r) for (int j = 0; j < m; ++j) B.a[r + 1][j] = s.a[r][j];
      B.a[0][m] = 2;
      B.a[1][m] = 1;
      consider(B, 2 * ps, 0);
    }
    if (2 * pm <= T) {  // ---- 1b
      Mat B(k);
      B.a[0][0] = 2;
      for (int r = 0; r < m; ++r) for (int j = 0; j < m; ++j) B.a[r + 1][j + 1] = M.a[r][j];
      consider(B, 2 * pm, 1);
    }
  }
}

Mat delRowCol(const Mat& B, int dr, int dc) {
  Mat D(B.n - 1);
  for (int i = 0, ii = 0; i < B.n; ++i) {
    if (i == dr) continue;
    for (int j = 0, jj = 0; j < B.n; ++j) { if (j == dc) continue; D.a[ii][jj] = B.a[i][j]; ++jj; }
    ++ii;
  }
  return D;
}
Mat mergeRow0(const Mat& B, int j, int k) {  // j < k; merged column stays at index j
  Mat D = delRowCol(B, 0, k);
  for (int i = 1; i < B.n; ++i) D.a[i - 1][j] += B.a[i][k];
  return D;
}
// Checks sum_e c_e*perm(C-E_e) == mult*permC along a line, and that every decrement
// with perm <= S.T is present in S. Returns how many decrements were found in S.
int checkDecrements(const Mat& C, bool alongRow, int line, ll permC, ll mult,
                    const Level& S, Canonizer& cz) {
  ll sum = 0;
  int found = 0;
  for (int t = 0; t < C.n; ++t) {
    const int r = alongRow ? line : t, c = alongRow ? t : line;
    if (!C.a[r][c]) continue;
    Mat D = C;
    D.a[r][c] -= 1;
    if (!toV(D)) die("backward: decrement not in V");
    const ll pd = permCapped(D, mult * permC);
    sum += (ll)C.a[r][c] * pd;
    if (pd <= S.T) {
      if (!S.index.count(cz.canon(D))) die("backward: required seed missing from lower level");
      ++found;
    }
  }
  if (sum != mult * permC) die("backward: decrement identity failed");
  return found;
}
void backwardCheck(const Level& S, const Level& L, Canonizer& cz) {
  for (size_t i = 0; i < L.size(); ++i) {
    const Mat B = L.board(i);
    const ll p = L.perms[i];
    int nz[2] = {0, 0}, c = 0;
    for (int j = 0; j < B.n && c < 2; ++j) if (B.a[0][j]) nz[c++] = j;
    switch (L.cases[i]) {
      case 0: {
        Mat D = delRowCol(B, 0, nz[0]);
        if (!toV(D)) die("backward 1a: not V");
        if (2 * permCapped(D, p) != p) die("backward 1a: identity");
        if (!S.index.count(cz.canon(D))) die("backward 1a: seed missing");
        break;
      }
      case 1: {
        const Mat Mu = delRowCol(B, 0, 0);
        if (!inU(Mu)) die("backward 1b: not U");
        const ll pmu = permCapped(Mu, p);
        if (2 * pmu != p) die("backward 1b: identity");
        if (!checkDecrements(Mu, true, 0, pmu, 2, S, cz)) die("backward 1b: no seed");
        break;
      }
      case 2: {
        const Mat C = mergeRow0(B, nz[0], nz[1]);
        if (!inU(C)) die("backward 2a: not U");
        if (permCapped(C, p) != p) die("backward 2a: merge identity");
        if (!checkDecrements(C, true, 0, p, 2, S, cz)) die("backward 2a: no seed");
        break;
      }
      default: {
        const Mat C = mergeRow0(B, nz[0], nz[1]);
        if (colSum(C, nz[0]) != 4) die("backward 2b: merged column sum != 4");
        if (permCapped(C, p) != p) die("backward 2b: merge identity");
        if (!checkDecrements(C, false, nz[0], p, 3, S, cz)) die("backward 2b: no seed");
      }
    }
  }
}

void bruteCheck(const Level& L, Canonizer& cz) {
  const int n = L.k;
  Mat M(n);
  int rr[MAXN], cr[MAXN];
  for (int i = 0; i < n; ++i) rr[i] = cr[i] = (i == 0) ? 2 : 3;
  std::unordered_set<std::string> keys;
  ll total = 0;
  std::function<void(int, int)> go = [&](int r, int c) {
    if (r == n) {
      for (int j = 0; j < n; ++j) if (cr[j]) return;
      ++total;
      if (permCapped(M, L.T) <= L.T) keys.insert(cz.canon(M));
      return;
    }
    const int nr = (c + 1 == n) ? r + 1 : r, nc = (c + 1 == n) ? 0 : c + 1;
    const int lo = (c + 1 == n) ? rr[r] : 0;
    const int hi = std::min(rr[r], cr[c]);
    for (int v = lo; v <= hi; ++v) {
      M.a[r][c] = (uint8_t)v; rr[r] -= v; cr[c] -= v;
      go(nr, nc);
      rr[r] += v; cr[c] += v;
    }
    M.a[r][c] = 0;
  };
  go(0, 0);
  bool ok = keys.size() == L.size();
  if (ok) for (const auto& k : keys) if (!L.index.count(k)) { ok = false; break; }
  std::printf("  brute force: %lld matrices of V(%d), %zu low classes -> %s\n", total, n,
              keys.size(), ok ? "MATCH" : "MISMATCH");
  if (!ok) die("brute-force cross-check failed");
}

void relabelTests(const Level& L, Canonizer& cz, int R, std::mt19937& rng) {
  for (size_t i = 0; i < L.size(); ++i) {
    const Mat B = L.board(i);
    const std::string& key = *L.keys[i];
    if (cz.canon(B) != key) die("stored board is not canonical");
    std::vector<int> pr(B.n), pc(B.n);
    for (int t = 0; t < R; ++t) {
      for (int q = 0; q < B.n; ++q) pr[q] = pc[q] = q;
      std::shuffle(pr.begin(), pr.end(), rng);
      std::shuffle(pc.begin(), pc.end(), rng);
      Mat X(B.n);
      for (int a = 0; a < B.n; ++a) for (int b = 0; b < B.n; ++b) X.a[pr[a]][pc[b]] = B.a[a][b];
      if (cz.canon(X) != key) die("canonical form is not relabeling-invariant");
    }
  }
}

void readLevel(Level& L, int M, ll TM, Canonizer& cz) {
  L.k = M; L.T = TM;
  std::string line;
  ll read = 0;
  while (std::getline(std::cin, line)) {
    std::istringstream is(line);
    std::string tag;
    if (!(is >> tag) || tag != "B") continue;
    int n = 0; ll claimed = -1;
    if (!(is >> n >> claimed) || n != M) die("stdin: expected 'B M perm entries...'");
    Mat B(n);
    for (int i = 0; i < n; ++i)
      for (int j = 0; j < n; ++j) {
        int v = -1;
        if (!(is >> v) || v < 0 || v > 3) die("stdin: bad entry");
        B.a[i][j] = (uint8_t)v;
      }
    if (!toV(B)) die("stdin: board not in V(M)");
    const ll p = permCapped(B, TM);
    if (p > TM) die("stdin: board has perm > TM");
    if (p != claimed) die("stdin: claimed permanent is wrong");
    addBoard(L, cz, B, p);
    ++read;
  }
  std::printf("stdin: %lld boards read, %zu classes\n", read, L.size());
}

void listLevel(const Level& L) {
  std::vector<size_t> idx(L.size());
  for (size_t i = 0; i < idx.size(); ++i) idx[i] = i;
  std::sort(idx.begin(), idx.end(), [&](size_t a, size_t b) {
    return L.perms[a] != L.perms[b] ? L.perms[a] < L.perms[b] : *L.keys[a] < *L.keys[b];
  });
  for (size_t i : idx) {
    const Mat B = L.board(i);
    std::printf("B %d %lld", B.n, L.perms[i]);
    for (int r = 0; r < B.n; ++r) for (int c = 0; c < B.n; ++c) std::printf(" %d", B.a[r][c]);
    std::printf("\n");
  }
}

void printLevel(const Level& L, ll cands, const std::string& mode, const std::string& note) {
  std::printf("level %d  T=%lld  mode=%s  candidates=%lld  classes=%zu\n", L.k, L.T,
              mode.c_str(), cands, L.size());
  if (L.size() == 0) std::printf("  v(%d) >= %lld   (no board with perm <= T)\n", L.k, L.T + 1);
  else std::printf("  v(%d) = %lld   (exact)\n", L.k, minPerm(L));
  ll cnt[4] = {0, 0, 0, 0};
  for (int c : L.cases) ++cnt[c];
  std::printf("  deficient-row cases: 1a=%lld 1b=%lld 2a=%lld 2b=%lld\n", cnt[0], cnt[1], cnt[2], cnt[3]);
  std::map<ll, ll> h;
  for (ll p : L.perms) ++h[p];
  std::printf("  perm histogram:");
  for (const auto& e : h) std::printf(" %lld:%lld", e.first, e.second);
  std::printf("\n%s", note.c_str());
}

void cubicStats(const Level& L, const Level* prev) {
  const ll X = (3 * (L.T + 1) + 1) / 2;  // every A in U(k) with perm < X has a listed seed
  ll uMin = INF, bMin = INF, nbMin = INF;
  for (size_t i = 0; i < L.size(); ++i) {
    Mat A = L.board(i);
    A.a[0][0] += 1;
    const ll pa = permCapped(A, X);
    if (pa >= X) continue;
    uMin = std::min(uMin, pa);
    if (isBinary(A)) bMin = std::min(bMin, pa); else nbMin = std::min(nbMin, pa);
  }
  auto show = [&](const char* nm, ll v) {
    if (v < X) std::printf("  %s(%d) = %lld (exact)\n", nm, L.k, v);
    else std::printf("  %s(%d) >= %lld\n", nm, L.k, X);
  };
  show("u", uMin); show("b_binary", bMin); show("nb_nonbinary", nbMin);
  if (L.size() && uMin < X && uMin < (3 * minPerm(L) + 1) / 2) die("u >= ceil(3v/2) violated");
  if (bMin < X)
    std::printf(bMin < nbMin ? "  => all u(%d)-minimisers are binary (certified)\n"
                             : "  => NOT strictly binary at order %d (certified)\n", L.k);
  else std::printf("  => binary question undecided at this cutoff (raise T)\n");
  if (prev && prev->size()) {
    const ll v1 = minPerm(*prev), bnd = (5 * v1 + 1) / 2;
    std::printf("  5/2 bound: nb(%d) >= u(%d)+v(%d) >= %lld\n", L.k, L.k - 1, L.k - 1, bnd);
    if (nbMin < X && nbMin < bnd) die("nonbinary 5/2 bound violated");
  }
}

[[noreturn]] void usage() {
  std::fprintf(stderr, "usage: c24_vlow N T [--brute K] [--list k]... [--stdin M TM] "
                       "[--restricted] [--relabel R] [--no-backward] [--horizon H]\n");
  std::exit(1);
}

}  // namespace

int main(int argc, char** argv) {
  if (argc < 3) usage();
  const int N = std::atoi(argv[1]);
  const ll T = std::atoll(argv[2]);
  int bruteK = 5, relabelR = 2, horizon = 30, stdinM = 0;
  ll stdinTM = -1;
  bool restricted = false, backward = true;
  std::vector<int> lists;
  for (int i = 3; i < argc; ++i) {
    const std::string o = argv[i];
    auto need = [&](int c) { if (i + c >= argc) usage(); };
    if (o == "--brute") { need(1); bruteK = std::atoi(argv[++i]); }
    else if (o == "--list") { need(1); lists.push_back(std::atoi(argv[++i])); }
    else if (o == "--stdin") { need(2); stdinM = std::atoi(argv[++i]); stdinTM = std::atoll(argv[++i]); }
    else if (o == "--restricted") restricted = true;
    else if (o == "--relabel") { need(1); relabelR = std::atoi(argv[++i]); }
    else if (o == "--no-backward") backward = false;
    else if (o == "--horizon") { need(1); horizon = std::atoi(argv[++i]); }
    else usage();
  }
  if (N < 1 || N > MAXN || T < 0) die("need 1 <= N <= 24 and T >= 0");
  std::vector<ll> Tk(N + 1, 0);
  Tk[N] = T;
  for (int k = N; k > 1; --k) Tk[k - 1] = 3 * Tk[k] / 4;

  Canonizer cz;
  std::mt19937 rng(20261203u);
  std::vector<ll> lower(std::max(N, horizon) + 2, 0);
  std::vector<bool> exact(lower.size(), false);
  auto cur = std::make_unique<Level>();
  int start = 1;
  if (stdinM > 0) {
    if (stdinM >= N) die("--stdin M requires M < N");
    if (stdinTM < Tk[stdinM]) die("--stdin TM below required cutoff floor(3*T_{M+1}/4)");
    readLevel(*cur, stdinM, stdinTM, cz);
    start = stdinM;
  } else {
    cur->k = 1; cur->T = Tk[1];
    if (Tk[1] >= 2) { Mat B(1); B.a[0][0] = 2; addBoard(*cur, cz, B, 2); }
  }
  std::printf("c24_vlow N=%d T=%lld restricted=%s\ncutoffs:", N, T, restricted ? "yes" : "no");
  for (int k = start; k <= N; ++k) std::printf(" T_%d=%lld", k, k == start ? cur->T : Tk[k]);
  std::printf("\n%s\n", stdinM ? "NOTE: start level read from stdin; its completeness is ASSUMED."
                               : "base: V(1) = {[2]}");

  auto finish = [&](const Level& L, const Level* prev, ll cands, const std::string& mode,
                    const std::string& note) {
    relabelTests(L, cz, relabelR, rng);
    printLevel(L, cands, mode, note);
    if (L.k <= bruteK) bruteCheck(L, cz);
    cubicStats(L, prev);
    lower[L.k] = L.size() ? minPerm(L) : L.T + 1;
    exact[L.k] = L.size() > 0;
    if (prev && prev->size() && L.size() && minPerm(L) < (4 * minPerm(*prev) + 2) / 3)
      die("v(k) >= ceil(4 v(k-1)/3) violated");
    if (std::find(lists.begin(), lists.end(), L.k) != lists.end()) listLevel(L);
    std::printf("\n");
  };
  finish(*cur, nullptr, (ll)cur->size(), stdinM ? "stdin" : "base", "");

  for (int k = start + 1; k <= N; ++k) {
    const ll Lprev = cur->size() ? minPerm(*cur) : cur->T + 1;
    const bool cond = 2 * Tk[k] < 3 * Lprev;
    const bool only2b = restricted && cond;
    auto nxt = std::make_unique<Level>();
    ll cands = 0;
    generate(*cur, *nxt, Tk[k], only2b, cz, cands);
    ll c012 = 0;
    for (int c : nxt->cases) if (c != 3) ++c012;
    if (cond && c012) die("cutoff lemma violated: low board of case 1a/1b/2a");
    if (backward && k >= 2) backwardCheck(*cur, *nxt, cz);
    char buf[256];
    std::snprintf(buf, sizeof buf, "  cutoff lemma: v(%d) %s %lld; 2T < 3v(%d)? %s\n", k - 1,
                  cur->size() ? "=" : ">=", Lprev, k - 1,
                  cond ? "yes (only 2b boards, checked)" : "no (general 4-case step required)");
    finish(*nxt, cur.get(), cands, only2b ? "2b-only" : "all-4-cases", buf);
    cur.swap(nxt);
  }

  std::printf("binary certification thresholds (needs explicit binary witness):\n");
  for (int m = start + 1; m < (int)lower.size(); ++m)
    if (m > N) lower[m] = (4 * lower[m - 1] + 2) / 3;
  for (int n = start + 1; n <= horizon && n < (int)lower.size(); ++n) {
    const ll L = lower[n - 1];
    std::printf("  n=%2d  v(n-1) %s %lld  -> binary cubic %dx%d with perm <= %lld certifies\n",
                n, exact[n - 1] ? "=" : ">=", L, n, n, (5 * L + 1) / 2 - 1);
  }
  std::printf("max canonical leaves per board: %lld\nALL CHECKS PASSED\n", cz.maxLeaves());
  return 0;
}
