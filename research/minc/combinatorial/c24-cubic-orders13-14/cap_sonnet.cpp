// Clean-room exact verifier: minimum permanent statistics over 3-regular
// bipartite boards (n x n biadjacency) supplied as graph6 records on stdin.
//
// Usage: verifier n < shard.g6
// Output (stdout, one line): <boards> <min P> <min (2*P - x)>
// Any malformed or non-conforming record aborts with a diagnostic on stderr
// and a nonzero exit status (nothing is written to stdout).

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>

namespace {

typedef unsigned long long u64;
typedef std::uint32_t u32;

[[noreturn]] void fail(u64 lineNo, const char* msg) {
    std::fprintf(stderr, "error: line %llu: %s\n", lineNo, msg);
    std::exit(1);
}

[[noreturn]] void usage(const char* msg) {
    std::fprintf(stderr, "error: %s\nusage: verifier n   (3 <= n <= 14), graph6 on stdin\n", msg);
    std::exit(2);
}

int popc(u32 x) { return __builtin_popcount(x); }
int ctz(u32 x) { return __builtin_ctz(x); }

struct Enumerator {
    int n;
    u32 adj[14];          // adj[r]: bitmask of columns adjacent to row r
    int match[14];        // match[r]: column matched to row r on current branch
    u64 cnt[14][14];      // cnt[r][c]: number of perfect matchings using edge (r,c)
    u64 P;                // number of perfect matchings

    void reset() {
        std::memset(cnt, 0, sizeof(cnt));
        P = 0;
    }

    void dfs(u32 rowsLeft, u32 colsUsed) {
        if (rowsLeft == 0) {
            ++P;
            for (int r = 0; r < n; ++r) ++cnt[r][match[r]];
            return;
        }
        // Branch on the unused row with the fewest unused candidate columns.
        int best = -1, bestDeg = 1000;
        u32 rl = rowsLeft;
        while (rl) {
            int r = ctz(rl);
            rl &= rl - 1;
            int d = popc(adj[r] & ~colsUsed);
            if (d < bestDeg) {
                bestDeg = d;
                best = r;
                if (d == 0) return;  // dead branch
            }
        }
        u32 choices = adj[best] & ~colsUsed;
        u32 nextRows = rowsLeft & ~(1u << best);
        while (choices) {
            int c = ctz(choices);
            choices &= choices - 1;
            match[best] = c;
            dfs(nextRows, colsUsed | (1u << c));
        }
    }
};

}  // namespace

int main(int argc, char** argv) {
    if (argc != 2) usage("expected exactly one argument");
    // Strict parse of n.
    const char* a = argv[1];
    if (*a == '\0') usage("empty argument");
    long nv = 0;
    for (const char* p = a; *p; ++p) {
        if (*p < '0' || *p > '9') usage("argument is not a decimal integer");
        nv = nv * 10 + (*p - '0');
        if (nv > 1000) usage("argument out of range");
    }
    if (nv < 3 || nv > 14) usage("n must be in 3..14");
    const int n = static_cast<int>(nv);
    const int N = 2 * n;
    const int totalBits = N * (N - 1) / 2;
    const int dataBytes = (totalBits + 5) / 6;
    const std::size_t expectedLen = 1 + static_cast<std::size_t>(dataBytes);

    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);

    Enumerator E;
    E.n = n;

    u64 boards = 0;
    u64 minP = 0, minV = 0;
    bool haveAny = false;

    std::string line;
    u64 lineNo = 0;
    while (std::getline(std::cin, line)) {
        ++lineNo;
        if (!line.empty() && line.back() == '\r') line.pop_back();

        // Optional graph6 header, only permitted at the very start of the stream.
        static const char hdr[] = ">>graph6<<";
        const std::size_t hdrLen = sizeof(hdr) - 1;
        if (lineNo == 1 && line.compare(0, hdrLen, hdr) == 0) line.erase(0, hdrLen);

        if (line.empty()) fail(lineNo, "empty record");
        if (line[0] == ':' || line[0] == ';') fail(lineNo, "sparse6 encoding not accepted");
        if (line[0] == '&') fail(lineNo, "digraph6 encoding not accepted");
        if (line.size() >= 2 && line[0] == '>' && line[1] == '>') fail(lineNo, "unexpected header");
        for (char ch : line) {
            unsigned char u = static_cast<unsigned char>(ch);
            if (u < 63 || u > 126) fail(lineNo, "character outside graph6 range 63..126");
        }
        if (static_cast<unsigned char>(line[0]) == 126)
            fail(lineNo, "multi-byte vertex count not valid for this order");
        int order = static_cast<unsigned char>(line[0]) - 63;
        if (order != N) fail(lineNo, "vertex count does not equal 2n");
        if (line.size() != expectedLen) fail(lineNo, "invalid record length");

        // Decode upper triangle: for j = 1..N-1, for i = 0..j-1.
        for (int r = 0; r < n; ++r) E.adj[r] = 0;
        int deg[28];
        for (int v = 0; v < N; ++v) deg[v] = 0;
        int k = 0;
        for (int j = 1; j < N; ++j) {
            for (int i = 0; i < j; ++i, ++k) {
                int byte = static_cast<unsigned char>(line[1 + k / 6]) - 63;
                int bit = (byte >> (5 - (k % 6))) & 1;
                if (!bit) continue;
                bool iRow = i < n, jRow = j < n;
                if (iRow == jRow) fail(lineNo, "edge within a color class");
                // i < j, so i is the row and j is the column.
                E.adj[i] |= 1u << (j - n);
                ++deg[i];
                ++deg[j];
            }
        }
        // Padding bits must be zero.
        for (; k < dataBytes * 6; ++k) {
            int byte = static_cast<unsigned char>(line[1 + k / 6]) - 63;
            if ((byte >> (5 - (k % 6))) & 1) fail(lineNo, "nonzero padding bits");
        }
        for (int v = 0; v < N; ++v)
            if (deg[v] != 3) fail(lineNo, "graph is not 3-regular");

        // Exact enumeration of perfect matchings.
        E.reset();
        E.dfs((n == 32 ? 0u : ((1u << n) - 1u)), 0u);
        const u64 P = E.P;

        // Consistency checks: every row and every column is covered exactly once
        // in every matching, so the per-edge counts at each vertex sum to P;
        // non-edges must have zero count.
        for (int r = 0; r < n; ++r) {
            u64 s = 0;
            for (int c = 0; c < n; ++c) {
                if (!((E.adj[r] >> c) & 1u) && E.cnt[r][c] != 0)
                    fail(lineNo, "internal error: non-edge used");
                s += E.cnt[r][c];
            }
            if (s != P) fail(lineNo, "internal error: row count mismatch");
        }
        for (int c = 0; c < n; ++c) {
            u64 s = 0;
            for (int r = 0; r < n; ++r) s += E.cnt[r][c];
            if (s != P) fail(lineNo, "internal error: column count mismatch");
        }

        // Minimum of 2*P - x over every edge of this board.
        bool haveEdge = false;
        u64 boardMinV = 0;
        for (int r = 0; r < n; ++r) {
            u32 m = E.adj[r];
            while (m) {
                int c = ctz(m);
                m &= m - 1;
                u64 x = E.cnt[r][c];
                if (x > P) fail(lineNo, "internal error: edge count exceeds P");
                u64 v = 2 * P - x;
                if (!haveEdge || v < boardMinV) {
                    boardMinV = v;
                    haveEdge = true;
                }
            }
        }
        if (!haveEdge) fail(lineNo, "internal error: board has no edges");

        if (!haveAny) {
            minP = P;
            minV = boardMinV;
            haveAny = true;
        } else {
            if (P < minP) minP = P;
            if (boardMinV < minV) minV = boardMinV;
        }
        ++boards;
    }
    if (std::cin.bad()) {
        std::fprintf(stderr, "error: read failure on stdin\n");
        return 1;
    }
    if (!haveAny) {
        std::fprintf(stderr, "error: no boards read; minima undefined\n");
        return 3;
    }

    std::printf("%llu %llu %llu\n", boards, minP, minV);
    return 0;
}
