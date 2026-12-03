#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <set>
#include <string>
#include <thread>
#include <vector>

constexpr int max_n = 12, max_k = 4;
using U64 = uint64_t;
using Row = std::array<int, max_n>;
using Matrix = std::array<Row, max_n>;
using Masks = std::array<unsigned, max_k + 1>;

struct Result {
    U64 count[2]{};
    U64 min[2]{UINT64_MAX, UINT64_MAX};
    Matrix witness[2]{};
    void record(int cls, U64 permanent, const Matrix& a) {
        ++count[cls];
        if (permanent < min[cls] || (permanent == min[cls] && a < witness[cls])) {
            min[cls] = permanent;
            witness[cls] = a;
        }
    }
    void merge(const Result& other) {
        for (int cls = 0; cls < 2; ++cls) {
            if (other.count[cls]) {
                record(cls, other.min[cls], other.witness[cls]);
                count[cls] += other.count[cls] - 1;
            }
        }
    }
};

int pop(unsigned x) { return __builtin_popcount(x); }
int first(unsigned x) { return __builtin_ctz(x); }

struct Permanent {
    U64 memo[1 << max_n]{};
    U64 stamp[1 << max_n]{};
    U64 generation = 0;
    unsigned support[max_n]{};
    const Matrix* matrix = nullptr;
    int order[max_n]{};

    U64 sum(unsigned available, int depth) {
        if (!available) return 1;
        if (stamp[available] == generation) return memo[available];
        int row = order[depth];
        U64 value = 0;
        for (unsigned choices = available & support[row]; choices; choices &= choices - 1) {
            int col = first(choices);
            value += (*matrix)[row][col] * sum(available ^ (1u << col), depth + 1);
        }
        stamp[available] = generation;
        return memo[available] = value;
    }
    U64 evaluate(const Matrix& a, int size) {
        matrix = &a;
        int n = size;
        ++generation;
        unsigned used = 0;
        for (int i = 0; i < n; ++i) {
            support[i] = 0;
            for (int j = 0; j < n; ++j)
                if (a[i][j]) support[i] |= 1u << j;
        }
        // Prefer rows with fewer new columns to limit the number of DP states.
        unsigned rows = (1u << n) - 1;
        for (int i = 0; i < n; ++i) {
            int best = -1, score = 100;
            for (unsigned r = rows; r; r &= r - 1) {
                int j = first(r);
                int candidate = 4 * pop(support[j] & ~used) + pop(support[j]);
                if (candidate < score) {
                    best = j;
                    score = candidate;
                }
            }
            order[i] = best;
            used |= support[best];
            rows ^= 1u << best;
        }
        return sum((1u << n) - 1, 0);
    }
};

struct State {
    Matrix a{};
    Row capacity{};
    std::array<Masks, max_n> masks{};
    std::array<U64, max_n> codes{};
    std::array<unsigned, max_n> earlier_equal{};
    unsigned boundaries = 0;
    bool nonbinary = false;
};

struct Blocks {
    std::array<unsigned, max_n> set{};
    int count = 0;
};

struct Search {
    int n, k, split;
    unsigned full;
    Permanent permanent;
    Result result;
    std::vector<State>* jobs;

    Search(int size, int degree, int split_depth, std::vector<State>* queue = nullptr)
        : n(size), k(degree), split(split_depth), full((1u << n) - 1), jobs(queue) {}

    U64 profile(const Masks& m, U64 row, const Blocks& blocks, Blocks* refined = nullptr) const {
        U64 code = 0;
        for (int b = 0; b < blocks.count; ++b) {
            unsigned block = blocks.set[b];
            if ((block & (block - 1)) == 0) {
                U64 v = (row >> (3 * (n - 1 - first(block)))) & 7;
                code = (code << 3) | v;
                if (refined) refined->set[refined->count++] = block;
                continue;
            }
            for (int v = k; v >= 0 && block; --v) {
                unsigned part = block & m[v];
                if (!part) continue;
                int len = pop(part);
                // Binary 001 repeated len times, multiplied by the base-eight digit.
                code = (code << (3 * len)) | (((U64{1} << (3 * len)) / 7) * v);
                if (refined) refined->set[refined->count++] = part;
                block ^= part;
            }
        }
        return code;
    }

    bool greater(const State& s, unsigned rows, int depth, const Blocks& blocks,
                 bool complete) const {
        if (complete && depth == n - 1) return false;
        for (unsigned remaining = rows; remaining; remaining &= remaining - 1) {
            int i = first(remaining);
            if (s.earlier_equal[i] & rows) continue;
            U64 code = profile(s.masks[i], s.codes[i], blocks);
            if (code > s.codes[depth]) return true;
            if (code == s.codes[depth] && (rows & (rows - 1))) {
                Blocks refined;
                if (blocks.count == n) {
                    if (greater(s, rows ^ (1u << i), depth + 1, blocks, complete)) return true;
                    continue;
                }
                profile(s.masks[i], s.codes[i], blocks, &refined);
                if (greater(s, rows ^ (1u << i), depth + 1, refined, complete)) return true;
            }
        }
        return false;
    }

    void extend(State& s, int depth, int col, int left, int capacity_left,
                U64 code, unsigned boundaries,
                bool nonbinary) {
        if (col == n) {
            if (left) return;
            s.codes[depth] = code;
            unsigned earlier_equal = 0;
            for (int i = 0; i < depth; ++i)
                if (s.codes[i] == code) earlier_equal |= 1u << i;
            s.earlier_equal[depth] = earlier_equal;
            Masks& mask = s.masks[depth];
            mask.fill(0);
            for (int j = 0; j < n; ++j) mask[s.a[depth][j]] |= 1u << j;
            Blocks start;
            start.set[start.count++] = full;
            if (greater(s, (1u << (depth + 1)) - 1, 0, start, depth + 1 == n)) return;
            auto saved = s.boundaries;
            auto saved_class = s.nonbinary;
            s.boundaries = boundaries;
            s.nonbinary = nonbinary;
            visit(s, depth + 1);
            s.boundaries = saved;
            s.nonbinary = saved_class;
            return;
        }
        bool new_block = s.boundaries & (1u << col);
        int hi = std::min(left, s.capacity[col]);
        if (!new_block) hi = std::min(hi, s.a[depth][col - 1]);
        int lo = std::max(0, s.capacity[col] - (n - depth - 1) * k);
        if (depth) {
            // Equal prefixes require the new row's next digit to be no larger.
            if (code == (s.codes[depth - 1] >> (3 * (n - col))))
                hi = std::min(hi, s.a[depth - 1][col]);
        }
        int other_capacity = capacity_left - s.capacity[col];
        lo = std::max(lo, left - other_capacity);
        for (int v = hi; v >= lo; --v) {
            s.a[depth][col] = v;
            s.capacity[col] -= v;
            unsigned next = boundaries;
            if (new_block || v != s.a[depth][col - 1]) next |= 1u << col;
            extend(s, depth, col + 1, left - v, other_capacity, (code << 3) | v, next, nonbinary || v > 1);
            s.capacity[col] += v;
        }
    }

    void visit(State& s, int depth) {
        if (depth == split && jobs) {
            jobs->push_back(s);
        } else if (depth == n) {
            result.record(s.nonbinary, permanent.evaluate(s.a, n), s.a);
        } else {
            extend(s, depth, 0, k, (n - depth) * k, 0, 0, s.nonbinary);
        }
    }
};

U64 defining_sum(const Matrix& a, int n) {
    Row perm{};
    for (int i = 0; i < n; ++i) perm[i] = i;
    U64 total = 0;
    do {
        U64 term = 1;
        for (int i = 0; i < n && term; ++i) term *= a[i][perm[i]];
        total += term;
    } while (std::next_permutation(perm.begin(), perm.begin() + n));
    return total;
}

int64_t ryser(const Matrix& a, int n) {
    int64_t answer = 0;
    for (unsigned set = 0; set < (1u << n); ++set) {
        int64_t product = 1;
        for (int i = 0; i < n; ++i) {
            int sum = 0;
            for (unsigned cols = set; cols; cols &= cols - 1) sum += a[i][first(cols)];
            product *= sum;
        }
        answer += (n - pop(set)) % 2 ? -product : product;
    }
    return answer;
}

// Tiny-case cross-check: independently canonicalize a fully labeled matrix.
Matrix brute_orbit_key(const Matrix& a, int n) {
    Row order{};
    for (int i = 0; i < n; ++i) order[i] = i;
    Matrix best{};
    do {
        Matrix columns{}, candidate{};
        for (int j = 0; j < n; ++j)
            for (int i = 0; i < n; ++i) columns[j][i] = a[order[i]][j];
        std::sort(columns.begin(), columns.begin() + n, std::greater<Row>());
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) candidate[i][j] = columns[j][i];
        best = std::max(best, candidate);
    } while (std::next_permutation(order.begin(), order.begin() + n));
    return best;
}

void labeled(Matrix& a, Row& rows, Row& cols, int n, int cell, bool nonbinary,
             Result& out, std::array<std::set<Matrix>, 2>& orbits) {
    if (cell == n * n) {
        out.record(nonbinary, defining_sum(a, n), a);
        orbits[nonbinary].insert(brute_orbit_key(a, n));
        return;
    }
    int i = cell / n, j = cell % n;
    int low = std::max(j == n - 1 ? rows[i] : 0, i == n - 1 ? cols[j] : 0);
    int high = std::min(rows[i], cols[j]);
    for (int v = low; v <= high; ++v) {
        a[i][j] = v;
        rows[i] -= v;
        cols[j] -= v;
        labeled(a, rows, cols, n, cell + 1, nonbinary || v >= 2, out, orbits);
        rows[i] += v;
        cols[j] += v;
    }
}

Result run(int n, int k, int workers) {
    State initial;
    initial.capacity.fill(k);
    initial.boundaries = 1;
    std::vector<State> jobs;
    Search generator(n, k, std::min(4, n - 1), &jobs);
    generator.visit(initial, 0);
    std::cout << "prefix jobs " << jobs.size() << std::endl;
    std::reverse(jobs.begin(), jobs.end());
    std::atomic<size_t> next{0}, done{0};
    size_t interval = std::max<size_t>(1, jobs.size() / 10);
    std::vector<Result> partial(workers);
    std::vector<std::thread> threads;
    for (int worker = 0; worker < workers; ++worker) {
        threads.emplace_back([&, worker] {
            Search search(n, k, -1);
            for (;;) {
                size_t job = next.fetch_add(1);
                if (job >= jobs.size()) break;
                search.visit(jobs[job], generator.split);
                size_t finished = done.fetch_add(1) + 1;
                if (workers > 1 && finished % interval == 0 && finished < jobs.size())
                    std::cerr << "completed " + std::to_string(finished) + " of " +
                                     std::to_string(jobs.size()) + " prefix jobs\n";
            }
            partial[worker] = search.result;
        });
    }
    for (auto& thread : threads) thread.join();
    Result result;
    for (const auto& p : partial) result.merge(p);
    return result;
}

void print_result(const Result& result, int n) {
    for (int cls = 0; cls < 2; ++cls) {
        const char* name = cls ? "nonbinary" : "binary";
        std::cout << name << " count " << result.count[cls];
        if (!result.count[cls]) {
            std::cout << " minimum absent\n";
            continue;
        }
        const Matrix& a = result.witness[cls];
        int64_t check = ryser(a, n);
        if (check < 0 || static_cast<U64>(check) != result.min[cls]) std::abort();
        std::cout << " minimum " << result.min[cls] << " Ryser " << check << '\n';
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) std::cout << a[i][j] << (j + 1 == n ? '\n' : ' ');
        }
    }
}

int main(int argc, char** argv) {
    auto start = std::chrono::steady_clock::now();
    if (argc == 2 && std::string(argv[1]) == "validate") {
        for (int n = 1; n <= 4; ++n) {
            for (int k = 1; k <= max_k; ++k) {
                Matrix a{};
                Row rows{}, cols{};
                rows.fill(k);
                cols.fill(k);
                Result brute;
                std::array<std::set<Matrix>, 2> orbits;
                labeled(a, rows, cols, n, 0, false, brute, orbits);
                std::cout << "n " << n << " k " << k << '\n';
                Result reduced = run(n, k, 1);
                for (int cls = 0; cls < 2; ++cls) {
                    std::cout << (cls ? "nonbinary" : "binary")
                              << " labeled " << brute.count[cls]
                              << " brute orbits " << orbits[cls].size()
                              << " reduced " << reduced.count[cls] << " minima ";
                    if (brute.min[cls] != reduced.min[cls] ||
                        orbits[cls].size() != reduced.count[cls]) std::abort();
                    if (brute.count[cls]) std::cout << brute.min[cls] << ' ' << reduced.min[cls];
                    else std::cout << "absent absent";
                    std::cout << '\n';
                }
            }
        }
    } else if (argc == 4) {
        int n = std::stoi(argv[1]), k = std::stoi(argv[2]), workers = std::stoi(argv[3]);
        if (n < 1 || n > max_n || k < 1 || k > max_k || workers < 1) return 2;
        std::cout << "n " << n << " k " << k << " workers " << workers << '\n';
        print_result(run(n, k, workers), n);
    } else {
        std::cerr << "Usage: referee validate | referee n k workers\n";
        return 2;
    }
    std::cout << "wall seconds "
              << std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count()
              << '\n';
}
