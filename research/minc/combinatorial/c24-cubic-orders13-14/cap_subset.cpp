#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>

using Profile = std::array<int, 3>;

struct Witness {
    std::string graph;
    int row;
    int column;
    int permanent;
    int through;

    int score() const { return 2 * permanent - through; }
};

// A state is the used-column mask. Its population determines the next row.
class Counter {
public:
    explicit Counter(int order)
        : order(order), full((1u << order) - 1), rows(order),
          seen(full + 1), suffix(full + 1), prefix(full + 1) {
        postorder.reserve(full + 1);
    }

    bool read(const std::string& graph) {
        const int vertices = 2 * order;
        const int edges = vertices * (vertices - 1) / 2;
        if (graph.size() != 1u + (edges + 5u) / 6u || graph.front() != 63 + vertices ||
            !std::all_of(graph.begin(), graph.end(), [](char c) { return 63 <= c && c <= 126; })) {
            return false;
        }
        std::fill(rows.begin(), rows.end(), 0);
        std::array<int, 15> degrees{};
        int bit = 0;
        for (int second = 1; second < vertices; ++second) {
            for (int first = 0; first < second; ++first, ++bit) {
                if (!set(graph, bit)) continue;
                if (first >= order || second < order) return false;
                int column = second - order;
                rows[first] |= 1u << column;
                ++degrees[column];
            }
        }
        while (bit % 6 != 0) {
            if (set(graph, bit++)) return false;
        }
        for (int i = 0; i < order; ++i) {
            if (degrees[i] != 3 || __builtin_popcount(rows[i]) != 3) return false;
        }
        return true;
    }

    bool count(const std::string& graph, std::set<Profile>& profiles) {
        ++generation;
        postorder.clear();
        const int permanent = visit(0, 0);
        if (permanent <= 0) return false;
        if (permanent < minimum) {
            minimum = permanent;
            minimum_graph = graph;
        }
        prefix[0] = 1;
        std::array<Profile, 15> counts{};
        std::array<int, 15> entries{};
        for (auto mask = postorder.rbegin(); mask != postorder.rend(); ++mask) {
            const int row = __builtin_popcount(*mask);
            if (row == order || suffix[*mask] == 0) continue;
            for (unsigned choices = rows[row] & ~*mask; choices != 0; choices &= choices - 1) {
                const unsigned bit = choices & -choices;
                const unsigned next = *mask | bit;
                if (suffix[next] == 0) continue;
                prefix[next] += prefix[*mask];
                through[row][__builtin_ctz(bit)] += prefix[*mask] * suffix[next];
            }
        }
        for (int row = 0; row < order; ++row) {
            for (unsigned choices = rows[row]; choices != 0; choices &= choices - 1) {
                const int column = __builtin_ctz(choices);
                const int count = through[row][column];
                if (count <= 0) return false;
                const int score = 2 * permanent - count;
                if (witnesses.empty() || score < witnesses.front().score()) witnesses.clear();
                if (witnesses.empty() || score == witnesses.front().score()) {
                    witnesses.push_back({graph, row, column, permanent, count});
                }
                counts[column][entries[column]++] = count;
                through[row][column] = 0;
            }
        }
        if (prefix[full] != permanent) return false;
        for (int column = 0; column < order; ++column) {
            auto& profile = counts[column];
            if (profile[0] + profile[1] + profile[2] != permanent) return false;
            std::sort(profile.begin(), profile.end());
            profiles.insert(profile);
        }
        return true;
    }

    void report() const {
        std::cerr << "binary " << minimum << ' ' << minimum_graph << '\n';
        for (const auto& w : witnesses) {
            std::cerr << "marked " << w.score() << ' ' << w.permanent << ' ' << w.through
                      << ' ' << w.row << ' ' << w.column << ' ' << w.graph << '\n';
        }
    }

private:
    static bool set(const std::string& graph, int bit) {
        return ((graph[1 + bit / 6] - 63) >> (5 - bit % 6)) & 1;
    }

    int visit(unsigned mask, int row) {
        if (seen[mask] == generation) return suffix[mask];
        seen[mask] = generation;
        prefix[mask] = 0;
        int count = row == order;
        if (row < order) {
            for (unsigned choices = rows[row] & ~mask; choices != 0; choices &= choices - 1) {
                count += visit(mask | (choices & -choices), row + 1);
            }
        }
        postorder.push_back(mask);
        return suffix[mask] = count;
    }

    int order;
    unsigned full;
    std::vector<unsigned> rows;
    std::vector<std::uint64_t> seen;
    std::vector<int> suffix;
    std::vector<int> prefix;
    std::vector<unsigned> postorder;
    int through[15][15]{};
    std::uint64_t generation = 0;
    int minimum = 1 << 24;
    std::string minimum_graph;
    std::vector<Witness> witnesses;
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int order = std::stoi(argv[1]);
    if (order < 3 || order > 15) return 2;
    Counter counter(order);
    std::set<Profile> profiles;
    std::string graph;
    std::uint64_t boards = 0;
    while (std::getline(std::cin, graph)) {
        if (!counter.read(graph) || !counter.count(graph, profiles)) {
            std::cerr << "Invalid cubic graph or count at record " << boards + 1 << '\n';
            return 1;
        }
        ++boards;
    }
    if (!std::cin.eof() || std::cin.bad() || boards == 0) return 1;
    for (const auto& [a, b, c] : profiles) std::cout << a << ' ' << b << ' ' << c << '\n';
    std::cerr << boards << " boards, " << profiles.size() << " profiles\n";
    counter.report();
}
