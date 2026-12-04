#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>

using Profile = std::array<int, 3>;

struct CapCounter {
    explicit CapCounter(int size) : order(size), rows(size), neighbors(2 * size) {}

    int order;
    std::vector<unsigned> rows;
    std::vector<unsigned> neighbors;
    int counts[16][16]{};

    void read(const std::string& word) {
        assert(word[0] == 63 + 2 * order);
        std::fill(rows.begin(), rows.end(), 0);
        std::fill(neighbors.begin(), neighbors.end(), 0);
        int bit = 0;
        for (int vertex = 1; vertex < 2 * order; ++vertex) {
            for (int previous = 0; previous < vertex; ++previous, ++bit) {
                if (!(((word[1 + bit / 6] - 63) >> (5 - bit % 6)) & 1)) continue;
                assert(previous < order && vertex >= order);
                rows[previous] |= 1u << (vertex - order);
                neighbors[previous] |= 1u << vertex;
                neighbors[vertex] |= 1u << previous;
            }
        }
        for (unsigned links : neighbors) assert(__builtin_popcount(links) == 3);
    }

    int matchings(int row, unsigned free) {
        if (row == order) return 1;
        int total = 0;
        for (unsigned choices = rows[row] & free; choices; choices &= choices - 1) {
            int column = __builtin_ctz(choices);
            int count = matchings(row + 1, free ^ (1u << column));
            counts[row][column] += count;
            total += count;
        }
        return total;
    }

    bool visit(int v, int parent, int* seen, int* low, int& time) const {
        seen[v] = low[v] = ++time;
        for (unsigned links = neighbors[v]; links; links &= links - 1) {
            int w = __builtin_ctz(links);
            if (w == parent) continue;
            if (seen[w]) {
                low[v] = std::min(low[v], seen[w]);
            } else {
                if (!visit(w, v, seen, low, time) || low[w] > seen[v]) return false;
                low[v] = std::min(low[v], low[w]);
            }
        }
        return true;
    }

    bool three_connected() {
        for (int row = 0; row < order; ++row) {
            for (unsigned links = rows[row]; links; links &= links - 1) {
                int vertex = order + __builtin_ctz(links);
                neighbors[row] ^= 1u << vertex;
                neighbors[vertex] ^= 1u << row;
                int seen[32]{}, low[32]{}, time = 0;
                bool reaches_all = visit(0, -1, seen, low, time) && time == 2 * order;
                neighbors[row] ^= 1u << vertex;
                neighbors[vertex] ^= 1u << row;
                if (!reaches_all) return false;
            }
        }
        return true;
    }

    Profile profile(int column) const {
        unsigned legs = neighbors[column + order];
        Profile result{};
        for (int& count : result) {
            count = counts[__builtin_ctz(legs)][column];
            legs &= legs - 1;
            assert(count > 0);
        }
        std::sort(result.begin(), result.end());
        return result;
    }
};

int main(int argc, char** argv) {
    assert(argc == 3);
    int order = std::stoi(argv[1]);
    assert(3 <= order && order <= 15);
    bool check_connectivity = std::stoi(argv[2]);
    CapCounter counter(order);
    std::map<Profile, bool> profiles;
    std::string word;
    uint64_t boards = 0;
    const int vertices = 2 * order;
    const std::size_t record_size = 1 + (vertices * (vertices - 1) / 2 + 5) / 6;
    while (std::getline(std::cin, word)) {
        if (word.size() != record_size || word.front() != 63 + vertices ||
            !std::all_of(word.begin(), word.end(), [](char c) { return 63 <= c && c <= 126; })) {
            std::cerr << "Invalid graph6 record " << boards + 1 << ": got " << word.size()
                      << " bytes, expected " << record_size << " for order " << order << '\n';
            return 1;
        }
        counter.read(word);
        for (auto& row : counter.counts) std::fill(std::begin(row), std::end(row), 0);
        int permanent = counter.matchings(0, (1u << order) - 1);
        int connected = -1;
        for (int column = 0; column < order; ++column) {
            auto p = counter.profile(column);
            assert(p[0] + p[1] + p[2] == permanent);
            bool& has_witness = profiles[p];
            if (check_connectivity && !has_witness) {
                if (connected == -1) connected = counter.three_connected();
                has_witness = connected;
            }
        }
        ++boards;
    }
    if (std::cin.bad() || !std::cin.eof()) {
        std::cerr << "Graph6 read failed after " << boards << " complete records\n";
        return 1;
    }
    for (const auto& [p, connected] : profiles)
        std::cout << p[0] << ' ' << p[1] << ' ' << p[2] << ' ' << connected << '\n';
    std::cerr << order << " rows: " << boards << " boards, " << profiles.size() << " profiles\n";
}
