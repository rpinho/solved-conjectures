#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <vector>

using Triple = std::array<int, 3>;
using Table = std::map<Triple, std::vector<int>>;
constexpr Triple partitions[] = {{0,0,0},{0,0,1},{0,1,0},{0,1,1},{0,1,2}};

struct Enumeration {
    int columns;
    int port_rows;
    std::vector<int> rows;
    std::vector<int> remaining;
    std::array<std::vector<int>, 4> supports;
    Table profiles;
    Table connected_caps;
    uint64_t boards = 0;

    Enumeration(int n, Triple ports)
        : columns(n), port_rows(*std::max_element(ports.begin(), ports.end()) + 1),
          rows(n + 1), remaining(n, 3) {
        for (int mask = 0; mask < (1 << n); ++mask) {
            int size = __builtin_popcount(unsigned(mask));
            if (size <= 3) supports[size].push_back(mask);
        }
        enumerate(0, 0, ports);
    }

    int count(int row, int omitted, int available) const {
        if (row == columns + 1) return available == 0;
        if (row == omitted) return count(row + 1, omitted, available);
        int total = 0;
        for (int choices = available & rows[row]; choices; choices &= choices - 1) {
            int bit = choices & -choices;
            total += count(row + 1, omitted, available ^ bit);
        }
        return total;
    }

    bool bridge_free(int vertex, int parent, int& clock, std::vector<int>& seen,
                     std::vector<int>& low, const std::vector<int>& adjacency) const {
        seen[vertex] = low[vertex] = ++clock;
        for (int neighbors = adjacency[vertex]; neighbors; neighbors &= neighbors - 1) {
            int next = __builtin_ctz(unsigned(neighbors));
            if (next == parent) continue;
            if (!seen[next]) {
                if (!bridge_free(next, vertex, clock, seen, low, adjacency)) return false;
                if (low[next] > seen[vertex]) return false;
                low[vertex] = std::min(low[vertex], low[next]);
            } else {
                low[vertex] = std::min(low[vertex], seen[next]);
            }
        }
        return true;
    }

    bool cap_is_three_edge_connected() const {
        int order = columns + 1;
        std::vector<int> adjacency(2 * order);
        for (int row = 0; row < order; ++row) {
            int mask = rows[row];
            if (row < 3) mask |= 1 << columns;
            adjacency[row] = mask << order;
            for (; mask; mask &= mask - 1) {
                int column = __builtin_ctz(unsigned(mask)) + order;
                adjacency[column] |= 1 << row;
            }
        }
        for (int row = 0; row < order; ++row) {
            int neighbors = adjacency[row];
            for (; neighbors; neighbors &= neighbors - 1) {
                int column = __builtin_ctz(unsigned(neighbors));
                adjacency[row] ^= 1 << column;
                adjacency[column] ^= 1 << row;
                int clock = 0;
                std::vector<int> seen(2 * order), low(2 * order);
                if (!bridge_free(0, -1, clock, seen, low, adjacency) || clock != 2 * order)
                    return false;
                adjacency[row] ^= 1 << column;
                adjacency[column] ^= 1 << row;
            }
        }
        return true;
    }

    void enumerate(int row, int different_columns, Triple ports) {
        if (row == columns + 1) {
            ++boards;
            Triple counts{};
            for (int j = 0; j < port_rows; ++j) counts[j] = count(0, j, (1 << columns) - 1);
            Triple profile = {counts[ports[0]], counts[ports[1]], counts[ports[2]]};
            profiles.try_emplace(profile, rows);
            if (port_rows == 3 && columns <= 10 &&
                !connected_caps.count(profile) && cap_is_three_edge_connected())
                connected_caps.emplace(profile, rows);
            return;
        }

        // Columns are ordered by their row prefixes. Within a block of equal
        // prefixes the next row's bits must be in descending order when
        // read from the highest bit to the lowest bit, like the row masks.
        int equal_neighbors = ((1 << (columns - 1)) - 1) ^ different_columns;
        int degree = 3 - std::count(ports.begin(), ports.end(), row);
        int forbidden = 0;
        int required = 0;
        for (int j = 0; j < columns; ++j) {
            if (!remaining[j]) forbidden |= 1 << j;
            if (remaining[j] == columns + 1 - row) required |= 1 << j;
        }
        for (int mask : supports[degree]) {
            if ((mask & forbidden) || (mask & required) != required) continue;
            if ((mask & ~(mask >> 1) & equal_neighbors) != 0) continue;
            if (row > port_rows && mask > rows[row - 1]) continue;
            rows[row] = mask;
            for (int j = 0; j < columns; ++j) remaining[j] -= (mask >> j) & 1;
            enumerate(row + 1, different_columns | ((mask ^ (mask >> 1)) & equal_neighbors), ports);
            for (int j = 0; j < columns; ++j) remaining[j] += (mask >> j) & 1;
        }
    }
};

bool compatible(Triple ports, Triple endpoints) {
    for (int i = 0; i < 3; ++i)
        for (int j = i + 1; j < 3; ++j)
            if (ports[i] == ports[j] && endpoints[i] == endpoints[j]) return false;
    return true;
}

bool dominates(Triple left, Triple right) {
    for (int i = 0; i < 3; ++i)
        if (left[i] > right[i]) return false;
    return true;
}

int sum(Triple profile) {
    return profile[0] + profile[1] + profile[2];
}

std::set<Triple> frontier(const std::set<Triple>& all) {
    std::set<Triple> result;
    for (Triple candidate : all)
        if (std::none_of(result.begin(), result.end(), [&](Triple smaller) {
                return dominates(smaller, candidate);
            }))
            result.insert(candidate);
    return result;
}

std::ostream& operator<<(std::ostream& out, Triple triple) {
    return out << '(' << triple[0] << ',' << triple[1] << ',' << triple[2] << ')';
}

int main(int argc, char** argv) {
    int last = argc == 2 ? std::stoi(argv[1]) : 11;
    assert(last >= 2 && last <= 11);
    Table capped_previous;
    for (int n = 2; n <= last; ++n) {
        std::array<Table, 5> current;
        Table capped;
        std::cout << "columns " << n << std::endl;
        for (int k = 0; k < 5; ++k) {
            Enumeration enumeration(n, partitions[k]);
            std::cout << "  " << partitions[k] << ": " << enumeration.boards
                      << " boards, " << enumeration.profiles.size() << " profiles" << std::endl;
            current[k] = std::move(enumeration.profiles);
            if (k == 4) capped = std::move(enumeration.connected_caps);
        }
        for (int k : {0, 4}) {
            std::set<Triple> all;
            for (int pattern = 0; pattern < 5; ++pattern)
                if (compatible(partitions[pattern], partitions[k]))
                    for (const auto& item : current[pattern]) all.insert(item.first);
            auto minimal = frontier(all);
            std::cout << "  far " << partitions[k] << ":";
            for (Triple profile : minimal) std::cout << ' ' << profile;
            std::cout << '\n';
            if (k == 0 && !capped_previous.empty()) {
                int new_minimum = sum(*minimal.begin());
                for (Triple profile : minimal) new_minimum = std::min(new_minimum, sum(profile));
                int old_minimum = std::numeric_limits<int>::max();
                for (const auto& [base, rows] : capped_previous)
                    old_minimum = std::min(old_minimum, sum({base[0], 2 * base[1], 2 * base[2]}));
                assert(new_minimum < old_minimum);
                std::cout << "  equal weights: " << new_minimum << " < " << old_minimum << '\n';
            }
            if (k == 4) {
                if (n <= 10) std::cout << "  capped profiles: " << capped.size() << '\n';
                std::cout << "  caps lacking strict coordinatewise descent:\n";
                for (const auto& [base, rows] : capped_previous) {
                    Triple profile = {base[0], 2 * base[1], 2 * base[2]};
                    if (std::any_of(minimal.begin(), minimal.end(), [&](Triple option) {
                            return option != profile && dominates(option, profile);
                        })) continue;
                    std::cout << "    " << profile;
                    std::cout << (minimal.count(profile) ? " tie:" : " no domination:");
                    for (int mask : rows) std::cout << ' ' << mask;
                    std::cout << '\n';
                }
                if (n == 7) {
                    Triple optimum = {7, 17, 17};
                    for (int pattern = 0; pattern < 5; ++pattern) {
                        auto position = current[pattern].find(optimum);
                        if (position == current[pattern].end()) continue;
                        std::cout << "  witness " << optimum << " ports " << partitions[pattern] << ':';
                        for (int mask : position->second) std::cout << ' ' << mask;
                        std::cout << '\n';
                        break;
                    }
                }
            }
        }
        capped_previous = std::move(capped);
    }
}
