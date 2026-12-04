#include <algorithm>
#include <unordered_map>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using Mask = std::uint64_t;
using Count = std::uint64_t;

class Counter {
public:
    explicit Counter(int order)
        : rows(order) {}

    std::vector<Mask> rows;

    Count permanent() {
        order_rows();
        counts.clear();
        return count(0, 0);
    }

private:
    std::unordered_map<Mask, Count> counts;
    std::vector<Mask> ordered, required;

    void order_rows() {
        const auto n = rows.size();
        std::vector<Mask> remaining = rows;
        ordered.clear();
        required.assign(n + 1, 0);
        Mask seen = 0;
        while (!remaining.empty()) {
            Mask once = 0, twice = 0;
            for (Mask row : remaining) {
                twice |= once & row;
                once |= row;
            }
            int best = 100;
            auto selected = remaining.begin();
            for (auto row = remaining.begin(); row != remaining.end(); ++row) {
                const Mask expires = *row & ~twice;
                const Mask frontier = (seen | *row) & (once ^ expires);
                const int size = __builtin_popcountll(frontier);
                if (size < best) {
                    best = size;
                    selected = row;
                }
            }
            required[ordered.size()] = seen & ~once;
            seen |= *selected;
            ordered.push_back(*selected);
            remaining.erase(selected);
        }
    }

    Count count(int row, Mask used) {
        if (row == static_cast<int>(rows.size())) return 1;
        if ((required[row] & used) != required[row]) return 0;
        if (const auto found = counts.find(used); found != counts.end()) return found->second;
        Count total = 0;
        for (Mask left = ordered[row] & ~used; left; left &= left - 1)
            total += count(row + 1, used | (left & -left));
        return counts[used] = total;
    }
};

void circulant_minimum(int order) {
    Counter counter(order);
    Count best = std::numeric_limits<Count>::max();
    int first = 0, second = 0;
    for (int a = 1; a < order; ++a) {
        for (int b = a + 1; b < order; ++b) {
            for (int row = 0; row < order; ++row) {
                counter.rows[row] = (Mask{1} << row) | (Mask{1} << ((row + a) % order))
                    | (Mask{1} << ((row + b) % order));
            }
            const Count value = counter.permanent();
            if (value < best) {
                best = value;
                first = a;
                second = b;
            }
        }
    }
    std::cout << "circulant " << order << ' ' << best << " 0 " << first << ' ' << second
              << std::endl;
}

int main() {
    for (int order = 33; order <= 35; ++order) circulant_minimum(order);
}
