#include <algorithm>
#include <unordered_map>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using Mask = std::uint32_t;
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
                const int size = __builtin_popcount(frontier);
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

std::vector<Mask> extend(const std::vector<Mask>& rows) {
    const int order = static_cast<int>(rows.size());
    const Mask added = Mask{1} << order;
    Counter counter(order + 1);
    Count best = std::numeric_limits<Count>::max();
    std::vector<Mask> witness;
    for (int row = 0; row < order; ++row) {
        for (int other = row + 1; other < order; ++other) {
            for (Mask first = rows[row]; first; first &= first - 1) {
                const Mask column = first & -first;
                for (Mask second = rows[other] & ~column; second; second &= second - 1) {
                    const Mask next_column = second & -second;
                    std::copy(rows.begin(), rows.end(), counter.rows.begin());
                    counter.rows[row] ^= added | column;
                    counter.rows[other] ^= added | next_column;
                    counter.rows[order] = added | column | next_column;
                    const Count value = counter.permanent();
                    if (value < best || (value == best && counter.rows < witness)) {
                        best = value;
                        witness = counter.rows;
                    }
                }
            }
        }
    }
    std::cout << "witness " << order + 1 << ' ' << best;
    for (Mask mask : witness) std::cout << ' ' << mask;
    std::cout << std::endl;
    return witness;
}

std::vector<Mask> improve(const std::vector<Mask>& rows) {
    const int order = static_cast<int>(rows.size());
    Counter counter(order);
    std::vector<Mask> witness = rows;
    counter.rows = witness;
    Count best = counter.permanent();
    while (true) {
        std::vector<Mask> improved;
        for (int row = 0; row < order; ++row) {
            for (int other = row + 1; other < order; ++other) {
                for (Mask first = witness[row] & ~witness[other]; first; first &= first - 1) {
                    const Mask column = first & -first;
                    for (Mask second = witness[other] & ~witness[row]; second; second &= second - 1) {
                        const Mask next_column = second & -second;
                        counter.rows = witness;
                        counter.rows[row] ^= column | next_column;
                        counter.rows[other] ^= column | next_column;
                        const Count value = counter.permanent();
                        if (value < best) {
                            best = value;
                            improved = counter.rows;
                        }
                    }
                }
            }
        }
        if (improved.empty()) break;
        witness = std::move(improved);
    }
    return witness;
}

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
    std::vector<Mask> rows{4616, 515, 265216, 2432, 66568, 1048834, 525316,
                           22, 176, 12320, 2097792, 2621504, 1327104, 131152,
                           49156, 137216, 98336, 163841, 270337, 532736, 1114176, 2113544};
    for (int order = 23; order <= 32; ++order) {
        rows = improve(extend(rows));
        Counter counter(order);
        counter.rows = rows;
        std::cout << "improved " << order << ' ' << counter.permanent();
        for (Mask mask : rows) std::cout << ' ' << mask;
        std::cout << std::endl;
        circulant_minimum(order);
    }
}
