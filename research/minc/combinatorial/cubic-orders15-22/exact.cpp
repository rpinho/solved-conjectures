#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using Mask = std::uint32_t;
using Count = std::uint64_t;

class Counter {
public:
    explicit Counter(int order)
        : rows(order), stamps(Mask{1} << order), counts(Mask{1} << order) {}

    std::vector<Mask> rows;

    Count permanent() {
        ++epoch;
        return count(0, 0);
    }

private:
    std::vector<unsigned> stamps;
    std::vector<Count> counts;
    unsigned epoch = 0;

    Count count(int row, Mask used) {
        if (row == static_cast<int>(rows.size())) return 1;
        if (stamps[used] == epoch) return counts[used];
        Count total = 0;
        for (Mask left = rows[row] & ~used; left; left &= left - 1)
            total += count(row + 1, used | (left & -left));
        stamps[used] = epoch;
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
    std::vector<Mask> rows{4616, 515, 3073, 2432, 1064, 4354, 9220,
                           22, 176, 12320, 644, 328, 10304, 81};
    for (int order = 15; order <= 22; ++order) {
        rows = extend(rows);
        circulant_minimum(order);
    }
}
