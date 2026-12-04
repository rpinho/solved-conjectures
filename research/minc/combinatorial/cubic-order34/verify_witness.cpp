#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;
using Count = std::uint64_t;

template <typename Visit>
void match_half(const std::vector<Mask>& rows, std::size_t row, std::size_t end,
                Mask used, const Visit& visit) {
    if (row == end) {
        visit(used);
        return;
    }
    for (Mask choices = rows[row] & ~used; choices; choices &= choices - 1) {
        const Mask selected = choices & -choices;
        match_half(rows, row + 1, end, used | selected, visit);
    }
}

int main() {
    unsigned order;
    Count expected;
    while (std::cin >> order) {
        if (!(std::cin >> expected) || order < 3 || order > 38) return 2;
        // The count is at most 3^38, which fits in Count.
        const Mask full = (Mask{1} << order) - 1;
        std::vector<Mask> rows(order);
        std::vector<int> degrees(order, 0);
        for (Mask& row : rows) {
            if (!(std::cin >> row) || (row & ~full) || __builtin_popcountll(row) != 3)
                return 2;
            for (Mask remaining = row; remaining; remaining &= remaining - 1)
                ++degrees[__builtin_ctzll(remaining)];
        }
        if (!std::all_of(degrees.begin(), degrees.end(), [](int degree) { return degree == 3; }))
            return 2;

        const std::size_t split = order / 2;
        std::unordered_map<Mask, Count> first_half;
        match_half(rows, 0, split, 0, [&](Mask used) { ++first_half[used]; });
        Count total = 0;
        match_half(rows, split, order, 0, [&](Mask used) {
            const auto compatible = first_half.find(full ^ used);
            if (compatible != first_half.end()) total += compatible->second;
        });
        if (total != expected) return 1;
        std::cout << order << ' ' << total << '\n';
    }
    return std::cin.eof() ? 0 : 2;
}
