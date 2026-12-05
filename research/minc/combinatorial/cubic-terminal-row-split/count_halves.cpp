// Count matchings by joining exact column-subset counts of two sets of rows.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = unsigned __int128;
using Count = std::uint64_t;

struct MaskHash {
    std::size_t operator()(Mask mask) const {
        const auto low = static_cast<std::uint64_t>(mask);
        const auto high = static_cast<std::uint64_t>(mask >> 64);
        return low ^ (high * 0x9e3779b97f4a7c15ULL);
    }
};

using Profile = std::unordered_map<Mask, Count, MaskHash>;

int size(Mask bits) {
    return std::popcount(static_cast<std::uint64_t>(bits))
         + std::popcount(static_cast<std::uint64_t>(bits >> 64));
}

bool read_mask(std::istream& input, Mask& mask) {
    std::string digits;
    if (!(input >> digits) || digits.size() > 29) return false;
    mask = 0;
    for (char digit : digits) {
        if (digit < '0' || digit > '9') return false;
        mask = 10 * mask + (digit - '0');
    }
    return true;
}

std::vector<Mask> order_rows(std::vector<Mask> remaining) {
    std::vector<Mask> ordered;
    Mask seen = 0;
    while (!remaining.empty()) {
        Mask available = 0, repeated = 0;
        for (Mask row : remaining) {
            repeated |= available & row;
            available |= row;
        }
        const auto width = [&](Mask row) {
            const Mask expires = row & ~repeated;
            return size((seen | row) & available & ~expires);
        };
        const auto next = std::min_element(remaining.begin(), remaining.end(),
            [&](Mask first, Mask second) { return width(first) < width(second); });
        seen |= *next;
        ordered.push_back(*next);
        remaining.erase(next);
    }
    return ordered;
}

Profile matching_profile(const std::vector<Mask>& rows, Mask boundary) {
    std::vector<Mask> active(rows.size() + 1, boundary);
    for (std::size_t index = rows.size(); index > 0; --index)
        active[index - 1] = active[index] | rows[index - 1];

    Profile current{{0, 1}}, next;
    for (std::size_t index = 0; index < rows.size(); ++index) {
        const Mask expires = rows[index] & ~active[index + 1];
        next.clear();
        for (const auto& [used, count] : current)
            for (Mask choices = rows[index] & ~used; choices; choices &= choices - 1) {
                const Mask chosen = used | (choices & -choices);
                if ((chosen & expires) == expires) next[chosen & active[index + 1]] += count;
            }
        current.swap(next);
    }
    return current;
}

Count permanent(std::vector<Mask> rows) {
    rows = order_rows(std::move(rows));
    const auto middle = rows.begin() + rows.size() / 2;
    std::vector<Mask> first(rows.begin(), middle);
    std::vector<Mask> second(middle, rows.end());
    Mask first_support = 0, second_support = 0;
    for (Mask row : first) first_support |= row;
    for (Mask row : second) second_support |= row;
    const Mask boundary = first_support & second_support;
    std::reverse(second.begin(), second.end());
    const auto a = matching_profile(first, boundary);
    const auto b = matching_profile(second, boundary);
    Count total = 0;
    for (const auto& [used, count] : a)
        if (const auto complement = b.find(boundary ^ used); complement != b.end())
            total += count * complement->second;
    return total;
}

int main(int argc, char** argv) {
    for (int arg = 1; arg < argc; ++arg) {
        std::ifstream file(argv[arg]);
        int order;
        Count expected;
        if (!(file >> order >> expected) || order < 3 || order > 65) return 1;
        const Mask full = (Mask{1} << order) - 1;
        std::vector<int> col_sums(order);
        std::vector<Mask> rows(order);
        for (Mask& row : rows) {
            if (!read_mask(file, row) || size(row) != 3 || (row & ~full)) return 2;
            for (int col = 0; col < order; ++col)
                if (row & (Mask{1} << col)) ++col_sums[col];
        }
        if (!std::all_of(col_sums.begin(), col_sums.end(), [](int sum) { return sum == 3; })) return 3;
        const Count actual = permanent(rows);
        std::cout << order << ' ' << actual << std::endl;
        if (actual != expected) return 4;
    }
}
