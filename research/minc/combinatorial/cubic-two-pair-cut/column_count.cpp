#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>

using Bits = std::uint64_t;
using Counts = std::unordered_map<Bits, std::uint64_t>;

std::uint64_t count(std::vector<Bits> columns) {
    Bits seen = 0;
    Counts current{{0, 1}}, next;
    while (!columns.empty()) {
        Bits once = 0, twice = 0;
        for (Bits support : columns) {
            twice |= once & support;
            once |= support;
        }
        auto selected = columns.begin();
        int best = 65;
        for (auto candidate = columns.begin(); candidate != columns.end(); ++candidate) {
            const Bits expires = *candidate & ~twice;
            const int width = std::popcount((seen | *candidate) & (once & ~expires));
            if (width < best) {
                selected = candidate;
                best = width;
            }
        }
        const Bits support = *selected;
        const Bits expires = support & ~twice;
        columns.erase(selected);
        seen |= support;
        next.clear();
        for (const auto& [used, count] : current) {
            for (Bits options = support & ~used; options; options &= options - 1) {
                const Bits child = used | (options & -options);
                if ((child & expires) == expires) next[child & ~expires] += count;
            }
        }
        next.swap(current);
    }
    if (auto found = current.find(0); found != current.end()) return found->second;
    return 0;
}

int main(int argc, char** argv) {
    for (int i = 1; i < argc; ++i) {
        std::ifstream file(argv[i]);
        int order;
        std::uint64_t expected;
        if (!(file >> order >> expected) || order < 3 || order > 64) return 1;
        const Bits full = ~Bits{0} >> (64 - order);
        std::vector<Bits> columns(order);
        for (int row = 0; row < order; ++row) {
            Bits support;
            if (!(file >> support) || std::popcount(support) != 3 || (support & ~full)) return 2;
            for (; support; support &= support - 1)
                columns[std::countr_zero(support)] |= Bits{1} << row;
        }
        for (Bits col : columns)
            if (std::popcount(col) != 3) return 3;
        const auto actual = count(columns);
        std::cout << order << ' ' << actual << std::endl;
        if (actual != expected) return 4;
    }
}
