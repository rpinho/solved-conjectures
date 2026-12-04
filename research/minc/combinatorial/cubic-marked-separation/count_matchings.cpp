#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using Mask = unsigned __int128;

int popcount(Mask value) {
    return std::popcount(static_cast<std::uint64_t>(value))
         + std::popcount(static_cast<std::uint64_t>(value >> 64));
}

int first_bit(Mask value) {
    const auto low = static_cast<std::uint64_t>(value);
    return low ? std::countr_zero(low)
               : 64 + std::countr_zero(static_cast<std::uint64_t>(value >> 64));
}

bool read_mask(std::istream& input, Mask& mask) {
    std::string digits;
    if (!(input >> digits) || digits.empty() || digits.size() > 29) return false;
    mask = 0;
    for (char digit : digits) {
        if (digit < '0' || digit > '9') return false;
        mask = 10 * mask + (digit - '0');
    }
    return true;
}

struct State {
    Mask left;
    Mask right;
    bool operator==(const State&) const = default;
};

struct StateHash {
    std::size_t operator()(const State& state) const {
        const auto low_left = static_cast<std::uint64_t>(state.left);
        const auto high_left = static_cast<std::uint64_t>(state.left >> 64);
        const auto low_right = static_cast<std::uint64_t>(state.right);
        const auto high_right = static_cast<std::uint64_t>(state.right >> 64);
        auto hash = low_left ^ std::rotl(low_right, 29)
                             ^ std::rotl(high_left, 17) ^ std::rotl(high_right, 43);
        hash = (hash ^ (hash >> 30)) * 0xbf58476d1ce4e5b9ULL;
        hash = (hash ^ (hash >> 27)) * 0x94d049bb133111ebULL;
        return hash ^ (hash >> 31);
    }
};

struct Board {
    std::vector<Mask> rows;
    std::vector<Mask> columns;

    struct Entry {
        State state{};
        std::uint64_t count = 0;
    };

    static constexpr std::size_t cache_size = 1 << 22;
    std::vector<Entry> memo = std::vector<Entry>(cache_size);

    std::uint64_t count(Mask left, Mask right) {
        if (left == 0) return 1;
        Mask selected = 0;
        Mask neighbors = 0;
        bool selected_row = true;
        int degree = 4;

        for (Mask pending = left; pending && degree > 1; pending &= pending - 1) {
            const Mask options = rows[first_bit(pending)] & right;
            if (const int size = popcount(options); size < degree) {
                selected = pending & -pending;
                neighbors = options;
                degree = size;
            }
        }
        for (Mask pending = right; pending && degree > 1; pending &= pending - 1) {
            const Mask options = columns[first_bit(pending)] & left;
            if (const int size = popcount(options); size < degree) {
                selected = pending & -pending;
                neighbors = options;
                selected_row = false;
                degree = size;
            }
        }

        const State state{left, right};
        const std::size_t slot = StateHash{}(state) & (cache_size - 1);
        if (degree > 1 && memo[slot].state == state) return memo[slot].count;
        std::uint64_t result = 0;
        for (; neighbors; neighbors &= neighbors - 1) {
            const Mask option = neighbors & -neighbors;
            result += selected_row ? count(left ^ selected, right ^ option)
                                   : count(left ^ option, right ^ selected);
        }
        if (degree > 1) memo[slot] = {state, result};
        return result;
    }
};

int main(int argc, char** argv) {
    for (int arg = 1; arg < argc; ++arg) {
        std::ifstream input(argv[arg]);
        int order;
        std::uint64_t claim;
        if (!(input >> order >> claim) || order < 3 || order > 65) return 1;
        Board board{std::vector<Mask>(order), std::vector<Mask>(order)};
        const Mask full = (Mask{1} << order) - 1;
        for (int row = 0; row < order; ++row) {
            Mask support;
            if (!read_mask(input, support) || popcount(support) != 3 || (support & ~full)) return 2;
            board.rows[row] = support;
            for (; support; support &= support - 1)
                board.columns[first_bit(support)] |= Mask{1} << row;
        }
        for (Mask column : board.columns)
            if (popcount(column) != 3) return 3;
        const auto exact = board.count(full, full);
        std::cout << order << ' ' << exact << std::endl;
        if (exact != claim) return 4;
    }
}
