#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;

struct State {
    Mask left;
    Mask right;
    bool operator==(const State&) const = default;
};

struct StateHash {
    std::size_t operator()(const State& state) const {
        return state.left ^ std::rotl(state.right, 29);
    }
};

struct Board {
    std::vector<Mask> rows;
    std::vector<Mask> columns;

    std::unordered_map<State, std::uint64_t, StateHash> memo;

    std::uint64_t count(Mask left, Mask right) {
        if (left == 0) return 1;
        Mask selected = 0;
        Mask neighbors = 0;
        bool selected_row = true;
        int degree = 4;

        for (Mask pending = left; pending && degree > 1; pending &= pending - 1) {
            const Mask options = rows[std::countr_zero(pending)] & right;
            if (const int size = std::popcount(options); size < degree) {
                selected = pending & -pending;
                neighbors = options;
                degree = size;
            }
        }
        for (Mask pending = right; pending && degree > 1; pending &= pending - 1) {
            const Mask options = columns[std::countr_zero(pending)] & left;
            if (const int size = std::popcount(options); size < degree) {
                selected = pending & -pending;
                neighbors = options;
                selected_row = false;
                degree = size;
            }
        }

        const State state{left, right};
        if (degree > 1) {
            if (auto known = memo.find(state); known != memo.end()) return known->second;
        }
        std::uint64_t result = 0;
        for (; neighbors; neighbors &= neighbors - 1) {
            const Mask option = neighbors & -neighbors;
            result += selected_row ? count(left ^ selected, right ^ option)
                                   : count(left ^ option, right ^ selected);
        }
        if (degree > 1 && memo.size() < 4'000'000) memo.emplace(state, result);
        return result;
    }
};

int main(int argc, char** argv) {
    for (int arg = 1; arg < argc; ++arg) {
        std::ifstream input(argv[arg]);
        int order;
        std::uint64_t claim;
        if (!(input >> order >> claim) || order < 3 || order > 64) return 1;
        Board board{std::vector<Mask>(order), std::vector<Mask>(order)};
        const Mask full = ~Mask{0} >> (64 - order);
        for (int row = 0; row < order; ++row) {
            Mask support;
            if (!(input >> support) || std::popcount(support) != 3 || (support & ~full)) return 2;
            board.rows[row] = support;
            for (; support; support &= support - 1)
                board.columns[std::countr_zero(support)] |= Mask{1} << row;
        }
        for (Mask column : board.columns)
            if (std::popcount(column) != 3) return 3;
        const auto exact = board.count(full, full);
        std::cout << order << ' ' << exact << std::endl;
        if (exact != claim) return 4;
    }
}
