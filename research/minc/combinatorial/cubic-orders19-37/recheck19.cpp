// Independently count terminal boards by joining matchings from two row sets.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int order = 19;
using Mask = std::uint32_t;
using Count = std::uint64_t;
constexpr Mask full = (Mask{1} << order) - 1;
using Rows = std::array<std::vector<Mask>, order>;

void enumerate(const Rows& rows, int row, int end, Mask used,
               std::vector<Count>& counts, std::vector<Mask>& touched) {
    if (row == end) {
        if (counts[used]++ == 0) touched.push_back(used);
        return;
    }
    for (Mask bit : rows[row])
        if (!(used & bit)) enumerate(rows, row + 1, end, used | bit, counts, touched);
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream input(argv[1]);
    if (!input) return 2;
    std::vector<Count> left(full + 1), right(full + 1);
    std::vector<Mask> left_masks, right_masks;
    Count min_cubic = std::numeric_limits<Count>::max();
    Count min_deficient = min_cubic;
    std::string label, board;
    Count listed;
    std::size_t records = 0;
    while (input >> label) {
        if (!(input >> listed >> board) || label != "candidate-19" || board.size() != order * order)
            throw std::runtime_error("Invalid candidate record");
        Rows rows;
        std::array<int, order> columns{};
        for (int row = 0; row < order; ++row) {
            for (int col = 0; col < order; ++col) {
                int copies = board[row * order + col] - '0';
                if (copies < 0 || copies > 3) throw std::runtime_error("Invalid entry");
                columns[col] += copies;
                rows[row].insert(rows[row].end(), copies, Mask{1} << col);
            }
            if (rows[row].size() != (row ? 3 : 2))
                throw std::runtime_error("Wrong row margin");
        }
        for (int col = 0; col < order; ++col)
            if (columns[col] != (col ? 3 : 2)) throw std::runtime_error("Wrong column margin");
        enumerate(rows, 1, 10, 0, left, left_masks);
        enumerate(rows, 10, order, 0, right, right_masks);
        std::array<Count, order> cofactors{};
        for (Mask used : left_masks) {
            Mask available = full ^ used;
            for (Mask remaining = available; remaining; remaining &= remaining - 1) {
                int col = std::countr_zero(remaining);
                cofactors[col] += left[used] * right[available ^ (Mask{1} << col)];
            }
        }
        Count permanent = 0;
        for (Mask bit : rows[0]) permanent += cofactors[std::countr_zero(bit)];
        if (permanent != listed || permanent > 639)
            throw std::runtime_error("Incorrect candidate permanent");
        min_cubic = std::min(min_cubic, permanent + cofactors[0]);
        for (int col = 1; col < order; ++col)
            min_deficient = std::min(min_deficient, permanent + cofactors[col]);
        ++records;
        for (Mask used : left_masks) left[used] = 0;
        for (Mask used : right_masks) right[used] = 0;
        left_masks.clear();
        right_masks.clear();
    }
    if (!input.eof() || records == 0) throw std::runtime_error("Incomplete terminal data");
    std::cout << records << " order-19 parents verified\n"
              << "least cubic order-19 completion " << min_cubic << "\n"
              << "least order-20 augmentation " << min_deficient << "\n";
}
