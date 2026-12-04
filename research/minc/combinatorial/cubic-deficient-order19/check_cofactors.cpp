// Recount the final order-18 census by propagating partial matchings forward.
#include <array>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int order = 18;
constexpr unsigned subsets = 1u << order;
using Count = std::uint64_t;

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    const Count cutoff = std::stoull(argv[2]);
    const auto expected_records = std::stoull(argv[3]);
    std::ifstream input(argv[1]);
    if (!input) return 2;

    std::vector<Count> counts(subsets);
    std::vector<unsigned> used, next;
    std::set<std::string> records;
    std::map<Count, std::size_t> permanent_histogram;
    std::map<Count, std::size_t> augmentation_histogram;
    Count deficient = std::numeric_limits<Count>::max();
    Count cubic = deficient;
    Count augmented = deficient;
    std::string augmentation_seed;
    int augmentation_col = 0;
    for (std::string line; std::getline(input, line);) {
        if (!line.starts_with("board ")) continue;
        const std::size_t space = line.find(' ', 6);
        const Count expected = std::stoull(line.substr(6, space - 6));
        const std::string board = line.substr(space + 1);
        if (board.size() != order * order || !records.insert(board).second)
            throw std::runtime_error("Invalid or duplicate record");

        std::array<std::vector<unsigned>, order> rows;
        std::array<int, order> margins{};
        for (int row = 0; row < order; ++row) {
            for (int col = 0; col < order; ++col) {
                const int copies = board[row * order + col] - '0';
                if (copies < 0 || copies > 3) throw std::runtime_error("Invalid entry");
                margins[col] += copies;
                for (int copy = 0; copy < copies; ++copy)
                    rows[row].push_back(1u << col);
            }
            if (rows[row].size() != (row == 0 ? 2u : 3u))
                throw std::runtime_error("Wrong row sum");
        }
        for (int col = 0; col < order; ++col)
            if (margins[col] != (col == 0 ? 2 : 3))
                throw std::runtime_error("Wrong column sum");

        used.assign(1, 0);
        counts[0] = 1;
        for (int row = 1; row < order; ++row) {
            next.clear();
            for (unsigned mask : used) {
                for (unsigned bit : rows[row]) {
                    if (mask & bit) continue;
                    const unsigned extended = mask | bit;
                    if (counts[extended] == 0) next.push_back(extended);
                    counts[extended] += counts[mask];
                }
                counts[mask] = 0;
            }
            used.swap(next);
        }
        auto cofactor = [&](unsigned bit) { return counts[(subsets - 1) ^ bit]; };
        const Count value = cofactor(rows[0][0]) + cofactor(rows[0][1]);
        if (value != expected || value > cutoff) throw std::runtime_error("Wrong permanent");
        deficient = std::min(deficient, value);
        ++permanent_histogram[value];
        cubic = std::min(cubic, value + cofactor(1));
        for (int col = 1; col < order; ++col) {
            const Count candidate = value + cofactor(1u << col);
            ++augmentation_histogram[candidate];
            if (candidate < augmented) {
                augmented = candidate;
                augmentation_seed = board;
                augmentation_col = col;
            }
        }
        for (unsigned mask : used) counts[mask] = 0;
    }
    if (records.size() != expected_records || records.empty()) throw std::runtime_error("Incomplete final list");
    for (const auto& [value, count] : permanent_histogram)
        std::cout << "deficient frequency " << value << ' ' << count << '\n';
    std::size_t augmentations = 0;
    for (const auto& [value, count] : augmentation_histogram) {
        if (value <= augmented + 2)
            std::cout << "augmentation frequency " << value << ' ' << count << '\n';
        augmentations += count;
    }
    std::cout << "augmentations " << augmentations << '\n';
    std::cout << "final records " << records.size() << '\n'
              << "deficient minimum " << deficient << '\n'
              << "cubic completion minimum " << cubic << '\n'
              << "regular-column augmentation minimum " << augmented << '\n'
              << "augmentation column " << augmentation_col << '\n'
              << "augmentation seed " << augmentation_seed << '\n';
}
