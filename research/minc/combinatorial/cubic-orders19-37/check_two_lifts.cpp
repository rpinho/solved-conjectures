// Recount V(18), reconstruct all low V(19) boards up to relabeling, and bound V(20).
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Count = std::uint64_t;
using Mask = std::uint32_t;

class Cofactors {
public:
    explicit Cofactors(int order) : counts(Mask{1} << order), n(order) {}

    std::vector<Count> operator()(const std::string& board) {
        std::vector<Mask> states{0}, next;
        counts[0] = 1;
        for (int row = 1; row < n; ++row) {
            next.clear();
            std::array<Mask, 3> edges{};
            unsigned length = 0;
            for (int col = 0; col < n; ++col)
                for (int copy = 0; copy < board[row*n + col] - '0'; ++copy)
                    edges.at(length++) = Mask{1} << col;
            for (const Mask mask : states) {
                for (const Mask bit : edges) {
                    if (bit & mask) continue;
                    const Mask used = mask | bit;
                    if (!counts[used]) next.push_back(used);
                    counts[used] += counts[mask];
                }
                counts[mask] = 0;
            }
            states.swap(next);
        }
        std::vector<Count> result(n);
        const Mask full = (Mask{1} << n) - 1;
        for (int col = 0; col < n; ++col)
            result[col] = counts[full ^ (Mask{1} << col)];
        for (const Mask mask : states) counts[mask] = 0;
        return result;
    }

private:
    std::vector<Count> counts;
    int n;
};

void check_margins(const std::string& board, int n) {
    if (board.size() != static_cast<std::size_t>(n*n))
        throw std::runtime_error("Wrong size");
    std::vector<int> cols(n);
    for (int row = 0; row < n; ++row) {
        int total = 0;
        for (int col = 0; col < n; ++col) {
            const int copies = board[row*n + col] - '0';
            if (copies < 0 || copies > 3)
                throw std::runtime_error("Invalid entry");
            total += copies;
            cols[col] += copies;
        }
        if (total != (row ? 3 : 2)) throw std::runtime_error("Wrong row margin");
    }
    for (int col = 0; col < n; ++col)
        if (cols[col] != (col ? 3 : 2)) throw std::runtime_error("Wrong column margin");
}

Count permanent(const std::string& board, const std::vector<Count>& cofactors) {
    Count result = 0;
    for (std::size_t col = 0; col < cofactors.size(); ++col)
        result += (board[col] - '0') * cofactors[col];
    return result;
}

std::string split(const std::string& seed, int n, int col,
                  const std::array<int, 4>& rows, int partner) {
    std::string child((n+1)*(n+1), '0');
    child[col] = child[n] = '1';
    for (int row = 0; row < n; ++row)
        child.replace((row+1)*(n+1), n, seed, row*n, n);
    for (int copy = 0; copy < 4; ++copy) {
        const int start = (rows[copy]+1)*(n+1);
        child[start+col] = child[start+n] = '0';
    }
    for (int copy = 0; copy < 4; ++copy) {
        const int target = copy == 0 || copy == partner ? col : n;
        ++child[(rows[copy]+1)*(n+1) + target];
    }
    return child;
}

std::array<int, 4> augmented_rows(const std::string& board, int n, int col) {
    std::array<int, 4> rows{};
    int next = 1;  // The added copy uses old row zero.
    for (int row = 0; row < n; ++row)
        for (int copy = 0; copy < board[row*n + col] - '0'; ++copy)
            rows.at(next++) = row;
    if (next != 4) throw std::runtime_error("Wrong split column");
    return rows;
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    const Count seed_cutoff = std::stoull(argv[2]);
    const std::size_t expected_records = std::stoull(argv[3]);
    constexpr int n = 18;
    const Count cutoff19 = (4 * seed_cutoff + 3) / 3;
    std::ifstream input(argv[1]);
    if (!input || seed_cutoff < 470 || seed_cutoff > 486) return 2;

    Cofactors count18(n), count19(n+1);
    std::set<std::string> seeds;
    std::map<std::string, Count> children;
    std::map<Count, std::size_t> seed_histogram, augmentation_histogram, child_histogram;
    for (std::string line; std::getline(input, line);) {
        if (!line.starts_with("board ")) continue;
        const auto separator = line.find(' ', 6);
        const Count listed = std::stoull(line.substr(6, separator-6));
        const std::string board = line.substr(separator+1);
        check_margins(board, n);
        const auto cofactors = count18(board);
        const Count value = permanent(board, cofactors);
        if (value != listed || value > seed_cutoff || !seeds.insert(board).second)
            throw std::runtime_error("Wrong or duplicate seed");
        ++seed_histogram[value];
        for (int col = 1; col < n; ++col) {
            const Count augmented = value + cofactors[col];
            if (augmented > cutoff19) continue;
            ++augmentation_histogram[augmented];
            const auto rows = augmented_rows(board, n, col);
            for (int partner = 1; partner < 4; ++partner) {
                const auto child = split(board, n, col, rows, partner);
                const auto [entry, added] = children.try_emplace(child, augmented);
                if (!added && entry->second != augmented)
                    throw std::runtime_error("Inconsistent reconstruction");
            }
        }
    }
    if (seeds.size() != expected_records || seeds.empty())
        throw std::runtime_error("Incomplete or empty replay");
    Count least19 = std::numeric_limits<Count>::max();
    Count least20 = std::numeric_limits<Count>::max();
    std::string witness19, witness20;
    for (const auto& [board, value] : children) {
        check_margins(board, n+1);
        const auto cofactors = count19(board);
        if (permanent(board, cofactors) != value)
            throw std::runtime_error("Wrong order-19 permanent");
        ++child_histogram[value];
        if (value + cofactors[0] < least19) {
            least19 = value + cofactors[0];
            witness19 = board;
            ++witness19[0];
        }
        std::cout << "candidate-19 " << value << ' ' << board << '\n';
        for (int col = 1; col <= n; ++col) {
            if (value + cofactors[col] >= least20) continue;
            least20 = value + cofactors[col];
            witness20 = split(board, n+1, col, augmented_rows(board, n+1, col), 1);
        }
    }

    for (const auto& [value, count] : seed_histogram)
        std::cout << "order-18 " << value << ' ' << count << '\n';
    for (const auto& [value, count] : augmentation_histogram)
        std::cout << "augmentation-18 " << value << ' ' << count << '\n';
    for (const auto& [value, count] : child_histogram)
        std::cout << "order-19 " << value << ' ' << count << '\n';
    std::cout << "order-19 coverage cutoff " << cutoff19 << '\n';
    std::cout << "cubic order-19 coverage cutoff " << (3 * cutoff19 + 2)/2 << '\n';
    std::cout << "order-20 coverage cutoff " << (4 * cutoff19 + 3)/3 << '\n';
    if (!children.empty()) {
        std::cout << "cubic order-19 least completion " << least19 << '\n';
        std::cout << "order-20 least augmentation " << least20 << '\n';
        std::cout << "order-19 witness " << witness19 << '\n';
        std::cout << "order-20 witness " << witness20 << '\n';
    }
}
