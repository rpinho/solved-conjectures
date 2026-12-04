#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <future>
#include <iterator>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Board = std::string;
using Count = std::uint64_t;
using Mask = std::uint32_t;
using PackedBoard = std::array<std::uint16_t, 18>;

struct PackedHash {
    std::size_t operator()(const PackedBoard& packed) const {
        std::uint64_t value = 14695981039346656037ULL;
        for (const std::uint16_t row : packed) {
            value ^= row;
            value *= 1099511628211ULL;
        }
        return static_cast<std::size_t>(value);
    }
};

using Boards = std::unordered_map<PackedBoard, Count, PackedHash>;

// Each row lists its occupied columns once per edge copy. The deficient
// row is first, so it has two 5-bit fields and every other row has three.
PackedBoard pack(const Board& board, int n) {
    PackedBoard packed{};
    for (int row = 0; row < n; ++row) {
        unsigned shift = 0;
        for (int col = 0; col < n; ++col) {
            for (int copies = board[row * n + col] - '0'; copies > 0; --copies) {
                packed[row] |= static_cast<unsigned>(col) << shift;
                shift += 5;
            }
        }
    }
    return packed;
}

Board unpack(const PackedBoard& packed, int n) {
    Board board(n * n, '0');
    for (int row = 0; row < n; ++row) {
        unsigned columns = packed[row];
        for (int copies = 0; copies < (row == 0 ? 2 : 3); ++copies) {
            ++board[row * n + (columns & 31)];
            columns >>= 5;
        }
    }
    return board;
}

class Permanent {
public:
    Count operator()(const Board& board, int order) {
        n = order;
        ++stamp;
        for (int i = 0; i < n; ++i) {
            supports[i] = 0;
            for (int j = 0; j < n; ++j) {
                if (board[i * n + j] != '0') supports[i] |= Mask{1} << j;
            }
            rows[i] = i;
        }
        std::sort(rows.begin(), rows.begin() + n, [&](int lhs, int rhs) {
            return __builtin_popcount(supports[lhs]) < __builtin_popcount(supports[rhs]);
        });
        return count(board, 0, 0);
    }

    std::vector<Count> first_row_cofactors(const Board& board, int order) {
        n = order;
        ++stamp;
        Mask unplaced = (Mask{1} << n) - 2;
        for (int i = 1; i < n; ++i) {
            supports[i] = 0;
            for (int j = 0; j < n; ++j) {
                if (board[i * n + j] != '0') supports[i] |= Mask{1} << j;
            }
        }

        // Place rows from the outermost recursive call inward. Prefer rows
        // leaving the smallest boundary between processed and unprocessed columns.
        Mask seen_columns = 0;
        for (int position = n - 1; position >= 1; --position) {
            Mask union_columns = 0, repeated = 0;
            for (Mask left = unplaced; left; left &= left - 1) {
                const Mask support = supports[__builtin_ctz(left)];
                repeated |= union_columns & support;
                union_columns |= support;
            }
            int best = n + 1, chosen = 0;
            for (Mask left = unplaced; left; left &= left - 1) {
                const int row = __builtin_ctz(left);
                const Mask support = supports[row];
                const Mask remaining = union_columns & ~(support & ~repeated);
                const int score = __builtin_popcount((seen_columns | support) & remaining);
                if (score < best) {
                    best = score;
                    chosen = row;
                }
            }
            prefix_rows[position] = chosen;
            prefix_union[position] = union_columns;
            seen_columns |= supports[chosen];
            unplaced ^= Mask{1} << chosen;
        }
        std::vector<Count> result(n);
        const Mask full = (Mask{1} << n) - 1;
        for (int col = 0; col < n; ++col)
            result[col] = prefix(board, n - 1, full ^ (Mask{1} << col));
        return result;
    }

private:
    static constexpr int MAX_ORDER = 18;
    int n = 0;
    std::uint64_t stamp = 0;
    std::array<int, MAX_ORDER> rows{};
    std::array<Mask, MAX_ORDER> supports{}, prefix_union{};
    std::array<int, MAX_ORDER> prefix_rows{};
    std::vector<std::uint64_t> seen = std::vector<std::uint64_t>(1u << MAX_ORDER);
    std::vector<Count> cached = std::vector<Count>(1u << MAX_ORDER);

    Count prefix(const Board& board, int row, Mask columns) {
        if (row == 0) return 1;
        if (columns & ~prefix_union[row]) return 0;
        if (seen[columns] == stamp) return cached[columns];
        Count total = 0;
        for (Mask open = supports[prefix_rows[row]] & columns; open; open &= open - 1) {
            const Mask bit = open & -open;
            const int col = __builtin_ctz(bit);
            total += (board[prefix_rows[row] * n + col] - '0') * prefix(board, row - 1, columns ^ bit);
        }
        seen[columns] = stamp;
        return cached[columns] = total;
    }

    Count count(const Board& board, int depth, Mask used) {
        if (depth == n) return 1;
        if (seen[used] == stamp) return cached[used];
        const int row = rows[depth];
        Count total = 0;
        for (Mask open = supports[row] & ~used; open; open &= open - 1) {
            const Mask bit = open & -open;
            const int col = __builtin_ctz(bit);
            total += (board[row * n + col] - '0') * count(board, depth + 1, used | bit);
        }
        seen[used] = stamp;
        return cached[used] = total;
    }
};

bool deficient_margins(const Board& board, int n) {
    if (board.size() != static_cast<std::size_t>(n * n)) return false;
    for (int i = 0; i < n; ++i) {
        int row = 0, col = 0;
        for (int j = 0; j < n; ++j) {
            const char cell = board[i * n + j];
            if (cell < '0' || cell > '3') return false;
            row += cell - '0';
            col += board[j * n + i] - '0';
        }
        if (row != (i == 0 ? 2 : 3) || col != row) return false;
    }
    return true;
}

void sort_tied_labels(Board& board, int n) {
    Board next(board.size(), '0');
    std::vector<int> indices(n);
    do {
        next = board;
        std::iota(indices.begin(), indices.end(), 0);
        std::sort(indices.begin() + 1, indices.end(), [&](int lhs, int rhs) {
            return next.compare(lhs * n, n, next, rhs * n, n) > 0;
        });
        Board rows(board.size(), '0');
        for (int i = 0; i < n; ++i)
            rows.replace(i * n, n, next, indices[i] * n, n);
        std::iota(indices.begin(), indices.end(), 0);
        std::sort(indices.begin() + 1, indices.end(), [&](int lhs, int rhs) {
            for (int i = 0; i < n; ++i) {
                if (rows[i * n + lhs] != rows[i * n + rhs])
                    return rows[i * n + lhs] > rows[i * n + rhs];
            }
            return false;
        });
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                board[i * n + j] = rows[i * n + indices[j]];
    } while (board != next);
}

// Refine a side- and defect-preserving vertex coloring. A repeated
// entry contributes once per copy. The final serialization is always a
// row/column permutation of the input, including when colors still tie.
void sort_labels(Board& board, int n) {
    constexpr int max_vertices = 36;
    std::array<std::array<int, 3>, max_vertices> neighbors{};
    std::array<int, max_vertices> degrees{};
    std::array<unsigned, max_vertices> colors{}, next_colors{}, keys{};
    std::array<int, max_vertices> indices{};
    for (int row = 0; row < n; ++row) {
        for (int col = 0; col < n; ++col) {
            for (int copies = board[row * n + col] - '0'; copies > 0; --copies) {
                neighbors[row][degrees[row]++] = n + col;
                neighbors[n + col][degrees[n + col]++] = row;
            }
        }
    }
    for (int vertex = 0; vertex < 2 * n; ++vertex)
        colors[vertex] = vertex == 0 ? 0 : vertex < n ? 1 : vertex == n ? 2 : 3;
    std::iota(indices.begin(), indices.begin() + 2 * n, 0);

    unsigned classes = n == 1 ? 2 : 4;
    while (classes < static_cast<unsigned>(2 * n)) {
        unsigned count = 0;
        for (int begin = 0; begin < 2 * n;) {
            int end = begin + 1;
            while (end < 2 * n && colors[indices[begin]] == colors[indices[end]]) ++end;
            if (end - begin > 1) {
                for (int index = begin; index < end; ++index) {
                    const int vertex = indices[index];
                    std::array<unsigned, 3> adjacent{};
                    for (int port = 0; port < degrees[vertex]; ++port)
                        adjacent[port] = 1 + colors[neighbors[vertex][port]];
                    if (adjacent[0] > adjacent[1]) std::swap(adjacent[0], adjacent[1]);
                    if (adjacent[1] > adjacent[2]) std::swap(adjacent[1], adjacent[2]);
                    if (adjacent[0] > adjacent[1]) std::swap(adjacent[0], adjacent[1]);
                    keys[vertex] = (adjacent[0] << 12) | (adjacent[1] << 6) | adjacent[2];
                }
                std::sort(indices.begin() + begin, indices.begin() + end,
                          [&](int a, int b) { return keys[a] < keys[b]; });
            }
            next_colors[indices[begin]] = count++;
            for (int index = begin + 1; index < end; ++index) {
                count += keys[indices[index - 1]] != keys[indices[index]];
                next_colors[indices[index]] = count - 1;
            }
            begin = end;
        }
        colors = next_colors;
        if (count == classes) {
            sort_tied_labels(board, n);
            return;
        }
        classes = count;
    }
    Board ordered(board.size(), '0');
    for (int row = 0; row < n; ++row)
        for (int col = 0; col < n; ++col)
            ordered[row * n + col] = board[indices[row] * n + indices[n + col] - n];
    board = std::move(ordered);
}

Board split(const Board& augmented, int n, int col, int first, int second) {
    Board result((n + 1) * (n + 1), '0');
    result[col] = result[n] = '1';
    for (int row = 0; row < n; ++row) {
        const int index = (row + 1) * (n + 1);
        result.replace(index, n, augmented, row * n, n);
        const int chosen = (row == first) + (row == second);
        result[index + col] = '0' + chosen;
        result[index + n] = augmented[row * n + col] - chosen;
    }
    return result;
}

// If the cutoff reaches the smaller cubic minimum, the
// deficient row touches the deficient column, and merging leaves a cubic seed.
void lift_cubic_boundary(Boards& result, const Boards& input, int n, Count cutoff,
                         Permanent& permanent) {
    for (const auto& [seed, value] : input) {
        if (value > 2 * cutoff / 3) continue;
        Board cubic = unpack(seed, n);
        ++cubic[0];
        const Count cubic_value = permanent(cubic, n);
        if (cubic_value > cutoff) continue;
        for (int col = 0; col < n; ++col) {
            for (int row = 0; row < n; ++row) {
                if (cubic[row * n + col] == '0') continue;
                Board child = split(cubic, n, col, row, -1);
                for (int index = 0; index < n + 1; ++index) {
                    const int start = index * (n + 1);
                    std::swap(child[start], child[start + col]);
                }
                if (!deficient_margins(child, n + 1) || permanent(child, n + 1) != cubic_value)
                    throw std::runtime_error("Invalid cubic-boundary reconstruction.");
                sort_labels(child, n + 1);
                result.emplace(pack(child, n + 1), cubic_value);
            }
        }
    }
}

Boards lift_range(Boards::const_iterator begin, Boards::const_iterator end, int n, Count cutoff) {
    Permanent permanent;
    Boards result;
    for (auto it = begin; it != end; ++it) {
        const auto& entry = *it;
        if (entry.second > 3 * cutoff / 4) continue;
        Board augmented = unpack(entry.first, n);
        const auto cofactors = permanent.first_row_cofactors(augmented, n);
        for (int col = 1; col < n; ++col) {
            ++augmented[col];
            const Count value = entry.second + cofactors[col];
            if (value <= cutoff) {
                std::vector<int> copies;
                for (int row = 0; row < n; ++row)
                    copies.insert(copies.end(), augmented[row * n + col] - '0', row);
                if (copies.size() != 4) throw std::runtime_error("Invalid merged column.");
                for (int other = 1; other < 4; ++other) {
                    Board child = split(augmented, n, col, copies[0], copies[other]);
                    if (!deficient_margins(child, n + 1))
                        throw std::runtime_error("Invalid reconstructed margins.");
                    sort_labels(child, n + 1);
                    const auto [position, inserted] = result.try_emplace(pack(child, n + 1), value);
                    if (!inserted && position->second != value)
                        throw std::runtime_error("Inconsistent permanent of a reconstruction.");
                }
            }
            --augmented[col];
        }
    }
    return result;
}

Boards lift(const Boards& input, int n, Count cutoff, unsigned workers) {
    std::vector<std::future<Boards>> futures;
    auto begin = input.begin();
    for (unsigned worker = 0; worker < workers; ++worker) {
        auto end = begin;
        std::advance(end, (input.size() + worker) / workers);
        futures.push_back(std::async(std::launch::async, lift_range, begin, end, n, cutoff));
        begin = end;
    }
    Boards result = futures.front().get();
    for (unsigned worker = 1; worker < workers; ++worker) {
        Boards partial = futures[worker].get();
        result.merge(partial);
        for (const auto& [key, value] : partial) {
            if (result.at(key) != value)
                throw std::runtime_error("Inconsistent count across lift batches.");
        }
    }
    return result;
}

void report_cubic(const Boards& seeds, int n, Count cutoff, Permanent& permanent) {
    Count minimum = 0;
    Board witness;
    for (const auto& seed : seeds) {
        Board augmented = unpack(seed.first, n);
        ++augmented[0];
        const Count value = permanent(augmented, n);
        if (witness.empty() || value < minimum || (value == minimum && augmented < witness)) {
            minimum = value;
            witness = std::move(augmented);
        }
    }
    const bool certified = 2 * (minimum - 1) / 3 <= cutoff;
    std::cout << "cubic " << n << ' ' << minimum << ' '
              << (certified ? "exact" : "upper-bound") << std::endl;
    std::cout << "cubic-witness " << witness << std::endl;
}

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    const unsigned workers = std::stoul(argv[4]);
    if (workers < 1 || workers > 16) return 2;
    const int last = std::stoi(argv[3]);
    if (last < 10 || last > 18) return 2;
    std::vector<Count> cutoffs(last + 1);
    cutoffs[last] = std::stoull(argv[2]);
    for (int n = last; n > 10; --n) cutoffs[n - 1] = 3 * cutoffs[n] / 4;
    Count cutoff = cutoffs[10];
    std::ifstream base(argv[1]);
    Permanent permanent;
    Boards boards;
    Board board;
    Count value;
    while (base >> value >> board) {
        if (!deficient_margins(board, 10) || value > cutoff || permanent(board, 10) != value)
            throw std::runtime_error("Invalid seed.");
        sort_labels(board, 10);
        boards.emplace(pack(board, 10), value);
    }
    if (!base.eof() || boards.empty()) return 2;
    for (int n = 10; n <= last; ++n) {
        const auto witness = std::min_element(boards.begin(), boards.end(), [](const auto& a, const auto& b) {
            return a.second < b.second || (a.second == b.second && a.first < b.first);
        });
        const Board witness_board = unpack(witness->first, n);
        if (!deficient_margins(witness_board, n) || permanent(witness_board, n) != witness->second)
            throw std::runtime_error("Failed witness replay.");
        std::cout << n << ' ' << cutoff << ' ' << boards.size() << ' ' << witness->second << std::endl;
        std::cout << "witness " << witness_board << std::endl;
        if (n >= 17) report_cubic(boards, n, cutoff, permanent);
        if (n == last) {
            std::vector<std::pair<PackedBoard, Count>> final_boards(boards.begin(), boards.end());
            std::sort(final_boards.begin(), final_boards.end());
            for (const auto& [key, count] : final_boards)
                std::cout << "board " << count << ' ' << unpack(key, n) << '\n';
            break;
        }
        cutoff = cutoffs[n + 1];
        if (cutoff >= 2 * witness->second)
            throw std::runtime_error("Doubled entry in deficient row needs a separate lift.");
        Boards next = lift(boards, n, cutoff, workers);
        if (cutoff >= (3 * witness->second + 1) / 2)
            lift_cubic_boundary(next, boards, n, cutoff, permanent);
        boards.swap(next);
        if (boards.empty()) {
            std::cout << "certified lower bound " << n + 1 << ' ' << cutoff + 1 << std::endl;
            break;
        }
    }
}
