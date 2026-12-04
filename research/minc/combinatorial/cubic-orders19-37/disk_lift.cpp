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

#include <filesystem>
#include <cstdio>

namespace fs = std::filesystem;

struct Record {
    PackedBoard board;
    std::uint16_t value;
};

static_assert(sizeof(Record) == 38);
constexpr unsigned bucket_count = 64;

bool read(std::istream& input, Record& record) {
    input.read(reinterpret_cast<char*>(&record), sizeof(record));
    if (input) return true;
    if (input.eof() && input.gcount() == 0) return false;
    throw std::runtime_error("Truncated record file.");
}

void write(std::ostream& output, const Record& record) {
    output.write(reinterpret_cast<const char*>(&record), sizeof(record));
    if (!output) throw std::runtime_error("Cannot write record.");
}

fs::path bucket_path(const fs::path& directory, unsigned worker, unsigned bucket) {
    return directory / (std::to_string(worker) + "-" + std::to_string(bucket) + ".bin");
}

void generate(const fs::path& path, const fs::path& directory, int order,
              Count cutoff, bool cubic_boundary, unsigned worker,
              std::size_t start, std::size_t count) {
    std::ifstream input(path, std::ios::binary);
    if (!input.seekg(static_cast<std::streamoff>(start * sizeof(Record))))
        throw std::runtime_error("Cannot seek to input batch.");
    std::array<std::ofstream, bucket_count> files;
    for (unsigned bucket = 0; bucket < files.size(); ++bucket) {
        files[bucket].open(bucket_path(directory, worker, bucket), std::ios::binary);
        if (!files[bucket]) throw std::runtime_error("Cannot open output bucket.");
    }
    const auto emit = [&](Board child, Count value) {
        if (!deficient_margins(child, order + 1))
            throw std::runtime_error("Invalid reconstructed margins.");
        sort_labels(child, order + 1);
        const PackedBoard packed = pack(child, order + 1);
        const auto hash = PackedHash{}(packed);
        write(files[(hash ^ (hash >> 32)) % bucket_count],
              {packed, static_cast<std::uint16_t>(value)});
    };

    Permanent permanent;
    Record entry{};
    for (std::size_t index = 0; index < count; ++index) {
        if (!read(input, entry) || entry.value > 3 * cutoff / 4)
            throw std::runtime_error("Wrong input stage or incomplete partition.");
        Board board = unpack(entry.board, order);
        const auto cofactors = permanent.first_row_cofactors(board, order);
        for (int col = 1; col < order; ++col) {
            const Count value = entry.value + cofactors[col];
            if (value > cutoff) continue;
            ++board[col];
            std::array<int, 4> copies{};
            std::size_t length = 0;
            for (int row = 0; row < order; ++row)
                for (int copy = 0; copy < board[row * order + col] - '0'; ++copy)
                    copies.at(length++) = row;
            if (length != copies.size()) throw std::runtime_error("Wrong column margin.");
            for (std::size_t other = 1; other < copies.size(); ++other)
                emit(split(board, order, col, copies[0], copies[other]), value);
            --board[col];
        }
        if (cubic_boundary && entry.value <= 2 * cutoff / 3) {
            const Count value = entry.value + cofactors[0];
            if (value > cutoff) continue;
            ++board[0];
            for (int col = 0; col < order; ++col) {
                for (int row = 0; row < order; ++row) {
                    if (board[row * order + col] == '0') continue;
                    Board child = split(board, order, col, row, -1);
                    for (int line = 0; line <= order; ++line)
                        std::swap(child[line * (order + 1)], child[line * (order + 1) + col]);
                    emit(std::move(child), value);
                }
            }
        }
    }
    for (auto& file : files) {
        file.close();
        if (!file) throw std::runtime_error("Could not flush output bucket.");
    }
}

std::pair<std::size_t, Record> collect(const fs::path& output_path,
                                      const fs::path& directory, unsigned workers) {
    std::ofstream output(output_path, std::ios::binary);
    std::vector<Record> bucket_records;
    std::size_t unique = 0;
    Record least{{}, UINT16_MAX};
    for (unsigned bucket = 0; bucket < bucket_count; ++bucket) {
        std::size_t bytes = 0;
        for (unsigned worker = 0; worker < workers; ++worker)
            bytes += fs::file_size(bucket_path(directory, worker, bucket));
        bucket_records.clear();
        bucket_records.reserve(bytes / sizeof(Record));
        for (unsigned worker = 0; worker < workers; ++worker) {
            const auto path = bucket_path(directory, worker, bucket);
            std::ifstream input(path, std::ios::binary);
            Record item{};
            while (read(input, item)) bucket_records.push_back(item);
            input.close();
            // These raw bucket files are scratch copies made by this process.
            fs::remove(path);
        }
        std::sort(bucket_records.begin(), bucket_records.end(),
                  [](const Record& a, const Record& b) { return a.board < b.board; });
        bool first = true;
        Record previous{};
        for (const auto& item : bucket_records) {
            if (!first && previous.board == item.board) {
                if (previous.value != item.value)
                    throw std::runtime_error("Inconsistent duplicate permanent.");
                continue;
            }
            write(output, item);
            previous = item;
            first = false;
            ++unique;
            if (std::pair{item.value, item.board} < std::pair{least.value, least.board})
                least = item;
        }
    }
    output.close();
    if (!output || !unique) throw std::runtime_error("Incomplete output stage.");
    return {unique, least};
}

int main(int argc, char** argv) {
    if (argc != 6) return 2;
    const Count target = std::stoull(argv[2]);
    const int last = std::stoi(argv[3]);
    const unsigned workers = std::stoul(argv[4]);
    const fs::path directory = argv[5];
    if (target > UINT16_MAX || last < 11 || last > 18 || workers == 0 || workers > 3 ||
        !fs::create_directory(directory)) return 2;

    std::vector<Count> cutoffs(last + 1);
    cutoffs[last] = target;
    for (int order = last; order > 10; --order) cutoffs[order - 1] = 3 * cutoffs[order] / 4;

    std::ifstream seed(argv[1]);
    if (!seed) return 2;
    Permanent permanent;
    Boards board_set;
    Count value;
    Board board;
    while (seed >> value >> board) {
        if (value > cutoffs[10] || !deficient_margins(board, 10) || permanent(board, 10) != value)
            throw std::runtime_error("Invalid order-ten seed.");
        sort_labels(board, 10);
        board_set.emplace(pack(board, 10), value);
    }
    if (!seed.eof() || board_set.empty()) return 2;

    std::size_t count = board_set.size();
    Record least{{}, UINT16_MAX};
    std::ofstream seed_stage(directory / "10.bin", std::ios::binary);
    for (const auto& [packed, permanent_value] : board_set) {
        const Record item{packed, static_cast<std::uint16_t>(permanent_value)};
        write(seed_stage, item);
        if (std::pair{item.value, item.board} < std::pair{least.value, least.board})
            least = item;
    }
    seed_stage.close();
    if (!seed_stage) return 2;
    board_set.clear();

    for (int order = 10; order <= last; ++order) {
        const auto current = directory / (std::to_string(order) + ".bin");
        const auto witness = unpack(least.board, order);
        if (!deficient_margins(witness, order) || permanent(witness, order) != least.value)
            throw std::runtime_error("Bad stage witness.");
        std::cout << order << ' ' << cutoffs[order] << ' ' << count << ' ' << least.value << '\n';
        std::cout << "witness " << witness << std::endl;
        if (order == last) {
            std::ifstream input(current, std::ios::binary);
            Record item{};
            while (read(input, item))
                std::cout << "board " << item.value << ' ' << unpack(item.board, order) << '\n';
            break;
        }
        const Count cutoff = cutoffs[order + 1];
        if (cutoff >= 2ULL * least.value)
            throw std::runtime_error("Same-column branch needs explicit lift.");
        const bool cubic_boundary = cutoff >= (3ULL * least.value + 1) / 2;
        std::vector<std::future<void>> tasks;
        for (unsigned worker = 0; worker < workers; ++worker) {
            const std::size_t start = count * worker / workers;
            const std::size_t end = count * (worker + 1) / workers;
            tasks.push_back(std::async(std::launch::async, generate, current, directory, order,
                                       cutoff, cubic_boundary, worker, start, end - start));
        }
        for (auto& task : tasks) task.get();
        const auto next = collect(directory / (std::to_string(order + 1) + ".bin"), directory, workers);
        count = next.first;
        least = next.second;
    }
}
