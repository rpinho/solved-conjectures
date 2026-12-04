#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/*
 * A row-major lexicographic maximum under row and column permutations has
 * both rows and columns sorted lexicographically. The recursion visits all
 * such matrices, including several representatives of some orbits.
 */
enum { MAX_ORDER = 11 };

static int order, degree;
static unsigned prefix_masks[MAX_ORDER + 1][1 << MAX_ORDER];
static size_t mask_counts[MAX_ORDER + 1];
static unsigned char matrix[MAX_ORDER][MAX_ORDER];
static unsigned char witness[2][MAX_ORDER][MAX_ORDER];
static int remaining[MAX_ORDER];
static uint64_t examined[2];
static uint64_t avoids[] = {UINT64_MAX, UINT64_MAX};
static uint64_t minimum[] = {UINT64_MAX, UINT64_MAX};

static void evaluate(bool repeated)
{
    uint64_t assignments[1 << MAX_ORDER];
    assignments[0] = 1;
    for (int row = 0; row < order; ++row) {
        unsigned support = 0;
        for (int col = 0; col < order; ++col)
            if (matrix[row][col] != 0)
                support |= 1u << col;
        for (size_t i = 0; i < mask_counts[row + 1]; ++i) {
            const unsigned mask = prefix_masks[row + 1][i];
            uint64_t total = 0;
            for (unsigned bits = mask & support; bits != 0; bits &= bits - 1) {
                const int col = __builtin_ctz(bits);
                total += matrix[row][col] * assignments[mask ^ (1u << col)];
            }
            assignments[mask] = total;
        }
    }

    const uint64_t permanent = assignments[(1u << order) - 1];
    /* Propagate exact suffix counts through the same used-column states.
       Each transition contributes to all matchings through its edge copy. */
    uint64_t suffix[1 << MAX_ORDER];
    suffix[(1u << order) - 1] = 1;
    for (int row = order - 1; row >= 0; --row) {
        uint64_t cofactor[MAX_ORDER] = {0};
        unsigned support = 0;
        for (int col = 0; col < order; ++col)
            if (matrix[row][col] != 0)
                support |= 1u << col;
        for (size_t i = 0; i < mask_counts[row]; ++i) {
            const unsigned mask = prefix_masks[row][i];
            uint64_t total = 0;
            for (unsigned bits = support & ~mask; bits != 0; bits &= bits - 1) {
                const unsigned bit = bits & -bits;
                const int col = __builtin_ctz(bit);
                const uint64_t continuation = suffix[mask | bit];
                cofactor[col] += assignments[mask] * continuation;
                total += matrix[row][col] * continuation;
            }
            suffix[mask] = total;
        }
        for (int col = 0; col < order; ++col) {
            if (!matrix[row][col]) continue;
            const uint64_t avoiding = permanent - cofactor[col];
            if (avoiding < avoids[repeated]) {
                avoids[repeated] = avoiding;
                printf("avoids %s %" PRIu64 " at %d %d: ", repeated ? "nonbinary" : "binary",
                       avoiding, row, col);
                for (int i = 0; i < order; ++i)
                    for (int j = 0; j < order; ++j) printf("%d", matrix[i][j]);
                putchar('\n');
            }
        }
    }
    if (suffix[0] != permanent) abort();
    ++examined[repeated];
    if (permanent < minimum[repeated]) {
        minimum[repeated] = permanent;
        memcpy(witness[repeated], matrix, sizeof matrix);
    }
}

/* Adjacent columns with identical prefixes can be sorted by the next entry. */
static void build_row(int row, int col, int left, bool below_prev_row,
                      unsigned tied, unsigned next_tied, bool repeated)
{
    if (col == order) {
        if (left == 0) {
            if (row + 1 == order)
                evaluate(repeated);
            else
                build_row(row + 1, 0, degree, false, next_tied, 0, repeated);
        }
        return;
    }

    const unsigned edge = 1u << col;
    const bool same_prefix = (tied & edge) != 0;
    const int upper = remaining[col] < left ? remaining[col] : left;
    int minimum_entry = remaining[col] - (order - row - 1) * degree;
    int required_here = left;
    for (int follower = col + 1; follower < order; ++follower)
        required_here -= remaining[follower];
    if (minimum_entry < required_here)
        minimum_entry = required_here;

    for (int entry = upper; entry >= 0 && entry >= minimum_entry; --entry) {
        if (same_prefix && entry > matrix[row][col - 1])
            continue;
        const int prev_entry = row == 0 ? degree : matrix[row - 1][col];
        if (!below_prev_row && entry > prev_entry)
            continue;
        const bool still_tied = same_prefix && entry == matrix[row][col - 1];
        matrix[row][col] = (unsigned char)entry;
        remaining[col] -= entry;
        build_row(row, col + 1, left - entry, below_prev_row || entry < prev_entry,
                  tied, next_tied | (still_tied ? edge : 0u),
                  repeated || entry >= 2);
        remaining[col] += entry;
    }
}

int main(int argc, char **argv)
{
    if (argc != 3) {
        fprintf(stderr, "Usage: %s ORDER DEGREE\n", argv[0]);
        return 2;
    }
    order = atoi(argv[1]);
    degree = atoi(argv[2]);
    if (order < 1 || order > MAX_ORDER || degree < 1 || degree > order)
        return 2;

    for (unsigned mask = 0; mask < 1u << order; ++mask) {
        const int size = __builtin_popcount(mask);
        prefix_masks[size][mask_counts[size]++] = mask;
    }
    for (int col = 0; col < order; ++col)
        remaining[col] = degree;
    build_row(0, 0, degree, true, (1u << order) - 2, 0, false);

    printf("n=%d k=%d\n", order, degree);
    for (int type = 0; type < 2; ++type) {
        printf("%s: %" PRIu64 " matrices", type ? "nonbinary" : "binary",
               examined[type]);
        if (examined[type] == 0) {
            putchar('\n');
            continue;
        }
        printf(", minimum %" PRIu64 "\n", minimum[type]);
        for (int row = 0; row < order; ++row) {
            for (int col = 0; col < order; ++col)
                printf("%d%s", witness[type][row][col], col + 1 == order ? "\n" : " ");
        }
    }
    return 0;
}
