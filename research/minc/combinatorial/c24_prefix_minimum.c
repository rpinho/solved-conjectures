#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/*
 * Keep a row-major lexicographic maximum under row and column permutations.
 * Such a matrix has both rows and columns sorted lexicographically. In
 * addition, sorting any individual row cannot make it exceed the first row.
 */
enum { MAX_ORDER = 11 };

static int order, degree;
static unsigned prefix_masks[MAX_ORDER + 1][1 << MAX_ORDER];
static size_t mask_counts[MAX_ORDER + 1];
static unsigned char matrix[MAX_ORDER][MAX_ORDER];
static unsigned char witness[2][MAX_ORDER][MAX_ORDER];
static int remaining[MAX_ORDER];
static uint64_t examined[2];
static uint64_t minimum[] = {UINT64_MAX, UINT64_MAX};
static uint64_t assignments[MAX_ORDER + 1][1 << MAX_ORDER];
static unsigned full_mask;
static size_t shard_count = 1, shard_index, next_shard;

static void extend_assignments(int row)
{
    unsigned support = 0;
    for (int col = 0; col < order; ++col)
        if (matrix[row][col] != 0)
            support |= 1u << col;
    for (size_t i = 0; i < mask_counts[row + 1]; ++i) {
        const unsigned mask = prefix_masks[row + 1][i];
        uint64_t total = 0;
        for (unsigned bits = mask & support; bits != 0; bits &= bits - 1) {
            const int col = __builtin_ctz(bits);
            total += matrix[row][col] * assignments[row][mask ^ (1u << col)];
        }
        assignments[row + 1][mask] = total;
    }
}

static void store(uint64_t permanent, bool repeated)
{
    ++examined[repeated];
    if (permanent < minimum[repeated]) {
        minimum[repeated] = permanent;
        memcpy(witness[repeated], matrix, sizeof matrix);
    }
}

static bool row_profile_fits(int row)
{
    /* A larger sorted row could be moved to the top, then maximized by a
       column permutation. The first differing histogram count decides. */
    int histogram[MAX_ORDER + 1] = {0};
    for (int col = 0; col < order; ++col) {
        ++histogram[matrix[row][col]];
        --histogram[matrix[0][col]];
    }
    for (int value = degree; value > 0; --value)
        if (histogram[value] != 0)
            return histogram[value] < 0;
    return true;
}

/* No recursion is needed when the column residuals determine the last row. */
static void finish(unsigned tied, bool repeated)
{
    int row = order - 1;
    bool lower = false;
    uint64_t permanent = 0;
    for (int col = 0; col < order; ++col) {
        const unsigned edge = 1u << col;
        const int entry = remaining[col];
        if (((tied & edge) && entry > remaining[col - 1]) ||
            (!lower && entry > matrix[row - 1][col]))
            return;
        lower |= entry < matrix[row - 1][col];
        repeated |= entry >= 2;
        matrix[row][col] = (unsigned char)entry;
        permanent += entry * assignments[row][full_mask ^ edge];
    }
    if (row_profile_fits(row))
        store(permanent, repeated);
}

/* Adjacent columns with identical prefixes can be sorted by the next entry. */
static void build_row(int row, int col, int left, bool below_prev_row,
                      unsigned tied, unsigned next_tied, bool repeated,
                      int suffix_capacity)
{
    if (col == order) {
        if (left != 0 || !row_profile_fits(row))
            return;
        /* Every worker reaches the same sequence of three-row prefixes. */
        if (row == 2 && next_shard++ % shard_count != shard_index)
            return;
        extend_assignments(row);
        if (row + 2 == order)
            finish(next_tied, repeated);
        else
            build_row(row + 1, 0, degree, false, next_tied, 0, repeated,
                      (order - row - 1) * degree);
        return;
    }

    const unsigned edge = 1u << col;
    const bool same_prefix = (tied & edge) != 0;
    const int upper = remaining[col] < left ? remaining[col] : left;
    int minimum_entry = remaining[col] - (order - row - 1) * degree;
    suffix_capacity -= remaining[col];
    const int required_here = left - suffix_capacity;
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
                  tied, next_tied | (still_tied ? edge : 0u), repeated || entry >= 2,
                  suffix_capacity);
        remaining[col] += entry;
    }
}

int main(int argc, char **argv)
{
    if (argc != 3 && argc != 5) {
        fprintf(stderr, "Usage: %s ORDER DEGREE [SHARD_INDEX SHARD_COUNT]\n", argv[0]);
        return 2;
    }
    order = atoi(argv[1]);
    degree = atoi(argv[2]);
    if (order < 2 || order > MAX_ORDER || degree < 1 || degree > order)
        return 2;
    if (argc == 5) {
        shard_index = strtoul(argv[3], NULL, 10);
        shard_count = strtoul(argv[4], NULL, 10);
        if (order < 4 || shard_index >= shard_count)
            return 2;
    }

    full_mask = (1u << order) - 1;
    for (unsigned mask = 0; mask <= full_mask; ++mask) {
        const int size = __builtin_popcount(mask);
        prefix_masks[size][mask_counts[size]++] = mask;
    }
    for (int col = 0; col < order; ++col)
        remaining[col] = degree;
    assignments[0][0] = 1;
    build_row(0, 0, degree, true, full_mask - 1, 0, false, order * degree);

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
