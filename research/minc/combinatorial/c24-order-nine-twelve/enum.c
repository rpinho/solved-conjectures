/*
 * Exact minimum permanent over order-n nonnegative integer matrices with all
 * row and column sums k, separately for binary and nonbinary matrices.
 *
 * Visits every matrix whose rows and columns are both in nonincreasing
 * lexicographic order (row-major lexicographic maxima of row/column
 * permutation orbits satisfy this), as in attempts/c24_exact_minimum.c, but
 * keeps the subset dynamic program incremental by rows and shards the search
 * by the index of the completed prefix of PREFIX_ROWS rows.
 *
 * Usage: enum94 ORDER MARGIN SHARD SHARDS
 */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef PREFIX_ROWS
#define PREFIX_ROWS 4
#endif
enum { MAX_ORDER = 12 };

static int order, degree, shard, shards;
static unsigned prefix_masks[MAX_ORDER + 1][1 << MAX_ORDER];
static size_t mask_counts[MAX_ORDER + 1];
static unsigned char matrix[MAX_ORDER][MAX_ORDER];
static unsigned char witness[2][MAX_ORDER][MAX_ORDER];
static int remaining[MAX_ORDER];
static uint64_t examined[2], attaining[2], prefix_index;
static uint64_t minimum[] = {UINT64_MAX, UINT64_MAX};
static uint64_t dp[MAX_ORDER + 1][1 << MAX_ORDER];

static void extend_dp(int row)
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
            total += matrix[row][col] * dp[row][mask ^ (1u << col)];
        }
        dp[row + 1][mask] = total;
    }
}

static void finish(bool repeated)
{
    const int row = order - 1;
    const unsigned full = (1u << order) - 1;
    uint64_t permanent = 0;
    for (int col = 0; col < order; ++col)
        if (matrix[row][col])
            permanent += matrix[row][col] * dp[row][full ^ (1u << col)];
    ++examined[repeated];
    if (permanent < minimum[repeated]) {
        minimum[repeated] = permanent;
        attaining[repeated] = 0;
        memcpy(witness[repeated], matrix, sizeof matrix);
    }
    if (permanent == minimum[repeated])
        ++attaining[repeated];
}

static void build_row(int row, int col, int left, bool below_prev_row,
                      unsigned tied, unsigned next_tied, bool repeated)
{
    if (col == order) {
        if (left != 0)
            return;
        if (row + 1 == order) {
            finish(repeated);
            return;
        }
        if (row + 1 == PREFIX_ROWS && prefix_index++ % (uint64_t)shards != (uint64_t)shard)
            return;
        extend_dp(row);
        build_row(row + 1, 0, degree, false, next_tied, 0, repeated);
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
    if (argc != 5) {
        fprintf(stderr, "Usage: %s ORDER MARGIN SHARD SHARDS\n", argv[0]);
        return 2;
    }
    order = atoi(argv[1]);
    degree = atoi(argv[2]);
    shard = atoi(argv[3]);
    shards = atoi(argv[4]);
    if (order <= PREFIX_ROWS || order > MAX_ORDER || degree < 1 || degree > order ||
        shards < 1 || shard < 0 || shard >= shards)
        return 2;

    for (unsigned mask = 0; mask < 1u << order; ++mask) {
        const int size = __builtin_popcount(mask);
        prefix_masks[size][mask_counts[size]++] = mask;
    }
    dp[0][0] = 1;
    for (int col = 0; col < order; ++col)
        remaining[col] = degree;
    build_row(0, 0, degree, true, (1u << order) - 2, 0, false);

    printf("n=%d k=%d shard=%d/%d prefixes=%" PRIu64 "\n", order, degree, shard,
           shards, prefix_index);
    for (int type = 0; type < 2; ++type) {
        printf("%s: %" PRIu64 " matrices", type ? "nonbinary" : "binary", examined[type]);
        if (examined[type] == 0) {
            putchar('\n');
            continue;
        }
        printf(", minimum %" PRIu64 ", attaining %" PRIu64 "\n", minimum[type],
               attaining[type]);
        for (int row = 0; row < order; ++row)
            for (int col = 0; col < order; ++col)
                printf("%d%s", witness[type][row][col], col + 1 == order ? "\n" : " ");
    }
    return 0;
}
