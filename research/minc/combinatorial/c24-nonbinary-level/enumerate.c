#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "bounds.h"

enum { FULL_MASK = (1 << ORDER) - 1,
       KEY_COUNT = 1 << (PROFILE_BITS * MAX_ENTRY) };

static unsigned char matrix[ORDER][ORDER], witnesses[2][ORDER][ORDER];
static unsigned remaining[ORDER], column_keys[ORDER];
static unsigned digit[MAX_ENTRY + 1];
static unsigned by_size[ORDER + 1][1 << ORDER], mask_counts[ORDER + 1];
static unsigned assignments[ORDER + 1][1 << ORDER];
static unsigned minima[2] = {TARGET + 1, TARGET + 1};
static uint64_t examined[2], attaining[2], reached[ORDER + 1];
static unsigned first_profile;
static unsigned shard_count = 1, shard_index, next_shard;

static bool column_profiles_fit(unsigned rows_left)
{
    unsigned histogram = 0;
    const unsigned char *classes = lower_class + rows_left * KEY_COUNT;
    for (unsigned col = 0; col < ORDER; ++col) {
        const unsigned profile = classes[column_keys[col]];
        if (profile == 0)
            return false;
        histogram += stride[profile - 1];
    }
    return allowed[histogram] != 0;
}

static void extend_assignments(unsigned row)
{
    unsigned support = 0;
    for (unsigned col = 0; col < ORDER; ++col)
        if (matrix[row][col] != 0)
            support |= 1u << col;
    for (unsigned pos = 0; pos < mask_counts[row + 1]; ++pos) {
        const unsigned mask = by_size[row + 1][pos];
        unsigned sum = 0;
        for (unsigned choices = mask & support; choices; choices &= choices - 1) {
            const unsigned col = __builtin_ctz(choices);
            sum += matrix[row][col] * assignments[row][mask ^ (1u << col)];
        }
        assignments[row + 1][mask] = sum;
    }
}

static void finish(unsigned tied, unsigned histogram, bool repeated)
{
    const unsigned row = ORDER - 1;
    unsigned key = 0, permanent = 0;
    bool below = false;
    for (unsigned col = 0; col < ORDER; ++col) {
        const unsigned edge = 1u << col;
        const unsigned entry = remaining[col];
        if (entry > MAX_ENTRY ||
            ((tied & edge) && entry > remaining[col - 1]) ||
            (!below && entry > matrix[row - 1][col]))
            return;
        below |= entry < matrix[row - 1][col];
        repeated |= entry >= 2;
        matrix[row][col] = entry;
        key += digit[entry];
        permanent += entry * assignments[row][FULL_MASK ^ edge];
    }
    const unsigned profile = lower_class[key];
    if (!profile || profile > first_profile || !allowed[histogram + stride[profile - 1]])
        return;
    ++examined[repeated];
    if (permanent < minima[repeated]) {
        minima[repeated] = permanent;
        attaining[repeated] = 0;
        memcpy(witnesses[repeated], matrix, sizeof matrix);
    }
    if (permanent == minima[repeated] && permanent <= TARGET)
        ++attaining[repeated];
}

static void build_row(unsigned row, unsigned col, unsigned left, bool below,
                      unsigned tied, unsigned next_tied, unsigned row_key,
                      unsigned histogram, bool repeated, unsigned suffix)
{
    if (col == ORDER) {
        if (left)
            return;
        const unsigned profile = lower_class[row_key];
        if (!profile || (row && profile > first_profile))
            return;
        const unsigned next_histogram = histogram + stride[profile - 1];
        if (!allowed[next_histogram] || !column_profiles_fit(ORDER - row - 1))
            return;
        if (row == 0)
            first_profile = profile;
        if (row == 2 && next_shard++ % shard_count != shard_index)
            return;
        ++reached[row + 1];
        extend_assignments(row);
        if (row == ORDER - 2)
            finish(next_tied, next_histogram, repeated);
        else
            build_row(row + 1, 0, MARGIN, false, next_tied, 0, 0, next_histogram,
                      repeated, (ORDER - row - 1) * MARGIN);
        return;
    }

    const unsigned edge = 1u << col;
    const bool same_prefix = (tied & edge) != 0;
    const unsigned prev_entry = row ? matrix[row - 1][col] : MAX_ENTRY;
    int high = left < remaining[col] ? left : remaining[col];
    if (high > MAX_ENTRY)
        high = MAX_ENTRY;
    if (same_prefix && high > matrix[row][col - 1])
        high = matrix[row][col - 1];
    if (!below && high > (int)prev_entry)
        high = prev_entry;
    suffix -= remaining[col];
    int low = (int)left - (int)suffix;
    const int column_minimum = (int)remaining[col] - ((int)ORDER - (int)row - 1) * MAX_ENTRY;
    if (low < column_minimum)
        low = column_minimum;
    if (low < 0)
        low = 0;

    for (int entry = high; entry >= low; --entry) {
        const bool still_tied = same_prefix && entry == matrix[row][col - 1];
        matrix[row][col] = entry;
        remaining[col] -= entry;
        column_keys[col] += digit[entry];
        build_row(row, col + 1, left - entry, below || (unsigned)entry < prev_entry,
                  tied, next_tied | (still_tied ? edge : 0), row_key + digit[entry],
                  histogram, repeated || entry >= 2, suffix);
        column_keys[col] -= digit[entry];
        remaining[col] += entry;
    }
}

int main(int argc, char **argv)
{
    if (argc == 3) {
        shard_index = strtoul(argv[1], NULL, 10);
        shard_count = strtoul(argv[2], NULL, 10);
        if (!shard_count || shard_index >= shard_count)
            return 2;
    } else if (argc != 1) {
        return 2;
    }
    for (unsigned mask = 0; mask <= FULL_MASK; ++mask) {
        const unsigned size = __builtin_popcount(mask);
        by_size[size][mask_counts[size]++] = mask;
    }
    for (unsigned entry = 1; entry <= MAX_ENTRY; ++entry)
        digit[entry] = 1u << (PROFILE_BITS * (entry - 1));
    for (unsigned col = 0; col < ORDER; ++col)
        remaining[col] = MARGIN;
    assignments[0][0] = 1;
    build_row(0, 0, MARGIN, true, FULL_MASK - 1, 0, 0, 0, false, ORDER * MARGIN);

    printf("margin %d, bound %d, shard %u of %u\n", MARGIN, TARGET, shard_index, shard_count);
    for (unsigned depth = 1; depth < ORDER; ++depth)
        printf("depth %u: %" PRIu64 "\n", depth, reached[depth]);
    for (unsigned kind = 0; kind < 2; ++kind) {
        printf("%s: %" PRIu64 " evaluated, minimum ", kind ? "nonbinary" : "binary",
               examined[kind]);
        if (minima[kind] > TARGET) {
            printf("> %d\n", TARGET);
            continue;
        }
        printf("%u at %" PRIu64 " leaves\n", minima[kind], attaining[kind]);
        for (unsigned row = 0; row < ORDER; ++row)
            for (unsigned col = 0; col < ORDER; ++col)
                printf("%d%c", witnesses[kind][row][col], col + 1 == ORDER ? '\n' : ' ');
    }
}
