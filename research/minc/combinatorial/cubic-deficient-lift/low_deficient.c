#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/*
 * A row-major lexicographic maximum under row and column permutations has
 * both unmarked rows and unmarked columns sorted lexicographically. The recursion visits all
 * such matrices, including several representatives of some orbits.
 */
enum { MAX_ORDER = 11 };

static int order, degree;
static unsigned char matrix[MAX_ORDER][MAX_ORDER];
static unsigned char witness[2][MAX_ORDER][MAX_ORDER];
static int remaining[MAX_ORDER];
static uint64_t examined[2];
static uint64_t minimum[] = {UINT64_MAX, UINT64_MAX};

static uint64_t limit;
static uint64_t memo[1 << MAX_ORDER];
static uint32_t seen[1 << MAX_ORDER], stamp;
static unsigned supports[MAX_ORDER];

static uint64_t count(int row, unsigned used)
{
    if (row == order)
        return 1;
    if (seen[used] == stamp)
        return memo[used];
    uint64_t total = 0;
    for (unsigned available = supports[row] & ~used; available; available &= available - 1) {
        const unsigned bit = available & -available;
        total += matrix[row][__builtin_ctz(bit)] * count(row + 1, used | bit);
    }
    seen[used] = stamp;
    return memo[used] = total;
}

static void evaluate(bool repeated)
{
    for (int row = 0; row < order; ++row) {
        supports[row] = 0;
        for (int col = 0; col < order; ++col)
            if (matrix[row][col])
                supports[row] |= 1u << col;
    }
    if (++stamp == 0)
        abort(); /* Supported cubic searches visit fewer than 2^32 representatives. */
    const uint64_t permanent = count(0, 0);
    if (limit && permanent <= limit) {
        printf("%" PRIu64 " ", permanent);
        for (int row = 0; row < order; ++row)
            for (int col = 0; col < order; ++col)
                putchar('0' + matrix[row][col]);
        putchar('\n');
    }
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
                build_row(row + 1, 0, degree, row == 0, next_tied, 0, repeated);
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
    if (argc < 3 || argc > 4) {
        fprintf(stderr, "Usage: %s ORDER DEGREE [CUTOFF]\n", argv[0]);
        return 2;
    }
    order = atoi(argv[1]);
    degree = atoi(argv[2]);
    if (order < 1 || order > MAX_ORDER || degree < 1 || degree > order)
        return 2;

    limit = argc == 4 ? strtoull(argv[3], NULL, 10) : 0;
    for (int col = 0; col < order; ++col)
        remaining[col] = degree;
    remaining[0] = degree - 1;
    build_row(0, 0, degree - 1, true, (1u << order) - 4, 0, false);

    if (limit) {
        fprintf(stderr, "enumerated %" PRIu64 " binary and %" PRIu64 " nonbinary representatives\n",
                examined[0], examined[1]);
        return 0;
    }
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
