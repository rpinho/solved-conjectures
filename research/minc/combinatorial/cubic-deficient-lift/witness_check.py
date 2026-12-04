"""Independently verify binary cubic witnesses by branching on the tightest row."""

import argparse
from functools import cache

from circulants import minimum


def verify(n, rows):
    full = (1 << n) - 1
    if len(rows) != n or any(row & ~full or row.bit_count() != 3 for row in rows):
        raise ValueError(f"Invalid row margins at order {n}.")
    for col in range(n):
        if sum((row >> col) & 1 for row in rows) != 3:
            raise ValueError(f"Invalid column margins at order {n}.")

    @cache
    def match(unassigned_rows, available_columns):
        if not unassigned_rows:
            return 1
        fewest = 4
        remaining = unassigned_rows
        while remaining:
            row_bit = remaining & -remaining
            remaining ^= row_bit
            options = rows[row_bit.bit_length() - 1] & available_columns
            count = options.bit_count()
            if count == 0:
                return 0
            if count < fewest:
                fewest, best_row, best_options = count, row_bit, options
        total = 0
        while best_options:
            col = best_options & -best_options
            best_options ^= col
            total += match(unassigned_rows ^ best_row, available_columns ^ col)
        return total

    result = match(full, full)
    match.cache_clear()
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses")
    parser.add_argument("--anchor-order", type=int, default=15)
    parser.add_argument("--anchor-value", type=int, default=186)
    args = parser.parse_args()
    v = {args.anchor_order: args.anchor_value}
    for m in range(args.anchor_order + 1, 32):
        v[m] = (4 * v[m - 1] + 2) // 3

    with open(args.witnesses) as source:
        for line in source:
            n, value, *rows = map(int, line.split())
            measured = verify(n, rows)
            if measured != value:
                raise ValueError(f"Witness permanent {measured} differs from {value}.")
            circulant, a, b = minimum(n)
            lower = (5 * v[n - 1] + 1) // 2
            print(n, value, circulant, a, b, lower, value < lower, value < circulant)
