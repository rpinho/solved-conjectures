"""Count perfect matchings of a binary cubic matrix by row expansion."""

from functools import cache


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
