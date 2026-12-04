"""Verify a cubic binary witness by branching on the sparsest remaining row."""

from functools import lru_cache
from pathlib import Path
import sys


def permanent(rows):
    @lru_cache(maxsize=None)
    def count(remaining, columns):
        if not remaining:
            return int(columns == 0)

        best_row, choices, degree = 0, 0, len(rows) + 1
        pending = remaining
        while pending:
            row_bit = pending & -pending
            pending ^= row_bit
            available = rows[row_bit.bit_length() - 1] & columns
            size = available.bit_count()
            if size < degree:
                best_row, choices, degree = row_bit, available, size
                if size == 0:
                    return 0

        total = 0
        while choices:
            column = choices & -choices
            choices ^= column
            total += count(remaining ^ best_row, columns ^ column)
        return total

    all_rows = (1 << len(rows)) - 1
    return count(all_rows, all_rows)


def main(path):
    order, expected, *rows = map(int, Path(path).read_text().split())
    full = (1 << order) - 1
    if len(rows) != order or any(row < 0 or row > full or row.bit_count() != 3 for row in rows):
        raise ValueError("Wrong order or row margins.")
    if any(sum((row >> col) & 1 for row in rows) != 3 for col in range(order)):
        raise ValueError("Wrong column margins.")
    value = permanent(rows)
    if value != expected:
        raise ValueError(f"Expected {expected}, got {value}.")
    print(order, value)


if __name__ == "__main__":
    main(sys.argv[1])
