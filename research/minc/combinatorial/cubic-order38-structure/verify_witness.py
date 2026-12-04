"""Verify binary cubic witnesses with recursive matching on residual shores."""
from functools import cache
from pathlib import Path
import sys


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def permanent(rows):
    order = len(rows)
    columns = [0] * order
    for row, neighbors in enumerate(rows):
        for col in bits(neighbors):
            columns[col] |= 1 << row

    @cache
    def count(left, right):
        if not left:
            return 1

        row = min(bits(left), key=lambda index: (rows[index] & right).bit_count())
        col = min(bits(right), key=lambda index: (columns[index] & left).bit_count())
        row_options = rows[row] & right
        col_options = columns[col] & left
        if row_options.bit_count() <= col_options.bit_count():
            return sum(count(left ^ (1 << row), right ^ (1 << j)) for j in bits(row_options))
        return sum(count(left ^ (1 << i), right ^ (1 << col)) for i in bits(col_options))

    full = (1 << order) - 1
    return count(full, full)


def verify(path):
    values = Path(path).read_text().split()
    order, expected, *rows = map(int, values)
    if len(rows) != order or any(mask <= 0 or mask.bit_length() > order for mask in rows):
        raise ValueError("Invalid row masks")
    if any(mask.bit_count() != 3 for mask in rows):
        raise ValueError("Invalid row margins")
    if any(sum((mask >> col) & 1 for mask in rows) != 3 for col in range(order)):
        raise ValueError("Invalid column margins")
    value = permanent(rows)
    if value != expected:
        raise ValueError(f"Expected {expected}, obtained {value}")
    print(order, value)


if __name__ == "__main__":
    for path in sys.argv[1:]:
        verify(path)
