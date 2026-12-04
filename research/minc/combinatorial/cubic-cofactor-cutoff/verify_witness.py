"""Verify binary cubic witnesses by exact column-set dynamic programming."""
from pathlib import Path
import sys


def permanent(rows):
    order = len(rows)
    columns = [
        sum(1 << row for row, mask in enumerate(rows) if mask & (1 << col))
        for col in range(order)
    ]
    pending = columns.copy()
    full = (1 << order) - 1
    counts = {0: 1}
    expired = 0
    seen = 0
    while pending:
        seen_once = seen_twice = 0
        for support in pending:
            seen_twice |= seen_once & support
            seen_once |= support
        support = min(
            pending,
            key=lambda mask: ((seen | mask) & (seen_once ^ (mask & ~seen_twice))).bit_count(),
        )
        pending.remove(support)
        seen |= support
        expired |= support & ~seen_twice
        next_counts = {}
        for used, count in counts.items():
            for_row = support & (full ^ used)
            while for_row:
                bit = for_row & -for_row
                child = used | bit
                if child & expired == expired:
                    next_counts[child] = next_counts.get(child, 0) + count
                for_row ^= bit
        counts = next_counts
    return counts.get(full, 0)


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
