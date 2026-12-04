"""Independently recount the order-19 parents by joining matchings of two row sets."""
from collections import Counter
from pathlib import Path
import sys


def row_masks(row):
    return [1 << col for col, digit in enumerate(row) for _ in range(int(digit))]


def counts(rows):
    states = Counter({0: 1})
    for row in rows:
        updated = Counter()
        for used, count in states.items():
            for bit in row:
                if not (used & bit):
                    updated[used | bit] += count
        states = updated
    return states


def check_parent(board):
    order = 19
    rows = [row_masks(board[i : i + order]) for i in range(0, len(board), order)]
    margins = [2] + [3] * (order - 1)
    columns = Counter(bit for row in rows for bit in row)
    if len(board) != order**2 or [len(row) for row in rows] != margins:
        raise ValueError("Invalid row margins")
    if [columns[1 << col] for col in range(order)] != margins:
        raise ValueError("Invalid column margins")
    left = counts(rows[1:10])
    right = counts(rows[10:])
    full = (1 << order) - 1
    cofactors = [
        sum(
            count * right.get(full ^ (used | (1 << col)), 0)
            for used, count in left.items()
            if not (used & (1 << col))
        )
        for col in range(order)
    ]
    value = sum(cofactors[bit.bit_length() - 1] for bit in rows[0])
    return value, value + cofactors[0], value + min(cofactors[1:])


def verify_witness(path):
    header, board = Path(path).read_text().splitlines()
    order, expected = map(int, header.split())
    if order != 20 or len(board) != order * order or set(board) - {"0", "1", "2", "3"}:
        raise ValueError("Invalid order-20 witness")
    rows = [row_masks(board[i : i + order]) for i in range(0, len(board), order)]
    margins = [2] + [3] * (order - 1)
    columns = Counter(bit for row in rows for bit in row)
    if [len(row) for row in rows] != margins or [columns[1 << col] for col in range(order)] != margins:
        raise ValueError("Invalid witness margins")
    left = counts(rows[: order // 2])
    right = counts(rows[order // 2 :])
    full = (1 << order) - 1
    actual = sum(count * right.get(full ^ used, 0) for used, count in left.items())
    if actual != expected:
        raise ValueError(f"Expected {expected}, obtained {actual}")
    print("order-20 witness", actual)


def main(path):
    records = set()
    cubic_minimum = None
    deficient_minimum = None
    for line in Path(path).read_text().splitlines():
        if not line.startswith("candidate-19 "):
            continue
        _, listed, board = line.split()
        value, completed, augmented = check_parent(board)
        if value != int(listed) or value > 639 or board in records:
            raise ValueError("Incorrect or duplicated input")
        records.add(board)
        cubic_minimum = completed if cubic_minimum is None else min(cubic_minimum, completed)
        deficient_minimum = augmented if deficient_minimum is None else min(deficient_minimum, augmented)
    if not records:
        raise ValueError("No reconstructed parents")
    print(len(records), "order-19 parents verified")
    print("least cubic order-19 completion", cubic_minimum)
    print("least order-20 augmentation", deficient_minimum)


if __name__ == "__main__":
    main(sys.argv[1])
    if len(sys.argv) > 2:
        verify_witness(sys.argv[2])
