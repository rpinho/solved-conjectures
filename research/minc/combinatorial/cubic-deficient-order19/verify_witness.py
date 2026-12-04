"""Count the supplied order-19 deficient witness using integer Ryser inclusion-exclusion."""

from pathlib import Path
import sys


def permanent(matrix):
    order = len(matrix)
    by_column = [
        [(row, matrix[row][col]) for row in range(order) if matrix[row][col]]
        for col in range(order)
    ]
    sums = [0] * order
    previous = 0
    total = 0
    for index in range(1, 1 << order):
        gray = index ^ (index >> 1)
        bit = gray ^ previous
        direction = 1 if gray & bit else -1
        for row, value in by_column[bit.bit_length() - 1]:
            sums[row] += direction * value
        product = 1
        for value in sums:
            product *= value
            if not product:
                break
        total += -product if (order - gray.bit_count()) % 2 else product
        previous = gray
    return total


def main(path):
    header, entries = Path(path).read_text().splitlines()
    order, expected = map(int, header.split())
    if order != 19 or len(entries) != order**2:
        raise ValueError("Wrong dimensions.")
    matrix = [list(map(int, entries[i:i + order])) for i in range(0, len(entries), order)]
    margins = [2] + [3] * (order - 1)
    if list(map(sum, matrix)) != margins or list(map(sum, zip(*matrix))) != margins:
        raise ValueError("Wrong margins.")
    actual = permanent(matrix)
    if actual != expected:
        raise ValueError(f"Expected {expected}, obtained {actual}.")
    print(order, actual)


if __name__ == "__main__":
    main(sys.argv[1])
