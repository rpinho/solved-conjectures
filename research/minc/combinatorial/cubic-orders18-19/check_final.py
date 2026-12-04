"""Recount all final deficient matrices and their column augmentations."""

from functools import lru_cache
from pathlib import Path
import sys


def evaluate(digits, order):
    rows = tuple(
        tuple(map(int, digits[offset:offset + order]))
        for offset in range(0, len(digits), order)
    )
    margins = (2,) + (3,) * (order - 1)
    if (
        len(digits) != order * order
        or tuple(map(sum, rows)) != margins
        or tuple(map(sum, zip(*rows))) != margins
    ):
        raise ValueError("Wrong dimensions or margins for a deficient board.")

    supports = tuple(
        tuple((1 << col, multiplicity) for col, multiplicity in enumerate(row) if multiplicity)
        for row in rows
    )

    @lru_cache(maxsize=None)
    def count(row, columns):
        if row == order:
            return int(columns == 0)
        return sum(
            multiplicity * count(row + 1, columns ^ bit)
            for bit, multiplicity in supports[row]
            if columns & bit
        )

    columns = (1 << order) - 1
    cofactors = tuple(count(1, columns ^ (1 << col)) for col in range(order))
    permanent = sum(multiplicity * cofactor for multiplicity, cofactor in zip(rows[0], cofactors))
    count.cache_clear()
    return permanent, tuple(permanent + cofactor for cofactor in cofactors)


def split_augmented_column(digits, order, column):
    rows = [
        list(map(int, digits[offset:offset + order]))
        for offset in range(0, len(digits), order)
    ]
    rows[0][column] += 1
    copies = [row for row in range(order) for _ in range(rows[row][column])]
    if len(copies) != 4:
        raise ValueError("Expected four copies in the augmented column.")
    new_row = [0] * (order + 1)
    new_row[column] = new_row[-1] = 1
    for row in rows:
        row.append(row[column])
        row[column] = 0
    for row in copies[:2]:
        rows[row][column] += 1
        rows[row][-1] -= 1
    return "".join(str(entry) for row in [new_row, *rows] for entry in row)


def main(path):
    stages = {}
    final = {}
    for line in Path(path).read_text().splitlines():
        fields = line.split()
        if fields[0].isdigit():
            order, cutoff, size, minimum = map(int, fields)
            stages[order] = cutoff, size, minimum
        elif fields[0] == "board":
            _, value, board = fields
            if board in final:
                raise ValueError("Duplicate board record.")
            final[board] = int(value)

    order = max(stages)
    cutoff, size, minimum = stages[order]
    if order != 18 or cutoff != 468 or size != len(final) or not final:
        raise ValueError("Expected the complete nonempty order-18 list through 468.")

    completions = []
    augmentations = []
    for board, expected in final.items():
        permanent, values = evaluate(board, order)
        if permanent != expected or permanent > cutoff:
            raise ValueError("Incorrect permanent in final record.")
        completions.append(values[0])
        augmentations.extend((value, column, board) for column, value in enumerate(values) if column)
    if minimum != min(final.values()):
        raise ValueError("Incorrect deficient minimum.")
    print("final records", size)
    print("deficient minimum", minimum)
    print("cubic completion minimum", min(completions))
    value, column, seed = min(augmentations)
    lifted = split_augmented_column(seed, order, column)
    if evaluate(lifted, order + 1)[0] != value:
        raise ValueError("The split failed to preserve the augmented permanent.")
    print("regular-column augmentation minimum", value)
    print(order + 1, value, "witness", value)
    print("witness", lifted)


if __name__ == "__main__":
    main(sys.argv[1])
