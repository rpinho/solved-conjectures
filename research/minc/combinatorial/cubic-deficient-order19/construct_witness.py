"""Invert the minimum regular-column augmentation reported by check_cofactors."""

from itertools import combinations
from pathlib import Path
import sys


fields = {}
for line in Path(sys.argv[1]).read_text().splitlines():
    key, _, value = line.rpartition(" ")
    fields[key] = value
size = 18
column = int(fields["augmentation column"])
digits = fields["augmentation seed"]
permanent = int(fields["regular-column augmentation minimum"])
if not 1 <= column < size or len(digits) != size * size:
    raise ValueError("Invalid augmentation record.")
matrix = [list(map(int, digits[i:i + size])) for i in range(0, len(digits), size)]
matrix[0][column] += 1
copies = [i for i in range(size) for _ in range(matrix[i][column])]
if len(copies) != 4:
    raise ValueError("Augmented column must contain four copies.")
first = [0] * (size + 1)
first[column] = first[size] = 1
witnesses = []
for first_copy, second_copy in combinations(copies, 2):
    rows = [first]
    for row, original in enumerate(matrix):
        assigned = int(row == first_copy) + int(row == second_copy)
        split_row = original.copy() + [original[column] - assigned]
        split_row[column] = assigned
        rows.append(split_row)
    witnesses.append(rows)
witness = min(witnesses, key=lambda rows: (max(map(max, rows)), rows))
print(size + 1, permanent)
print("".join(str(value) for row in witness for value in row))
