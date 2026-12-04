"""Replay the independent referee's labeled matching checks on seeded cores."""

from itertools import permutations, product
from random import Random

def random_core(order, random):
    board = [[0] * order for _ in range(order)]
    for _ in range(3):
        columns = list(range(order))
        random.shuffle(columns)
        for row, col in enumerate(columns):
            board[row][col] += 1
    return board


def labeled_matchings(labels, order):
    by_cell = {}
    for label in labels:
        by_cell.setdefault(label[:2], []).append(label)
    for columns in permutations(range(order)):
        yield from product(*(by_cell.get(cell, ()) for cell in enumerate(columns)))


def board_permanent(board):
    counts = {0: 1}
    for row in board:
        children = {}
        for used, subtotal in counts.items():
            for column, multiplicity in enumerate(row):
                bit = 1 << column
                if multiplicity and not (used & bit):
                    child = used | bit
                    children[child] = children.get(child, 0) + multiplicity * subtotal
        counts = children
    return counts.get((1 << len(board)) - 1, 0)


def delete(core, label):
    row, col, _ = label
    board = [line.copy() for line in core]
    board[row][col] -= 1
    return board


def expand(core, marks):
    order = len(core)
    expanded = [row + [0] * len(marks) for row in core]
    expanded.extend([0] * (order + len(marks)) for _ in marks)
    for port, (row, col, _) in enumerate(marks, order):
        expanded[row][col] -= 1
        expanded[row][port] += 1
        expanded[port][col] += 1
        expanded[port][port] += 2
    return expanded


def main():
    random = Random(1)
    for _ in range(600):
        order = random.randint(3, 6)
        core = random_core(order, random)
        labels = [(row, col, i) for row, values in enumerate(core)
                  for col, count in enumerate(values) for i in range(count)]
        k = random.randint(1, 4)
        marks = set(random.sample(labels, k))
        matching_edges = [set(match) for match in labeled_matchings(labels, order)]
        expanded = board_permanent(expand(core, sorted(marks)))
        expected = sum(2 ** len(marks - match) for match in matching_edges)
        avoided = sum(board_permanent(delete(core, label)) for label in marks)
        assert expanded == expected
        assert expanded >= 2 * avoided
        if k == 2:
            both = sum(marks <= match for match in matching_edges)
            assert expanded == 2 * avoided + both
    print("600 labeled matching controls passed")


if __name__ == "__main__":
    main()
