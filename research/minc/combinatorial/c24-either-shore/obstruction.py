"""Check a realized ten-column obstruction and its opposite-side replacement."""

from itertools import combinations
from pathlib import Path

from balanced_shore import balanced_shore, permanent
from regions import dot, parse


def supports(masks):
    return [tuple(i for i in range(mask.bit_length()) if mask & (1 << i)) for mask in masks]


def transpose(rows, n):
    return [tuple(i for i, row in enumerate(rows) if j in row) for j in range(n)]


def amplify(seed, block, repetitions):
    rows = [list(row) for row in seed]
    incoming = [i for i, row in enumerate(rows) if 0 in row]
    for i in incoming:
        rows[i].remove(0)
    for _ in range(repetitions):
        offset = len(rows) + 1
        for i, j in zip(incoming, (3, 6)):
            rows[i].append(offset + j)
        incoming = [len(rows) + i for i in (6, 8)]
        rows.extend([offset + j for j in row] for row in block)
    for i in incoming:
        rows[i].append(0)
    return [tuple(row) for row in rows]


def glue(left, right, port_rows=(0, 1, 2), expand=False):
    offset = len(left) - 1
    rows = list(left)
    if expand:
        rows[0] += (offset,)
        rows.append((offset, offset))
        offset += 1
        port_rows = (len(rows) - 1, 1, 2)
    for port, row in enumerate(port_rows):
        rows[row] += (offset + port,)
    return rows + [tuple(offset + j for j in row) for row in right]


def verify_core(rows):
    n = len(rows)
    assert all(len(row) == len(set(row)) == 3 for row in rows)
    assert all(len(col) == 3 for col in transpose(rows, n))
    edges = [(i, j + n) for i, row in enumerate(rows) for j in row]
    adjacency = [[] for _ in range(2*n)]
    for label, (i, j) in enumerate(edges):
        adjacency[i].append((j, label))
        adjacency[j].append((i, label))
    for a, b in combinations(range(len(edges)), 2):
        seen = {0}
        queue = [0]
        for i in queue:
            for j, label in adjacency[i]:
                if label != a and label != b and j not in seen:
                    seen.add(j)
                    queue.append(j)
        assert len(seen) == 2*n
    return len(edges)*(len(edges) - 1)//2


def main():
    left = supports((768, 192, 48, 896, 524, 266, 161, 82, 69, 38, 25))
    seed = transpose(supports((96, 80, 12, 82, 44, 41, 19, 7)), 7)
    block = supports((273, 7, 194, 56, 296, 196, 132, 259, 48))
    right = amplify(seed, block, 2)
    actual = tuple(permanent(left[:i] + left[i+1:]) for i in range(3))
    transposed = transpose(right, 26)
    weights = tuple(permanent(transposed[:j] + transposed[j+1:]) for j in range(3))
    assert actual == (26, 28, 29) and weights == (28800, 6292, 4840)
    core = glue(left, right)
    checked = verify_core(core)
    full = glue(left, right, expand=True)
    assert len(full) == 37 and permanent(full) == 1381872
    options, _ = parse(Path(__file__).with_name("exact.log"))[10]
    value, profile = min((dot(q, weights), q) for q in options)
    assert (value, profile) == (1383324, (26, 57, 57))
    binary_left = supports((1536, 256, 1216, 1072, 648, 548, 262, 261, 145, 104, 67, 26))
    optimum = glue(binary_left, right, (0, 1, 1))
    assert len(optimum) == len(full) and permanent(optimum) == value
    a, b, c = weights
    assert 10*b + 12*c < 5*a and a < 4*b + 3*c and b > c
    replacement = glue(left, transpose(balanced_shore(26), 26))
    assert len(replacement) == len(full) and permanent(replacement) == 679936
    for board in (optimum, replacement):
        assert all(len(row) == len(set(row)) == 3 for row in board)
        assert all(len(col) == 3 for col in transpose(board, len(board)))
    print(f"Order-36 core survived {checked} pairs of removed edges.")
    print("Order 37: expanded permanent 1381872; left optimum 1383324; opposite replacement 679936.")


if __name__ == "__main__":
    main()
