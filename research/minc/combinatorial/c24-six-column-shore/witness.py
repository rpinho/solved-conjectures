"""Construct and check an obstruction with a simple three-edge-connected core."""

from collections import defaultdict
from itertools import combinations
from pathlib import Path

from weights import dot, profiles_from_log


def supports(masks):
    return [tuple(j for j in range(mask.bit_length()) if mask & (1 << j)) for mask in masks]


def transpose(rows, columns):
    return [tuple(i for i, row in enumerate(rows) if j in row) for j in range(columns)]


def delete(rows, deleted_rows=(), deleted_columns=()):
    return [tuple(j - sum(c < j for c in deleted_columns) for j in row
                  if j not in deleted_columns)
            for i, row in enumerate(rows) if i not in deleted_rows]


def permanent(rows):
    """Count by used-column masks, forgetting columns at their last incidence."""
    future = [0] * (len(rows) + 1)
    for i in range(len(rows) - 1, -1, -1):
        future[i] = future[i + 1]
        for j in rows[i]:
            future[i] |= 1 << j
    if future[0] != (1 << len(rows)) - 1:
        return 0
    counts = {0: 1}
    for i, row in enumerate(rows):
        closing = future[i] ^ future[i + 1]
        following = defaultdict(int)
        for mask, value in counts.items():
            for j in row:
                bit = 1 << j
                chosen = mask | bit
                if not mask & bit and chosen & closing == closing:
                    following[chosen & future[i + 1]] += value
        counts = following
    return counts.get(0, 0)


def edge_connectivity_check(rows):
    """Exhaustively remove each pair of edges of the cubic graph."""
    order = len(rows)
    assert all(len(row) == len(set(row)) == 3 for row in rows)
    assert all(len(col) == 3 for col in transpose(rows, order))
    edges = [(i, j + order) for i, row in enumerate(rows) for j in row]
    incident = [[] for _ in range(2*order)]
    for label, (u, v) in enumerate(edges):
        incident[u].append((v, label))
        incident[v].append((u, label))
    for first, second in combinations(range(len(edges)), 2):
        reached = {0}
        queue = [0]
        for u in queue:
            for v, edge in incident[u]:
                if v not in reached and edge != first and edge != second:
                    reached.add(v)
                    queue.append(v)
        if len(queue) != 2*order:
            return False
    return True


def amplify(exterior, block, entry_cols, exit_rows, repetitions):
    """Replace the two edges into exterior column zero by paired block links."""
    rows = [list(row) for row in exterior]
    incoming = [i for i, row in enumerate(rows) if 0 in row]
    assert len(incoming) == 2
    for i in incoming:
        rows[i].remove(0)
    for _ in range(repetitions):
        offset = len(rows) + 1
        for i, j in zip(incoming, entry_cols):
            rows[i].append(offset+j)
        incoming = [len(rows) + i for i in exit_rows]
        rows.extend([offset + j for j in row] for row in block)
    for i in incoming:
        rows[i].append(0)
    return list(map(tuple, rows))


def glue(left, exterior, ports=(0, 1, 2)):
    offset = len(left) - 1
    rows = [list(row) for row in left]
    for j, i in enumerate(ports):
        rows[i].append(offset + j)
    rows.extend([offset+j for j in row] for row in exterior)
    return list(map(tuple, rows))


def expanded(left):
    return [tuple(row) + ((len(left)-1,) if i == 0 else ()) for i, row in enumerate(left)] + [
        (len(left)-1, len(left)-1)
    ]


def splice_exterior_row(exterior, row_index):
    """Substitute a K3,2 whose three rows inherit the old row's edges."""
    new_cols = (len(exterior) + 1, len(exterior) + 2)
    old_neighbors = exterior[row_index]
    assert len(old_neighbors) == 3
    replacement = [new_cols + (neighbor,) for neighbor in old_neighbors]
    return exterior[:row_index] + replacement + exterior[row_index + 1:]


def verify_witness():
    left = supports((48, 12, 10, 52, 35, 25, 7))
    right = supports((96, 80, 12, 82, 44, 41, 19, 7))
    block = supports((273, 7, 194, 56, 296, 196, 132, 259, 48))
    entry, exit = (3, 6), (6, 8)
    assert permanent(block) == 40
    assert [[permanent(delete(block, (r,), (c,))) for r in exit] for c in entry] == [
        [4, 18], [18, 4]
    ]
    original_exterior = transpose(right, 7)
    assert tuple(permanent(delete(original_exterior, (), (j,))) for j in range(3)) == (18, 13, 10)
    assert tuple(permanent(delete(left, (i,))) for i in range(3)) == (7, 8, 9)
    exterior = amplify(original_exterior, block, entry, exit, 2)
    weights = tuple(permanent(delete(exterior, (), (j,))) for j in range(3))
    assert weights == (28800, 6292, 4840)
    core = glue(left, exterior)
    assert len(core) == 32 and edge_connectivity_check(core)
    tables = profiles_from_log(Path(__file__).with_name("exact.log"))
    low = min(dot(option, weights) for option in tables[7][0])
    assert low == dot((7, 17, 17), weights) == 390844
    assert permanent(core) == 295496
    new_shore = supports((96, 16, 104, 70, 37, 25, 19, 14))
    assert tuple(permanent(delete(new_shore, (i,))) for i in (0, 1, 1)) == (7, 17, 17)
    for s in range(3):
        core = glue(left, exterior)
        assert edge_connectivity_check(core)
        old = permanent(glue(expanded(left), exterior, (7, 1, 2)))
        replacement = permanent(glue(new_shore, exterior, (0, 1, 1)))
        assert old == 389392 * 2**s < replacement == low * 2**s
        assert tuple(permanent(delete(exterior, (), (i,))) for i in range(3)) == tuple(
            w * 2**s for w in weights
        )
        print(f"Core order {len(core)} connects after all {len(core)*3*(len(core)*3-1)//2} pair deletions")
        print(f"Expanded permanent {old}. Fixed-exterior binary optimum {replacement}.")
        exterior = splice_exterior_row(exterior, 0)


if __name__ == "__main__":
    verify_witness()
