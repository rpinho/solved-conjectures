"""Apply the referee's four inverse forms from order one through order ten."""

from pathlib import Path
import sys

import pynauty
from referee_replay import build, is_V, values


def certificate(matrix):
    n = len(matrix)
    vertices = 2 * n
    adjacency = {i: [] for i in range(vertices)}
    for i, entries in enumerate(matrix):
        for j, copies in enumerate(entries):
            for _ in range(copies):
                adjacency[vertices] = [i, n + j]
                adjacency[i].append(vertices)
                adjacency[n + j].append(vertices)
                vertices += 1
    coloring = [block for block in (
        {0}, set(range(1, n)), {n}, set(range(n + 1, 2 * n)),
        set(range(2 * n, vertices)),
    ) if block]
    graph = pynauty.Graph(vertices, adjacency_dict=adjacency, vertex_coloring=coloring)
    return pynauty.certificate(graph)


def main(direct_path):
    cutoffs = [2, 3, 4, 6, 9, 13, 18, 25, 34, 46]
    boards = {certificate([[2]]): (2, [[2]])}
    for order, cutoff in enumerate(cutoffs[1:], 2):
        next_boards = {}
        for expected, matrix in boards.values():
            p, augmentations = values(matrix)
            if p != expected:
                raise ValueError("Wrong carried permanent.")
            for (kind, column), candidate in augmentations.items():
                if candidate > cutoff:
                    continue
                for child in build(matrix, kind, column):
                    if not is_V(child):
                        raise ValueError("Invalid lifted board.")
                    key = certificate(child)
                    if key in next_boards and next_boards[key][0] != candidate:
                        raise ValueError("Inconsistent duplicate count.")
                    next_boards[key] = (candidate, child)
        boards = next_boards
        print(order, cutoff, len(boards), min(value for value, _ in boards.values()), flush=True)

    direct = set()
    for line in Path(direct_path).read_text().splitlines():
        value, digits = line.split()
        matrix = [list(map(int, digits[k:k + 10])) for k in range(0, 100, 10)]
        direct.add((int(value), certificate(matrix)))
    lifted = {(value, key) for key, (value, _) in boards.items()}
    if direct != lifted:
        raise ValueError(f"Direct only {len(direct - lifted)}, lifted only {len(lifted - direct)}")
    print(f"Direct enumeration and independent lifts agree on {len(direct)} order-ten orbits.")


if __name__ == "__main__":
    main(sys.argv[1])
