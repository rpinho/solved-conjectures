"""Compare direct and lifted censuses up to defect-preserving row/column permutations."""

from pathlib import Path
import sys

import pynauty


def certificates(path, order, lifted):
    for line in Path(path).read_text().splitlines():
        fields = line.split()
        if lifted and fields[0] != "board":
            continue
        value, board = fields[-2:]
        if len(board) != order * order:
            raise ValueError("Wrong board size.")
        vertices = 2 * order
        adjacency = {vertex: [] for vertex in range(vertices)}
        for i, digit in enumerate(board):
            row, col = divmod(i, order)
            for _ in range(int(digit)):
                adjacency[vertices] = [row, col + order]
                adjacency[row].append(vertices)
                adjacency[col + order].append(vertices)
                vertices += 1

        vertex_coloring = [
            {0}, set(range(1, order)),
            {order}, set(range(order + 1, 2 * order)),
            set(range(2 * order, vertices)),
        ]
        graph = pynauty.Graph(
            vertices, adjacency_dict=adjacency, vertex_coloring=vertex_coloring,
        )
        yield pynauty.certificate(graph), int(value)


n = int(sys.argv[1])
direct = set(certificates(sys.argv[2], n, lifted=False))
lifted = set(certificates(sys.argv[3], n, lifted=True))
if direct != lifted:
    raise ValueError(f"Direct-only orbits {len(direct - lifted)}, lifted-only {len(lifted - direct)}")
print(f"order {n}, matching orbit sets of size {len(direct)}")
