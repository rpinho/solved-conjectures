"""Exact path-pair contraction and recurrence checks."""
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
import random

from pathlib import Path

Edge = tuple[int, int]
HERE = Path(__file__).resolve().parent


def perfect_matchings(edges: list[Edge], rows: tuple[int, ...]):
    by_row = {row: [] for row in rows}
    for label, (row, col) in enumerate(edges):
        by_row[row].append((label, col))

    def visit(index, occupied, labels):
        if index == len(rows):
            yield frozenset(labels)
            return
        for label, col in by_row[rows[index]]:
            if col not in occupied:
                yield from visit(index + 1, occupied | {col}, labels + [label])

    yield from visit(0, set(), [])


def permanent(edges: list[Edge], rows: tuple[int, ...]) -> int:
    by_row = {row: [] for row in rows}
    for row, col in edges:
        by_row[row].append(1 << col)

    @lru_cache(None)
    def count(used: int) -> int:
        index = used.bit_count()
        if index == len(rows):
            return 1
        return sum(count(used | col) for col in by_row[rows[index]] if not used & col)

    return count(0)


def shortest_path(edges: list[Edge], sources, targets):
    neighbors = {}
    for left, right in edges:
        neighbors.setdefault(left, []).append(right)
        neighbors.setdefault(right, []).append(left)
    parents = dict.fromkeys(sources)
    pending = deque(sources)
    while pending:
        vertex = pending.popleft()
        if vertex in targets:
            path = []
            while vertex is not None:
                path.append(vertex)
                vertex = parents[vertex]
            return path[::-1], neighbors
        for neighbor in neighbors[vertex]:
            if neighbor not in parents:
                parents[neighbor] = vertex
                pending.append(neighbor)
    raise AssertionError("There must be a path between opposite deficiencies")


def check(order, core, first, second, check_injection=False):
    rows = tuple(range(order))
    sources = (first[0], second[0])
    targets = (first[1], second[1])
    edges = sorted(core - {first, second})
    path, neighbors = shortest_path(edges, sources, targets)
    interior = set(path)
    assert len(path) % 2 == 0
    exterior_edges = [edge for edge in edges if interior.isdisjoint(edge)]
    translated = [[edge] for edge in exterior_edges]
    padding = {}
    for left, right in zip(path[::2], path[1::2]):
        exterior_col, = (v for v in neighbors[left] if v not in interior)
        exterior_row, = (v for v in neighbors[right] if v not in interior)
        padding[len(exterior_edges)] = (left, right)
        exterior_edges.append((exterior_row, exterior_col))
        translated.append([(left, exterior_col), (exterior_row, right)])
    kept_rows = tuple(row for row in rows if row not in interior)
    degrees = Counter(vertex for edge in exterior_edges for vertex in edge)
    for vertex in set(range(2 * order)) - interior:
        assert degrees[vertex] == (2 if vertex in sources + targets else 3)
    assert permanent(exterior_edges, kept_rows) <= permanent(edges, rows)
    if check_injection:
        literal = {frozenset(edges[label] for label in labels)
                   for labels in perfect_matchings(edges, rows)}
        images = set()
        for selection in perfect_matchings(exterior_edges, kept_rows):
            selected_edges = [edge for label in selection for edge in translated[label]]
            selected_edges.extend(edge for label, edge in padding.items() if label not in selection)
            image = frozenset(selected_edges)
            assert image in literal
            assert image not in images
            images.add(image)
        assert len(images) == permanent(exterior_edges, kept_rows)
    return len(path) - 1, len(set(exterior_edges)) < len(exterior_edges)


def exact_cases():
    census = Counter()
    parallel = 0
    for order in (3, 4, 5):
        supports = tuple(combinations(range(order, 2 * order), 3))
        for board in product(supports, repeat=order):
            if set(Counter(col for row in board for col in row).values()) != {3}:
                continue
            core = {(row, col) for row, support in enumerate(board) for col in support}
            for first, second in combinations(sorted(core), 2):
                if first[0] == second[0] or first[1] == second[1]:
                    continue
                distance, repeated = check(order, core, first, second, order <= 4)
                census[distance] += 1
                parallel += repeated

    rng = random.Random(893)
    long_paths = Counter()
    for order in (6, 8, 10, 12):
        for _ in range(30):
            core = set()
            for _ in range(3):
                columns = list(range(order, 2 * order))
                while True:
                    rng.shuffle(columns)
                    matching = set(enumerate(columns))
                    if core.isdisjoint(matching):
                        core.update(matching)
                        break
            for _ in range(8):
                first, second = rng.sample(sorted(core), 2)
                if first[0] != second[0] and first[1] != second[1]:
                    distance, _ = check(order, core, first, second, True)
                    long_paths[distance] += 1
    # A ring of K_3,3 blocks minus one edge per block. Deleting two seams
    # creates two components with an opposite-deficiency path of length seven.
    order = 12
    core = {(3 * block + r, order + 3 * block + c)
            for block in range(4) for r in range(3) for c in range(3) if (r, c) != (0, 0)}
    seams = [(3 * block, order + 3 * ((block + 1) % 4)) for block in range(4)]
    core.update(seams)
    assert check(order, core, seams[0], seams[2], True)[0] == 7
    print("Complete labeled census:", sorted(census.items()), "parallel reductions:", parallel)
    print("Random labeled injection checks:", sorted(long_paths.items()), "plus the ring control")


def applications():
    lower = {20: 854}
    for order in range(21, 64):
        lower[order] = (4 * lower[order - 1] + 2) // 3
    witnesses = {63: 456_164_843, 64: 610_772_556, 65: 817_915_312}
    for order, expected_distance in [(63, 31), (64, 27), (65, 25)]:
        witness = witnesses[order]
        assert witness < Fraction(81, 32) * 854 * Fraction(4, 3) ** (order - 20)
        # If the next odd path length were smaller, the shortened core
        # would still have order at least 20 and clear the strict cutoff.
        largest_excluded = max(2 * pairs - 1 for pairs in range(1, order - 21)
                               if 4 * lower[order - 2] + 2 * lower[order - 2 - pairs] > witness)
        assert largest_excluded + 2 == expected_distance
        print(order, witness, 4 * lower[order - 2], largest_excluded, expected_distance)
    fixture = [int(token) for token in (HERE / "order65-binary.txt").read_text().split()]
    assert fixture[:2] == [65, witnesses[65]]
    assert len(fixture) == 67


if __name__ == "__main__":
    exact_cases()
    applications()
