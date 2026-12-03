"""Replay the cubic three-edge-cut theorem using exact integer arithmetic."""

from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod

# Equal entries identify coincident rows or coincident exterior columns.
PARTITIONS = ((0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2))


def permanent(matrix):
    states = {0: 1}
    for row in matrix:
        following = defaultdict(int)
        for used, count in states.items():
            for column, weight in enumerate(row):
                bit = 1 << column
                if weight and not used & bit:
                    following[used | bit] += count * weight
        states = following
    return states.get((1 << len(matrix)) - 1, 0)


def direct_permanent(matrix):
    support = [tuple((j, a) for j, a in enumerate(row) if a) for row in matrix]

    def walk(row, unused):
        if row == len(matrix):
            return 1
        return sum(weight * walk(row + 1, unused - {j})
                   for j, weight in support[row] if j in unused)

    return walk(0, set(range(len(matrix))))


def deleting(matrix, rows=(), columns=()):
    return tuple(tuple(a for j, a in enumerate(row) if j not in columns)
                 for i, row in enumerate(matrix) if i not in rows)


def binary_matrix(row_supports, columns):
    return tuple(tuple(int(j in support) for j in range(columns))
                 for support in row_supports)


def compatible(ports, endpoints):
    return len(set(zip(ports, endpoints))) == 3


def profile_table(columns):
    cards = []
    profiles = {}
    line_options = [tuple(combinations(range(columns), k)) for k in range(4)]
    for ports in PARTITIONS:
        port_rows = max(ports) + 1
        weights = [3 - ports.count(i) for i in range(port_rows)]
        coefficients = set()
        count = 0
        for marked in product(*(line_options[k] for k in weights)):
            for other in combinations_with_replacement(line_options[3], columns + 1 - port_rows):
                rows = marked + other
                if any(sum(j in row for row in rows) != 3 for j in range(columns)):
                    continue
                matrix = binary_matrix(rows, columns)
                cofactors = tuple(deleting(matrix, (i,)) for i in range(port_rows))
                values = tuple(permanent(minor) for minor in cofactors)
                assert values == tuple(direct_permanent(minor) for minor in cofactors)
                coefficients.add(tuple(values[i] for i in ports))
                count += 1
        profiles[ports] = coefficients
        cards.append(count)
    return tuple(cards), profiles


def permuted(values):
    return set(permutations(values))


def frontier(profiles):
    return {a for a in profiles if not any(b != a and all(y <= x for x, y in zip(a, b))
                                           for b in profiles)}


def dot(coefficients, weights):
    return sum(a * b for a, b in zip(coefficients, weights))


def predict(columns, old, endpoints, weights):
    mark, a, b = weights
    if columns == 3:
        if old == (2, 8, 8):
            return (2 * (a + b) > mark) - (2 * (a + b) < mark)
        if old == (3, 6, 6):
            if mark < 2 * (a + b):
                return 1
            return -int(mark > 2 * (a + b) and endpoints[1] == endpoints[2])
    if columns == 4:
        if old == (3, 12, 12):
            return (4 * (a + b) > mark) - (4 * (a + b) < mark)
        if old == (4, 8, 8):
            return int(mark < 2 * (a + b))
    return 1


def check_profiles():
    expected_counts = {
        3: (1, 3, 3, 3, 6),
        4: (1, 24, 24, 24, 114),
        5: (22, 420, 420, 420, 2800),
    }
    frontiers = {
        4: lambda ends: {(4, 4, 4)} | {tuple(3 if i == j else 6 for i in range(3))
                                        for j in range(3)
                                        if ends[(j + 1) % 3] != ends[(j + 2) % 3]},
        5: lambda ends: permuted((4, 8, 8)) | permuted((5, 6, 6)),
    }
    tables = {}
    for columns, expected in expected_counts.items():
        counts, profiles = profile_table(columns)
        assert counts == expected
        tables[columns] = profiles
        print(f"{columns} internal columns: {counts}, total {sum(counts)}")
    p3 = tables[3]
    assert (p3[PARTITIONS[0]], p3[PARTITIONS[-1]]) == ({(6, 6, 6)}, {(3, 3, 3)})
    p4 = tables[4]
    assert p4[PARTITIONS[0]] == {(9, 9, 9)}
    assert p4[PARTITIONS[-1]] == {(4, 4, 4)} | permuted((4, 4, 5))
    for ports in PARTITIONS[1:4]:
        shared = tuple(ports.count(i) == 2 for i in ports)
        assert p3[ports] == {tuple(4 if double else 2 for double in shared)}
        assert p4[ports] == {tuple(6 if double else small for double in shared)
                             for small in (3, 4)}
    checks = 0
    signs = set()
    for columns in (3, 4):
        for endpoints in PARTITIONS:
            old = {p for ports, triples in tables[columns].items() if compatible(ports, endpoints)
                   for p in triples}
            new = {p for ports, triples in tables[columns + 1].items() if compatible(ports, endpoints)
                   for p in triples}
            minimal = frontier(new)
            assert minimal == frontiers[columns + 1](endpoints)
            for profile, a, b, c in product(old, range(1, 21), range(1, 9), range(1, 9)):
                weights = (a, b, c)
                if any(endpoints[i] == endpoints[j] and weights[i] != weights[j]
                       for i, j in combinations(range(3), 2)):
                    continue
                previous = (profile[0], 2 * profile[1], 2 * profile[2])
                gap = dot(previous, weights) - min(dot(p, weights) for p in minimal)
                observed = (gap > 0) - (gap < 0)
                assert observed == predict(columns, previous, endpoints, weights)
                checks += 1
                signs.add(observed)
    assert signs == {-1, 0, 1}
    print(f"{checks:,} exact integer boundary-weight sign comparisons")


LEFT = ((1, 2), (1, 3), (0, 2), (0, 1, 3), (0, 2, 3))
RIGHT = ((1, 5), (1, 4), (3, 5), (0, 1, 4), (0, 2, 3), (0, 2, 4), (2, 3, 5))
REPLACEMENT = ((0, 1), (2, 3), (2, 4), (0, 1, 2), (0, 3, 4), (1, 3, 4))


def join(left, right):
    """Join two row-heavy shores, transposing the second."""
    shift = len(left) - 1
    rows = [row + ((shift + i,) if i < 3 else ()) for i, row in enumerate(left)]
    rows.extend(tuple(shift + j for j, row in enumerate(right) if i in row)
                for i in range(len(right) - 1))
    return binary_matrix(rows, len(rows))


def check_margin(board):
    assert all(sum(row) == 3 for row in board)
    assert all(sum(column) == 3 for column in zip(*board))


def check_connectivity(board):
    order = len(board)
    edges = [(i, order + j) for i, row in enumerate(board) for j, a in enumerate(row) if a]
    checks = 0
    for removed in combinations(edges, 2):
        adjacency = [[] for _ in range(2 * order)]
        for a, b in edges:
            if (a, b) not in removed:
                adjacency[a].append(b)
                adjacency[b].append(a)
        reached = {0}
        queue = [0]
        for vertex in queue:
            for other in adjacency[vertex]:
                if other not in reached:
                    reached.add(other)
                    queue.append(other)
        assert len(reached) == 2 * order
        checks += 1
    return checks


def expanded(board, x, y):
    order = len(board)
    changed = [list(row) + [0] for row in board] + [[0] * (order + 1)]
    changed[x][y] = 0
    changed[x][order] = changed[order][y] = 1
    changed[order][order] = 2
    return tuple(map(tuple, changed))


def six_edge_switch(board, x, y, a, b):
    u = v = len(board) - 1
    changed = [list(row) for row in board]
    for i, j in ((a, y), (x, b), (u, v)):
        changed[i][j] -= 1
    for i, j in ((a, v), (u, b), (x, y)):
        assert changed[i][j] == 0
        changed[i][j] += 1
    return tuple(map(tuple, changed))


def splice_row(board, row):
    order = len(board)
    neighbors = tuple(j for j, weight in enumerate(board[row]) if weight)
    rows = [tuple(j for j, weight in enumerate(line) if weight) for line in board]
    rows[row] = (neighbors[0], order, order + 1)
    rows.extend((j, order, order + 1) for j in neighbors[1:])
    return binary_matrix(rows, order + 2)


def check_witness():
    old_core = join(LEFT, RIGHT)
    replacement = join(REPLACEMENT, RIGHT)
    outside = binary_matrix(RIGHT, 6)
    assert tuple(direct_permanent(deleting(outside, (i,))) for i in range(3)) == (13, 9, 9)
    left = binary_matrix(LEFT, 4)
    assert tuple(direct_permanent(deleting(left, (i,))) for i in range(3)) == (5, 4, 4)
    new = binary_matrix(REPLACEMENT, 5)
    assert tuple(direct_permanent(deleting(new, (i,))) for i in range(3)) == (5, 6, 6)
    x, y = 0, 4
    for k in range(3):
        factor = 2 ** k
        check_margin(old_core)
        deletions = check_connectivity(old_core)
        rows = tuple(i for i, row in enumerate(old_core) if i != x and row[y])
        cols = tuple(j for j, value in enumerate(old_core[x]) if j != y and value)
        assert rows == (6, 10) and cols == (1, 2)
        minors = [deleting(old_core, (x,), (y,))]
        minors.extend(deleting(old_core, (x, a), (y, b)) for a, b in product(rows, cols))
        minors.append(deleting(old_core, (x, *rows), (y, *cols)))
        assert tuple(direct_permanent(m) for m in minors) == tuple(
            value * factor for value in (65, 25, 11, 11, 25, 10)
        )
        assert all(old_core[a][b] == 0 for a, b in product(rows, cols))
        old = expanded(old_core, x, y)
        switched = [six_edge_switch(old, x, y, a, b) for a, b in product(rows, cols)]
        matrices = (old, *switched, replacement)
        values = (209, 212, 212, 212, 212, 173)
        for matrix, value in zip(matrices, values):
            check_margin(matrix)
            assert permanent(matrix) == direct_permanent(matrix) == value * factor
        print(f"order {len(old)}: {deletions} core edge-pair deletions, permanent "
              f"{209 * factor}, all six-edge competitors {212 * factor}, "
              f"binary shore replacement {173 * factor}")
        old_core = splice_row(old_core, 5)
        replacement = splice_row(replacement, 6)


def insert_open_complete_block(matrix, row, column):
    """Splice a copy of K_3,3 minus one edge into a designated edge."""
    rows, columns = len(matrix), len(matrix[0])
    expanded = [list(line) + [0, 0, 0] for line in matrix]
    expanded.extend([0] * columns + [1, 1, 1] for _ in range(3))
    assert expanded[row][column] == 1
    expanded[row][column] = 0
    expanded[row][columns] = expanded[rows][column] = 1
    expanded[rows][columns] = 0
    return tuple(map(tuple, expanded))


def check_sharpness():
    distinct = ((1, 1, 1), (1, 1, 1))
    unmarked_pair = ((1, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1))
    for exterior, endpoint_columns, initial in (
        (distinct, (0, 1, 2), (2, 2, 2)),
        (unmarked_pair, (0, 1, 1), (2, 4, 4)),
    ):
        mark_neighbors = tuple(i for i, row in enumerate(exterior) if row[0])
        for length in range(6):
            observed = tuple(permanent(deleting(exterior, columns=(j,))) for j in endpoint_columns)
            expected = (initial[0] * 16 ** length,
                        initial[1] * 8 ** length, initial[2] * 8 ** length)
            assert observed == expected
            assert all(sum(line) == 3 for line in exterior)
            assert all(sum(line) + endpoint_columns.count(j) == 3
                       for j, line in enumerate(zip(*exterior)))
            new_neighbors = []
            for i in mark_neighbors:
                new_neighbors.append(len(exterior))
                exterior = insert_open_complete_block(exterior, i, 0)
            mark_neighbors = tuple(new_neighbors)
    print("12 exact simple-exterior profiles across both boundary equality patterns")


if __name__ == "__main__":
    check_profiles()
    check_witness()
    check_sharpness()
