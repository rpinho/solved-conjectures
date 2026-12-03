"""Exact checks for the port-edge splice and its permanent comparison."""
from functools import lru_cache
from itertools import permutations, product as cartesian_product
from math import prod


def permanent(matrix):
    n = len(matrix)
    assert all(len(row) == n for row in matrix)
    rows = [tuple((1 << j, a) for j, a in enumerate(row) if a) for row in matrix]

    @lru_cache(None)
    def count(used):
        i = used.bit_count()
        if i == n:
            return 1
        return sum(a * count(used | bit) for bit, a in rows[i] if not used & bit)

    return count(0)


def minor(matrix, u, v):
    return [row[:v] + row[v+1:] for i, row in enumerate(matrix) if i != u]


def profile(shore):
    rows, ports = shore
    assert len(rows) == len(rows[0]) + 1
    assert all(sum(row) + ports.count(i) == 3 for i, row in enumerate(rows))
    assert all(sum(column) == 3 for column in zip(*rows))
    return [permanent([row for j, row in enumerate(rows) if j != i]) for i in ports]


def cap_removed(matrix, cap):
    ports = tuple(i for i, row in enumerate(matrix) if row[cap])
    assert len(ports) == 3
    return [row[:cap] + row[cap+1:] for row in matrix], ports


def splice(shore, port, fragment, edge):
    rows, ports = shore
    u, v = edge
    n = len(fragment)
    assert fragment[u][v] == 1
    inserted = [row[:] for row in fragment]
    inserted[u][v] = 0
    output = [row + [0]*n for row in rows]
    output[ports[port]][len(rows[0])+v] = 1
    output.extend([0]*len(rows[0]) + row for row in inserted)
    new_ports = list(ports)
    new_ports[port] = len(rows) + u
    return output, tuple(new_ports)


def combine(left, right, subdivide):
    left_rows, left_ports = left
    right_rows, right_ports = right
    lrow, lcol = len(left_rows), len(left_rows[0])
    rrow, rcol = len(right_rows[0]), len(right_rows)
    n = lrow + rrow + subdivide
    assert n == lcol + rcol + subdivide
    matrix = [row + [0]*(rcol+subdivide) for row in left_rows]
    matrix.extend([0]*lcol + list(row) + [0]*subdivide for row in zip(*right_rows))
    if subdivide:
        matrix.append([0]*n)
        matrix[-1][-1] = 2
    for i, (u, v) in enumerate(zip(left_ports, right_ports)):
        if subdivide and i == 0:
            matrix[u][-1] = matrix[-1][lcol+v] = 1
        else:
            matrix[u][lcol+v] += 1
    assert all(sum(row) == 3 for row in matrix)
    assert all(sum(col) == 3 for col in zip(*matrix))
    assert sum(a == 2 for row in matrix for a in row) == subdivide
    return matrix


def inflate(shore, sequence):
    factors = [1, 1, 1]
    for port, fragment, edge in sequence:
        x = permanent(minor(fragment, *edge))
        y = permanent(fragment) - x
        before = profile(shore)
        shore = splice(shore, port, fragment, edge)
        scale = [x if j == port else y for j in range(3)]
        assert profile(shore) == [s*h for s, h in zip(before, scale)]
        factors = [a*b for a, b in zip(factors, scale)]
    return shore, factors


def example(left_sequence, right_sequence):
    k33 = [[1]*3 for _ in range(3)]
    cube = [[int(i != j) for j in range(4)] for i in range(4)]
    source = cap_removed(k33, 0)
    repeated = ([[1, 1, 0], [1, 1, 1], [1, 1, 1], [0, 0, 1]], (0, 3, 3))
    assert profile(repeated) == [2, 4, 4]
    left, first = inflate(source, left_sequence)
    right, second = inflate(source, right_sequence)
    lift_cube, other_first = inflate(cap_removed(cube, 0), left_sequence)
    lift_repeated, _ = inflate(repeated, left_sequence)
    assert other_first == first
    q_cube = combine(lift_cube, right, False)
    q_repeated = combine(lift_repeated, right, False)
    subdivided = combine(left, right, True)
    dot_factors = [a*b for a, b in zip(first, second)]
    assert dot_factors[0] <= min(dot_factors[1:])
    old, tie, new = map(permanent, (subdivided, q_repeated, q_cube))
    f0, f1, f2 = dot_factors
    assert old == tie == 4*f0 + 8*(f1+f2)
    assert new == 6*(f0+f1+f2) < old
    if len(subdivided) == 6:
        direct = sum(prod(row[j] for row, j in zip(subdivided, p))
                     for p in permutations(range(6)))
        assert direct == old
    return len(subdivided), tuple(dot_factors), old, new


if __name__ == '__main__':
    k33 = [[1]*3 for _ in range(3)]
    print('order, coordinate multipliers, expanded permanent, binary permanent')
    for repetitions in range(5):
        sequence = [(0, k33, (0, 0))]*repetitions
        print(*example(sequence, sequence))
    print(*example([(1, k33, (0, 0))], [(2, k33, (0, 0)), (0, k33, (0, 0))]))
    masks = (11, 261, 321, 146, 146, 100, 292, 152, 104)
    unequal = [[(mask >> i) & 1 for i in range(9)] for mask in masks]
    assert permanent(unequal) == 70
    assert permanent(minor(unequal, 0, 3)) == 36
    print(*example([(0, unequal, (0, 3))], [(0, k33, (0, 0))]))
    tests = 0
    for i, j in cartesian_product(range(3), repeat=2):
        steps = [(i, k33, (0, 0)), (j, k33, (0, 0))]
        for remaining in range(3):
            example(steps, [(remaining, k33, (0, 0))] + [(0, k33, (0, 0))]*3)
            tests += 1
    print(f'{tests} additional labeled splice sequences checked')
