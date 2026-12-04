"""Finite lower bounds for repeat entries and cuts of cubic boards."""
from itertools import permutations, product
from math import prod


def permanent(matrix):
    return sum(
        prod(matrix[row][col] for row, col in enumerate(assignment))
        for assignment in permutations(range(len(matrix)))
    )


def one_edge_deficient_profiles(order):
    margins = (2,) + (3,) * (order - 1)
    row_options = [
        [row for row in product(range(4), repeat=order) if sum(row) == margin]
        for margin in margins
    ]
    for rows in product(*row_options):
        if tuple(map(sum, zip(*rows))) == margins:
            yield permanent(rows), permanent([row[1:] for row in rows[1:]])


def bounds(order):
    v = {1: 2, 19: 628, 20: 854}
    u = {}
    for n in range(1, order + 1):
        if n > 1:
            v[n] = max(v.get(n, 0), (4 * v[n - 1] + 2) // 3)
        u[n] = (3 * v[n] + 1) // 2
    return u, v


def main():
    order = 38
    u, v = bounds(order)
    splits = range(1, order // 2 + 1)
    for n in (20, 21, 22):
        print("unrestricted lower bound", n, u[n])
    print("order", order)
    print("unrestricted lower bound", u[order])
    print("at least one repetition", u[order - 1] + v[order - 1])
    print("triple", 3 * u[order - 1])
    print("at least two repetitions", u[order - 2] + v[order - 2] + v[order - 1])
    print("disconnected", min(u[s] * u[order - s] for s in splits))
    for s in range(2, 4):
        profiles = sorted(set(one_edge_deficient_profiles(s)))
        values = [
            min(d, c) * u[order - s] + (d - min(d, c)) * v[order - s]
            for d, c in profiles
        ]
        print("cut shore", s, "profiles", profiles, "bound", min(values))
    print("other cuts", min(v[s] * v[order - s] for s in splits if s >= 4))


if __name__ == "__main__":
    main()
