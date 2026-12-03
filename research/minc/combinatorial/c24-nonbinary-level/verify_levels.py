"""Exact certificates for the first six values on the derangement line."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, prod
import argparse

from radius_bounds import derangements, horner_up, matching_bounds, outer_radius, root_ceiling

BINARY = (1, 0, 0, 0, 0, 0, 0)
ONE_DOUBLE = (1, 0, 1, 2, 0, 0, 0)
SHARED = (1, 0, 2, 4, -3, -4, 0)
DISJOINT_ONE_CROSS = (1, 0, 2, 4, 1, 0, 0)
DISJOINT_NO_CROSS = (1, 0, 2, 4, 1, 4, 4)
DISJOINT_TWO_CROSSES = (1, 0, 2, 4, 2, 0, 0)
LEVELS = (BINARY, ONE_DOUBLE, SHARED, DISJOINT_ONE_CROSS,
          DISJOINT_NO_CROSS, DISJOINT_TWO_CROSSES)


def level(coefficients, n, d):
    return sum(a * d[n-i] for i, a in enumerate(coefficients))


def signed_complement(negative, positive_cross):
    """Attach all leaves forced by the margins and pad with isolated pairs."""
    active_rows = 1 + max(i for i, j in negative)
    active_cols = 1 + max(j for i, j in negative)
    board = [[0] * 6 for _ in range(6)]
    for i, j in negative:
        board[i][j] = -1
    for i, j in positive_cross:
        board[i][j] = 1
    row_leaf, col_leaf = active_rows, active_cols
    for i in range(active_rows):
        for _ in range(1-sum(board[i][:active_cols])):
            board[i][col_leaf] = 1
            col_leaf += 1
    for j in range(active_cols):
        for _ in range(1-sum(board[i][j] for i in range(active_rows))):
            board[row_leaf][j] = 1
            row_leaf += 1
    assert row_leaf == col_leaf
    for i in range(row_leaf, 6):
        board[i][i] = 1
    assert all(sum(line) == 1 for line in board)
    assert all(sum(line) == 1 for line in zip(*board))
    return board


def configurations():
    yield [[int(i == j) for j in range(6)] for i in range(6)], BINARY
    yield signed_complement(((0, 0),), ()), ONE_DOUBLE
    yield signed_complement(((0, 0), (0, 1)), ()), SHARED
    diagonal, crosses = ((0, 0), (1, 1)), ((0, 1), (1, 0))
    for flags in product((False, True), repeat=2):
        positive = tuple(cross for cross, present in zip(crosses, flags) if present)
        yield signed_complement(diagonal, positive), (
            DISJOINT_NO_CROSS, DISJOINT_ONE_CROSS, DISJOINT_TWO_CROSSES
        )[len(positive)]


def verify_configurations():
    d = derangements(20)
    checked = 0
    for board, expected in configurations():
        rooks = [sum(prod(board[i][j] for i, j in zip(rows, cols))
                     for rows in combinations(range(6), size)
                     for cols in permutations(range(6), size))
                 for size in range(7)]
        coefficients = [sum((-1)**j * rooks[j] * comb(6-j, i-j)
                            for j in range(i+1)) for i in range(7)]
        assert tuple(coefficients) == expected, (board, coefficients)
        print(f"signed rook polynomial {rooks} -> {coefficients}")
        for n in range(6, 10):
            direct = sum(prod(1-(board[i][j] if max(i, j)<6 else int(i == j))
                              for i, j in enumerate(cols))
                         for cols in permutations(range(n)))
            assert direct == level(expected, n, d)
            checked += 1
    assert all([level(a, n, d) for a in LEVELS] ==
               sorted(set(level(a, n, d) for a in LEVELS))
               for n in range(10, 21))
    print(f"{checked} direct permutation comparisons")


def finite_order(n, d):
    k = n - 1
    target = Q(level(DISJOINT_TWO_CROSSES, n, d), k**n)
    uniform = Q(factorial(n), n**n)
    scaled_gap = (target - Q(d[n], k**n)) / uniform * k**2
    gradient = Q(d[n-2], factorial(n-2)) * Q(n, k)**k
    remainder_gradient = max(0, gradient - Q(n, k) + Q(2*n, k**2))
    beta = root_ceiling(Q(1, k))
    majorants = matching_bounds(n)
    weighted = [0, 0] + [comb(j, 2) * majorants[j] for j in range(4, n+1)]
    loss_at_beta = horner_up(weighted, beta)
    squared_radius = outer_radius(n, target)
    for iteration in range(1, 15):
        radius = root_ceiling(squared_radius)
        loss = (2 * loss_at_beta + horner_up(weighted, radius)) / 3
        gap = Q(n, k) - remainder_gradient - 4 * loss
        if 3 * gap > scaled_gap:
            return iteration, 3 * gap - scaled_gap
        radial_coefficient = Q(n, 2*k) - horner_up([0, 0] + majorants[4:], radius)
        collision_bound = k**2 * (squared_radius - Q(1, k)) / 2
        if radial_coefficient > 0:
            norm_bound = (target / uniform - 1 + Q(2*n, 3*k**3)) / radial_coefficient
            collision_bound = min(collision_bound, (norm_bound - Q(1, k)) * k**2 / 2)
        if gap > 0:
            collision_bound = min(collision_bound, scaled_gap / gap)
        if collision_bound < 3:
            return iteration, None
        new = Q(1, k) + Q(2 * (collision_bound // 1), k**2)
        if new >= squared_radius:
            break
        squared_radius = new
    return None


def verify_uniform():
    n, k, m = 600, 599, 32
    assert Q(11, 4)*Q(16, 15) < 3
    assert Q(n, k) < Q(17, 16)
    # k^2 times (n/k)^n * added / n!, using D_i <= 3 i! / 8.
    scaled_gap_bound = Q(9, 8) * (
        2 + Q(4, n-2) + Q(2, (n-2)*(n-3)))
    assert scaled_gap_bound < Q(23, 10)
    assert Q(51, 100) + Q(23, 10*k) < Q(257, 500)
    radius = Q(2*n, m*k)*Q(257, 500) + Q(n*(m-1), 2*(n-m)*(n-m+1))
    assert radius < Q(1, 16)
    assert Q(4*257, 500*k) < Q(1, 144)
    assert Q(23, 10) < 3*Q(83, 100)
    print(f"uniform squared-radius bound {radius}; scaled gap below 23/10")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=199)
    parser.add_argument("--last", type=int, default=599)
    args = parser.parse_args()
    first, last = args.first, args.last
    verify_configurations()
    verify_uniform()
    counts = derangements(last)
    misses = []
    rounds, smallest = 0, None
    for n in range(first, last+1):
        result = finite_order(n, counts)
        if result is None:
            misses.append(n)
            continue
        steps, gap = result
        rounds = max(rounds, steps)
        if gap is not None:
            smallest = gap if smallest is None else min(gap, smallest)
        print(n, steps, "integer bound" if gap is None else int(gap*10**6), flush=True)
    print(f"{last-first+1-len(misses)} finite certificates; maximum rounds {rounds}")
    print(f"Minimum positive test margin rounded down: {int(smallest*10**6) if smallest is not None else None}/1000000")
    print(f"Misses: {misses}")
    raise SystemExit(bool(misses))
