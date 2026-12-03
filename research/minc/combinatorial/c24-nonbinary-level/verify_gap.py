"""Exact scalar and signed-rook certificates for the first nonbinary level."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb, factorial, prod
from radius_bounds import (SCALE, derangements, horner_up, matching_bounds,
                           outer_radius, root_ceiling)


def finite_order(n, derangement):
    k = n - 1
    added = derangement[n - 2] + 2 * derangement[n - 3]
    target = Q(derangement[n] + added, k**n)
    uniform = Q(factorial(n), n**n)
    gap_target = Q(added, k**n) / uniform
    gradient = Q(derangement[n - 2], factorial(n - 2)) * Q(n, k)**k
    remainder_gradient = max(0, gradient - Q(n, k) + Q(2*n, k**2))
    beta = root_ceiling(Q(1, k))
    majorants = matching_bounds(n)
    weighted = [0, 0] + [comb(j, 2) * majorants[j] for j in range(4, n + 1)]
    loss_at_beta = horner_up(weighted, beta)
    squared_radius = outer_radius(n, target)

    for iteration in range(1, 15):
        radius = root_ceiling(squared_radius)
        loss = (2 * loss_at_beta + horner_up(weighted, radius)) / 3
        gap = Q(n, k) - remainder_gradient - 4 * loss
        if 3 * gap > gap_target * k**2:
            return iteration, 3 * gap - gap_target * k**2

        collision_cap = k**2 * (squared_radius - Q(1, k)) / 2
        if gap > 0:
            collision_cap = min(collision_cap, gap_target * k**2 / gap)
        radial = Q(n, 2*k) - horner_up([0, 0] + majorants[4:], radius)
        if radial > 0:
            bound = (target / uniform - 1 + Q(2*n, 3*k**3)) / radial
            collision_cap = min(collision_cap, (bound - Q(1, k)) * k**2 / 2)
        assert collision_cap >= 1
        collisions = collision_cap.numerator // collision_cap.denominator
        new = Q(1, k) + Q(2 * collisions, k**2)
        if collisions <= 2:
            return iteration, None
        if new >= squared_radius:
            return None
        squared_radius = new
    return None


def uniform_constants():
    b = Q(102, 125)
    assert Q(11, 4)*Q(16, 15) < 3
    assert Q(600, 599) < Q(17, 16)
    assert Q(9, 8)*Q(599, 598) < Q(113, 100)
    assert Q(51, 100) + Q(113, 59900) < Q(64, 125)
    radius = Q(2, 32)*Q(64, 125)*Q(600, 599) + Q(4, 75)/(2*(1-Q(4, 75))**2)
    assert radius < Q(1, 16)
    assert Q(256, 125*599) < Q(1, 144)
    assert Q(113, 100)+b*(1+Q(256, 125)**2) < Q(11, 2)
    assert 1+Q(11, 599) < Q(51, 50)
    final = Q(113, 100)+b*(1+Q(51, 50)**2)
    assert final < 3
    print(f"uniform order >=600: squared-radius upper bound {radius}, collision upper bound {final}")


def rook_coefficients(board):
    size = len(board)
    return [sum(prod(board[i][j] for i, j in zip(rows, columns))
                for rows in combinations(range(size), j)
                for columns in permutations(range(size), j))
            for j in range(size + 1)]


def full_permanent(complement, n):
    coefficients = rook_coefficients(complement)
    extra = n - len(complement)
    return sum((-1)**(j+t) * r * comb(extra, t) * factorial(n-j-t)
               for j, r in enumerate(coefficients) for t in range(extra+1))


def direct_permanent(complement, n):
    size = len(complement)
    return sum(prod(1 - (complement[i][j] if max(i, j) < size else int(i == j))
                    for i, j in enumerate(cols)) for cols in permutations(range(n)))


def verify_rooks():
    single = ((-1, 1, 1), (1, 0, 0), (1, 0, 0))
    paired = ((-1, 1, 1, 0), (1, -1, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0))
    assert rook_coefficients(single) == [1, 3, 4, 0]
    assert rook_coefficients(paired) == [1, 4, 8, 4, 1]
    counts = derangements(128)
    direct_checks = 0
    for n in range(3, 129):
        first = full_permanent(single, n)
        assert first == counts[n] + counts[n-2] + 2*counts[n-3]
        if n <= 8:
            assert direct_permanent(single, n) == first
            direct_checks += 1
        if n >= 4:
            second = full_permanent(paired, n)
            assert second - first == counts[n-2] + 2*counts[n-3] + 2*counts[n-4] > 0
            if n <= 8:
                assert direct_permanent(paired, n) == second
                direct_checks += 1
    print(f"251 signed-rook comparisons through order 128, including {direct_checks} direct permutation checks")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=197)
    parser.add_argument("--last", type=int, default=599)
    parser.add_argument("--explore", action="store_true")
    args = parser.parse_args()
    uniform_constants()
    verify_rooks()
    counts = derangements(args.last)
    for n in range(args.first, args.last+1):
        result = finite_order(n, counts)
        assert args.explore or result is not None, n
        margin = "DNF" if result is None else "integer radial cap" if result[1] is None else str((result[1]*10**6)//1)
        print(f"{n}: {margin}", flush=True)
