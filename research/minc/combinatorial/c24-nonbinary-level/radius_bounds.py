"""Radius routines from the checked order-195 derangement comparison."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import factorial, isqrt, prod

SCALE = 10**12


def ceiling(x):
    return -(-x.numerator // x.denominator)


def root_ceiling(x):
    square = x * SCALE**2
    root = isqrt(square.numerator // square.denominator)
    return root if root * root == square else root + 1


def partitions(total, least=2):
    if total == 0:
        yield ()
    for first in range(least, total + 1):
        for rest in partitions(total - first, first):
            yield (first,) + rest


@cache
def mass_bound(parts):
    total = sum(parts)
    bounds = [Q(1)]
    if len(parts) > 1:
        for index, size in enumerate(parts):
            if size > 2:
                other = parts[:index] + parts[index + 1:]
                bounds.append(
                    mass_bound(other)
                    * Q(size - 2, total - 2)**(size - 2)
                    * Q(total - size, total - 2)**(total - size)
                )
    return min(bounds)


def partition_constant(degree):
    weighted = []
    for parts in partitions(degree):
        numerator = factorial(degree) * prod(size - 1 for size in parts)
        denominator = prod(factorial(size) for size in parts)
        denominator *= prod(factorial(count) for count in Counter(parts).values())
        weight, remainder = divmod(numerator, denominator)
        assert remainder == 0
        weighted.append((root_ceiling(mass_bound(parts)), weight))
    remaining = sum(weight for _, weight in weighted)
    total = 0
    for bound, weight in sorted(weighted):
        remaining -= weight
        total += bound * weight * (weight + 2 * remaining)
    return Q(total, SCALE * factorial(degree))


@cache
def homogeneous_constant(degree):
    if degree == 4:
        return Q(3, 8)
    chebyshev = Q(2**(degree - 1) * root_ceiling(
        (degree + 1) * Q(degree + 1, degree)**degree), SCALE)
    return min(chebyshev, partition_constant(degree)) if degree <= 24 else chebyshev


def matching_bounds(n):
    # The tensor majorant is [z^j] exp(n*(log(1-z)+z/(1-z))).
    # Differentiating gives (1-z)^2 F'(z)=n*z*F(z).
    tensor_previous, tensor = 1, 0
    multiplier = Q(1)
    result = [0] * 4
    degree_factorial = 1
    for degree in range(2, n + 1):
        h = degree - 1
        tensor_previous, tensor = tensor, 2 * h * tensor + h * (n - h + 1) * tensor_previous
        degree_factorial *= degree
        multiplier *= Q(n, n - h)
        if degree >= 4:
            majorant = min(Q(tensor, degree_factorial * (n - 1)),
                            multiplier * homogeneous_constant(degree))
            result.append(ceiling(majorant * SCALE))
    return result


def horner_up(coefficients, radius):
    # All numbers have denominator SCALE, so each ceiling rounds outward.
    value = 0
    for coefficient in reversed(coefficients):
        value = coefficient + (value * radius + SCALE - 1) // SCALE
    return Q(value, SCALE)


def derangements(n):
    numbers = [1, 0]
    for order in range(2, n + 1):
        numbers.append((order - 1) * (numbers[-1] + numbers[-2]))
    return numbers


def outer_radius(n, target):
    k = n - 1
    uniform_column = Q(k - 1, k)**(k - 1)
    exponent_factor = Q(1, 2) + Q(1, 3 * k)
    best = SCALE
    # These selections are sufficient for the printed finite range.
    for columns in range(max(1, isqrt(2 * n) - 2), isqrt(2 * n) + 3):
        m = n - columns
        base = Q(factorial(m), m**m) * uniform_column**columns
        ratio = target / base

        def outside(squared_radius):
            variance = Q(squared_radius, SCALE) - Q(1, k)
            if variance < 0:
                return False
            x = columns * variance * exponent_factor / n
            return 1 + x + x*x/2 + x**3/6 + x**4/24 > ratio

        if not outside(best):
            continue
        low, high = 0, best
        while high - low > 1:
            middle = (high + low) // 2
            if outside(middle):
                high = middle
            else:
                low = middle
        best = high
        assert outside(best)
    assert best < SCALE
    return Q(best, SCALE)
