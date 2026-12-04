"""Exact cubic circulant permanents via determinant coefficients."""

import argparse
from functools import cache
from math import comb, gcd


@cache
def permanent(n, a, b):
    divisor = gcd(n, a, b)
    if divisor > 1:
        return permanent(n // divisor, a // divisor, b // divisor) ** divisor

    # Each term of tr((y P^a + z P^b)^k) is a multiple of
    # tr(P^(a*i + b*j)), which is n or zero.
    traces = {}
    degrees = [(0, 0)]
    for k in range(1, n + 1):
        for i in range(k + 1):
            j = k - i
            if (a * i + b * j) % n == 0:
                degrees.append((i, j))
                traces[i, j] = (-1) ** (k - 1) * n * comb(k, i)

    # Newton's identities for the coefficient of y^i z^j in det(I + yP^a + zP^b).
    coefficients = {(0, 0): 1}
    for i, j in degrees[1:]:
        numerator = sum(
            trace * coefficients.get((i - first, j - second), 0)
            for (first, second), trace in traces.items()
            if first <= i and second <= j
        )
        coefficient, remainder = divmod(numerator, i + j)
        if remainder:
            raise ValueError("Newton identity did not give an integer.")
        coefficients[i, j] = coefficient

    # De Poi et al., Theorem 2.3, applies after the gcd reduction.
    return sum(map(abs, coefficients.values()))



def representatives(n):
    """Enumerate normalized shift triples up to affine relabeling."""
    seen = set()
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    for a in range(1, n):
        for b in range(a + 1, n):
            if (a, b) in seen:
                continue
            yield a, b
            for first, second in ((a, b), (-a, b-a), (-b, a-b)):
                for unit in units:
                    seen.add(tuple(sorted((unit * first % n, unit * second % n))))


def minimum(n):
    return min((permanent(n, a, b), a, b) for a, b in representatives(n))
if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    args = parser.parse_args()
    for n in range(args.first, args.last + 1):
        value, a, b = minimum(n)
        print("circulant", n, value, 0, a, b)
