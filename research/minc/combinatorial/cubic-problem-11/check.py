"""Replay the classification of the cubic line of Minc Problem 11."""

from fractions import Fraction
from itertools import permutations
from math import factorial, isqrt, prod
from pathlib import Path
import subprocess
import sys

from circulants import permanent, representatives
from matching import verify

ROOT = Path(__file__).resolve().parent
PRIMES = (998244353, 1000000007, 1000000009)
# Cheon–Wanless, Table 1, and Lavi's Problem 11 entry for order 12.
PUBLISHED = (6, 9, 12, 17, 24, 33, 42, 60, 83, 113)
NUMERATOR, DENOMINATOR = 13813, 10000
FIRST_TAIL = 83
PERIOD = 34


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_base():
    sqrt_lower = Fraction(17320508, 10**7)
    require(sqrt_lower**2 < 3, "Bad lower bound for sqrt(3).")
    partial_l = sum(
        Fraction(1, (3*j + 1)**2) - Fraction(1, (3*j + 2)**2)
        for j in range(30)
    )
    log_base = 3 * sqrt_lower * 113 * partial_l / (4 * 355)
    exp_lower = sum(log_base**j / factorial(j) for j in range(6))
    require(exp_lower > Fraction(NUMERATOR, DENOMINATOR), "Mahler bound failed.")


def verified_blocks():
    blocks = {}
    for line in (ROOT / "blocks.txt").read_text().splitlines():
        n, expected, *rows = map(int, line.split())
        require(n not in blocks and verify(n, rows) == expected,
                f"Invalid block of order {n}.")
        blocks[n] = (expected, rows)
    require(set(blocks) == set(range(13, 36)), "Wrong block orders.")
    return blocks


def splice_controls(matrices):
    for p, q in ((3, 3), (17, 20)):
        left_value, left = matrices.get(p, (6, [7]*3))
        right_value, right = matrices.get(q, (6, [7]*3))
        left_ports = [col for col in range(p) if left[0] >> col & 1]
        right_ports = [row for row in range(q) if right[row] & 1]
        counts = []
        for pairing in permutations(left_ports):
            glued = left[1:] + [(row >> 1) << p for row in right]
            for row, col in zip(right_ports, pairing):
                glued[p - 1 + row] |= 1 << col
            counts.append(verify(p+q-1, glued))
        require(sum(counts) == 2 * left_value * right_value,
                f"Splice average failed for block orders {p} and {q}.")
        print(f"Six direct splice counts for block orders {p} and {q}: {counts}.")


def splice_bounds(blocks):
    best = dict(blocks)
    recipe = {n: (n,) for n in blocks}
    for n in range(13, FIRST_TAIL + PERIOD):
        for k, value in sorted(blocks.items()):
            smaller = n - k + 1
            if smaller in best:
                candidate = (best[smaller] * value) // 3
                if n not in best or candidate < best[n]:
                    best[n] = candidate
                    recipe[n] = recipe[smaller] + (k,)
    return best, recipe


def exact_circulant_minima(replay):
    supports = [(n, a, b) for n in range(3, FIRST_TAIL) for a, b in representatives(n)]
    request = "".join(f"{n} {a} {b}\n" for n, a, b in supports)
    response = subprocess.run([replay], input=request, text=True, check=True,
                              capture_output=True).stdout.splitlines()
    require(len(response) == len(supports), "Missing independent results.")
    require(len(set(PRIMES)) == 3 and all(
        all(prime % d for d in range(2, isqrt(prime) + 1)) for prime in PRIMES
    ), "Invalid determinant moduli.")
    require(6**82 < prod(PRIMES)**3, "The residue modulus is too small.")
    minima = {}
    for support, line in zip(supports, response):
        n, a, b = support
        checked_n, checked_a, checked_b, *residues = map(int, line.split())
        expected = permanent(n, a, b)
        require(0 <= expected and expected**3 <= 6**n, f"Invalid count bound for {support}.")
        require((checked_n, checked_a, checked_b) == support and
                residues == [expected % prime for prime in PRIMES],
                f"Determinant calculations differ for {support}.")
        if n not in minima or (expected, a, b) < minima[n]:
            minima[n] = (expected, a, b)
    print(f"Two exact determinant calculations agree on {len(supports)} supports.")
    return minima


def direct_controls(minima):
    tested = 0
    for n in range(3, 15):
        least = None
        for a in range(1, n):
            for b in range(a + 1, n):
                rows = [sum(1 << ((r + shift) % n) for shift in (0, a, b))
                        for r in range(n)]
                value = verify(n, rows)
                require(value == permanent(n, a, b), f"Direct mismatch at {(n, a, b)}.")
                least = value if least is None else min(least, value)
                tested += 1
        require(least == minima[n][0], f"Orbit coverage mismatch at order {n}.")
    print(f"Direct matching counts agree on all {tested} normalized supports through order 14.")


def main(replay):
    verify_base()
    matrices = verified_blocks()
    blocks = {n: value for n, (value, _) in matrices.items()}
    bounds, recipes = splice_bounds(blocks)
    splice_controls(matrices)
    minima = exact_circulant_minima(replay)
    direct_controls(minima)
    yes = set()
    print("order unrestricted-upper circulant-minimum minimizing-shifts recipe")
    for n, (minimum, a, b) in sorted(minima.items()):
        upper = PUBLISHED[n - 3] if n <= 12 else bounds[n]
        if upper < minimum:
            yes.add(n)
        require(upper <= minimum, f"Inconsistent comparison at order {n}.")
        recipe = ",".join(map(str, recipes[n])) if n >= 13 else "published"
        print(n, upper, minimum, f"0,{a},{b}", recipe)
    require(yes == {5, 9, 10, 11} | set(range(13, FIRST_TAIL)),
            "Unexpected finite classification.")

    require(blocks[35] * DENOMINATOR**PERIOD < 3 * NUMERATOR**PERIOD,
            "The order-35 block cannot propagate the strict comparison.")
    print("tail-order unrestricted-upper recipe")
    for n in range(FIRST_TAIL, FIRST_TAIL + PERIOD):
        require(bounds[n] * DENOMINATOR**n < NUMERATOR**n,
                f"Tail comparison failed at order {n}.")
        print(n, bounds[n], ",".join(map(str, recipes[n])))
    print("Cubic classification: 5, 9, 10, 11, and every order from 13.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 check.py /absolute/path/to/twisted")
    main(sys.argv[1])
