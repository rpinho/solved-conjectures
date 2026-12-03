"""Replay the concentrated-versus-spread comparison with exact integers."""

from itertools import permutations
from math import comb, isqrt, prod


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def coefficients(excesses):
    result = [1]
    for x in excesses:
        block = multiply([comb(x, j) for j in range(x + 1)],
                         [1, -x, x * (x + 1)])
        result = multiply(result, block)
    return result


def derangements(n, degree):
    values = []
    older, previous = 0, 1
    for j in range(n + 1):
        if j >= n - degree:
            values.append(previous)
        older, previous = previous, j * (previous + older)
    return values[::-1]


def evaluate(coeffs, derangement_values):
    paired = zip(coeffs, derangement_values[:len(coeffs)], strict=True)
    return sum(c * d for c, d in paired)


def concentrated(h):
    x = (isqrt(1 + 8 * h) - 1) // 2
    remainder = h - comb(x + 1, 2)
    return ([x] if x else []) + [1] * remainder


def matrix(n, excesses):
    entries = [[int(i != j) for j in range(n)] for i in range(n)]
    start = 0
    for x in excesses:
        end = start + x + 2
        entries[start][start] = x + 1
        for i in range(start + 1, end):
            entries[start][i] = entries[i][start] = 0
            entries[i][i] = 1
        start = end
    assert all(sum(line) == n - 1 for line in entries)
    assert all(sum(line) == n - 1 for line in zip(*entries))
    assert sum(comb(a, 2) for row in entries for a in row) == sum(
        comb(x + 1, 2) for x in excesses
    )
    return entries


def direct_checks():
    checks = 0
    for n in range(2, 10):
        for blocks in ([], [1], [2], [3], [1, 1], [1, 2], [1, 1, 1], [6]):
            if sum(x + 2 for x in blocks) > n:
                continue
            board = matrix(n, blocks)
            exact = sum(prod(board[i][j] for i, j in enumerate(p))
                        for p in permutations(range(n)))
            coeffs = coefficients(blocks)
            assert exact == evaluate(coeffs, derangements(n, len(coeffs) - 1))
            checks += 1
    print(f"Direct permutation sums verified {checks} planted boards through order 9.")


def gap(n, h):
    left = concentrated(h)
    right = [1] * (h + 1)
    assert sum(x + 2 for x in left) <= n and 3 * len(right) <= n
    assert sum(comb(x + 1, 2) for x in left) == h
    first, second = coefficients(left), coefficients(right)
    values = derangements(n, max(len(first), len(second)) - 1)
    difference = evaluate(second, values) - evaluate(first, values)
    return difference, values[2]


def witness_checks():
    print("n H concentrated_max_entry floor(10^6 * gap / D_(n-2))")
    cases = []
    for t in (4, 8, 12, 16, 24):
        n = t**3
        upper = t**2 if t < 12 else 4 * t**2 // 5
        cases.extend(((n, t**2 // 2, 1), (n, upper, -1)))
    cases.append((1000, 78, -1))  # Independent referee's witness.
    for n, h, sign in sorted(cases):
        difference, scale = gap(n, h)
        assert sign * difference > 0
        print(n, h, concentrated(h)[0] + 1, 10**6 * difference // scale)


if __name__ == "__main__":
    direct_checks()
    witness_checks()
