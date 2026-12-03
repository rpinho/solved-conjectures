"""Check the two needed implications by eliminating an exterior weight over Q."""
from fractions import Fraction
from itertools import permutations
from pathlib import Path

from check_regions import balanced_multiplier, dominated, frontier, load, ordered


def feasible(source, options, upper_x=None):
    """Normalize exterior weights to (x,y,1-y) and eliminate y."""
    low, high = (Fraction(0), True), (upper_x, True)
    lower_y = [(0, 0, 1, True)]  # y > 0
    upper_y = [(0, 1, 1, True)]  # y < 1

    def restrict(a, b, strict):
        nonlocal low, high
        if a == 0:
            return b > 0 or (b == 0 and not strict)
        endpoint = Fraction(-b, a)
        if a > 0:
            if endpoint > low[0] or (endpoint == low[0] and strict):
                low = endpoint, strict
        elif high[0] is None or endpoint < high[0] or (endpoint == high[0] and strict):
            high = endpoint, strict
        return (high[0] is None or low[0] < high[0] or
                (low[0] == high[0] and not low[1] and not high[1]))

    for option in options:
        a, b, c = (q - u for q, u in zip(option, source))
        if b == c:
            if not restrict(a, c, False):
                return False
        elif b > c:
            lower_y.append((-a, -c, b - c, False))
        else:
            upper_y.append((a, c, c - b, False))
    for a, b, d, lower_strict in lower_y:
        for p, q, r, upper_strict in upper_y:
            if not restrict(p*d - a*r, q*d - b*r, lower_strict or upper_strict):
                return False
    return True


def run(root):
    smaller = {}
    digons = set()
    for n in range(3, 12):
        caps = {p for p, _ in load(root, n)}
        digons = {(y, x+y) for x, y in digons}
        digons.update((x, sum(p)-x) for p in caps for x in p)
        replacements = ordered({p for p, _ in load(root, n+1)} |
                               {(x, y, y) for x, y in digons} |
                               {(sum(p),)*3 for p in caps})
        smaller[n+1] = frontier(replacements)

    assert feasible((25, 60, 62), ((26, 57, 57), (24, 64, 64)))
    assert not feasible((25, 60, 62), ((26, 57, 57), (24, 64, 64)), Fraction(1))
    assert feasible((3, 3, 3), ((3, 3, 3),), Fraction(1))
    assert not feasible((3, 3, 3), ((3, 2, 3),))
    assert not feasible((3, 3, 3), ((4, 2, 2),), Fraction(1))
    assert feasible((3, 3, 3), ((4, 2, 2),))
    for n in (12, 13):
        pool = set()
        for order, profiles in smaller.items():
            extra = n + 1 - order
            if extra >= 2:
                factor = balanced_multiplier(extra)
                pool.update((a*factor, b*factor, c*factor) for a, b, c in profiles)
        options = frontier(pool)
        sources = {(a, 2*b, 2*c) for a, b, c in ordered(p for p, flag in load(root, n) if flag)}
        checked = 0
        for u in sources:
            if dominated(u, options, strict=True):
                continue
            assert not feasible(u, options, Fraction(1)), u
            if 2*u[0] >= u[1] + u[2]:
                assert not feasible(u, options), u
            checked += 1
        print(f"{n-1} columns: {checked} regions passed rational elimination.")


if __name__ == "__main__":
    run(Path(__file__).parent)
