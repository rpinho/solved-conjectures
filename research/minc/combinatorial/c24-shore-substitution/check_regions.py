"""Recover binary replacement profiles from capped cubic graphs and certify the exterior-weight regions."""
from fractions import Fraction
from itertools import permutations
from math import gcd
from pathlib import Path
import argparse


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def clip(rays, normal):
    output = []
    for left, right in zip(rays, rays[1:] + rays[:1]):
        a, b = dot(left, normal), dot(right, normal)
        if a >= 0:
            output.append(left)
        if a * b < 0:
            ray = tuple(abs(b) * x + abs(a) * y for x, y in zip(left, right))
            divisor = gcd(*ray)
            output.append(tuple(x // divisor for x in ray))
    return list(dict.fromkeys(output))


def region(source, options):
    rays = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for option in options:
        normal = tuple(q - s for q, s in zip(option, source))
        rays = clip(rays, normal)
        if not rays:
            break
    return rays


def load(root, order):
    with (root / f"cap-{order}.txt").open() as contents:
        for line in contents:
            a, b, c, cap = map(int, line.split())
            yield (a, b, c), bool(cap)


def ordered(profiles):
    return {order for profile in profiles for order in permutations(profile)}


def dominated(profile, options, strict):
    a, b, c = profile
    for x, y, z in options:
        if x > a:
            return False
        if y <= b and z <= c and (not strict or (x, y, z) != profile):
            return True
    return False


def frontier(profiles):
    minima = []
    for profile in sorted(profiles):
        if not dominated(profile, minima, strict=False):
            minima.append(profile)
    return minima


def balanced_multiplier(extra_columns):
    if extra_columns % 2 == 0:
        return 2**(extra_columns // 2)
    return 3 * 2**((extra_columns - 3) // 2)


def check(root, maximum, inflated_from):
    old_options = {}
    marked_pairs = set()
    for columns in range(3, maximum + 2):
        square = list(load(root, columns))
        old = {(a, 2*b, 2*c) for a, b, c in ordered(p for p, is_cap in square if is_cap)}
        replacement_order = columns + 1
        inflated = inflated_from is not None and columns - 1 >= inflated_from
        if inflated:
            binary = set()
            for order, earlier_options in old_options.items():
                extra = replacement_order - order
                if extra >= 2:
                    h = balanced_multiplier(extra)
                    binary.update((h*a, h*b, h*c) for a, b, c in earlier_options)
        else:
            marked_pairs = {(y, x + y) for x, y in marked_pairs}
            marked_pairs |= {(entry, sum(p) - entry) for p, _ in square for entry in p}
            capped_next = {p for p, _ in load(root, replacement_order)}
            binary = ordered(capped_next | {(x, y, y) for x, y in marked_pairs} |
                             {(sum(p),)*3 for p, _ in square})
        options = frontier(binary)
        old_options[replacement_order] = options
        pending = [u for u in sorted(old) if not dominated(u, options, strict=True)]
        regions = []
        for u in pending:
            rays = region(u, options)
            if not rays or not all(map(sum, zip(*rays))):
                continue
            regions.append((u, rays, u in options))
        bad = [(u, rays) for u, rays, _ in regions
               if 2*u[0] >= u[1]+u[2] or any(dot(ray, (1, -1, -1)) < 0 for ray in rays)]
        ties = sum(is_tie for _, _, is_tie in regions)
        kind = "realizable inflated" if inflated else "all"
        print(f"{columns-1} columns: {len(old)} ordered source profiles, {len(binary)} {kind} binary profiles, "
              f"{len(options)} binary minima, {len(pending)} regions to check, "
              f"{len(regions)-ties} non-tie + {ties} tie, {len(bad)} violations", flush=True)
        if columns - 1 >= 10 and not inflated:
            for u, rays, is_tie in regions:
                print(f"    {u} ties everywhere {is_tie}, rays {sorted(rays)}")
        for u, rays in bad:
            print("    VIOLATION", u, rays)
        if columns - 1 == 10:
            assert (len(regions) - ties, ties, len(bad)) == (72, 3, 0)
        if columns - 1 == 11 and not inflated:
            imbalance = min(Fraction(a - b - c, a + b + c)
                            for _, rays, _ in regions for a, b, c in rays)
            assert imbalance == Fraction(1, 3)
            print(f"11 columns: minimum normalized exterior imbalance {imbalance}.")
        assert not bad


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("maximum", type=int)
    parser.add_argument("--profiles", type=Path, default=Path(__file__).parent)
    parser.add_argument("--inflated-from", type=int)
    args = parser.parse_args()
    check(args.profiles, args.maximum, args.inflated_from)
