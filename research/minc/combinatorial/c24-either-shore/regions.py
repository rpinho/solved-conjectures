"""Compute exact regions of exterior weights without a strict improvement."""

from math import gcd
from pathlib import Path
import re
import sys


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def difference(left, right):
    return tuple(a - b for a, b in zip(left, right))


def polygon(inequalities):
    rays = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for inequality in inequalities:
        next_rays = []
        for left, right in zip(rays, rays[1:] + rays[:1]):
            a, b = dot(left, inequality), dot(right, inequality)
            if a >= 0:
                next_rays.append(left)
            if a * b < 0:
                ray = tuple(abs(b)*u + abs(a)*v for u, v in zip(left, right))
                divisor = gcd(*ray)
                next_rays.append(tuple(entry // divisor for entry in ray))
        rays = list(dict.fromkeys(next_rays))
    return frozenset(rays)


def parse(path):
    tables = {}
    for line in path.read_text().splitlines():
        triples = [tuple(map(int, triple))
                   for triple in re.findall(r"\((\d+),(\d+),(\d+)\)", line)]
        if line.startswith("columns "):
            n = int(line.split()[1])
        elif line.startswith("  far (0,1,2):"):
            tables[n - 1] = (triples[1:], [])
        elif line.startswith("    ("):
            tables[n - 1][1].append(triples[0])
    return tables


def minimum_region(inequalities, target):
    # Drop inequalities in one pass. If duplicates or more than three boundary
    # inequalities remain, the result still describes exactly the same region.
    kept = sorted(set(inequalities) - {(0, 0, 0)})
    for constraint in kept.copy():
        other = [candidate for candidate in kept if candidate != constraint]
        if polygon(other) == target:
            kept = other
    return kept


def claimed_regions():
    # Each inequality is a homogeneous linear form required to be nonnegative.
    nine = {
        (16, 52, 52): ((1, -6, -6), (-1, 8, 8)),
        (17, 46, 46): ((1, -2, -2), (-1, 6, 6)),
        **{(a, 80 - 2*a, 80 - 2*a): ((1, -2, -2), (-1, 2, 2))
           for a in (18, 19, 20)},
    }
    ten = {
        (21, 76, 76): ((1, -4, -4), (-3, 20, 20)),
        (22, 72, 72): ((1, -4, -4), (-1, 4, 4)),
        (24, 64, 64): ((2, -7, -7), (-1, 4, 4)),
    }
    asymmetric = {}
    for d in (62, 66, 68, 72, 76, 84):
        asymmetric[(25, 60, d)] = ((1, -3, 57 - d), (-1, 4, 64 - d))
    for d in (58, 60, 62, 64, 68, 70, 72, 74, 76, 80):
        asymmetric[(26, 56, d)] = ((5, -10, 46 - d), (-2, 8, 64 - d), (0, 1, 57 - d))
    for d in range(58, 77, 2):
        asymmetric[(27, 54, d)] = ((4, -8, 46 - d), (-1, 3, 57 - d))
    for d in (58, 60, 62, 64, 68, 70, 72, 74, 76, 80):
        asymmetric[(28, 52, d)] = ((3, -6, 46 - d), (-2, 5, 57 - d))
    ten.update(asymmetric)
    ten.update({(u, w, v): tuple((a, c, b) for a, b, c in constraints)
                for (u, v, w), constraints in asymmetric.items()})
    return {9: nine, 10: ten}


def compare(tables):
    expected_tallies = [(0, 0), (0, 1), (0, 1), (0, 1), (0, 1),
                        (8, 0), (0, 1), (0, 2), (0, 5), (72, 3)]
    assert tuple(tables) == tuple(range(1, 11))
    expected = claimed_regions()
    for p, (options, source_candidates) in tables.items():
        found = set()
        tally = [0, 0]
        for source in source_candidates:
            inequalities = [difference(option, source) for option in options]
            region = polygon(inequalities)
            interior_ray = tuple(map(sum, zip(*region)))
            if not region or not all(interior_ray):
                continue
            tie_everywhere = source in options
            # A coordinatewise improvement excluded all the discarded profiles.
            # The inequalities recover the entire region for each remaining profile.
            assert source[0] * 2 < source[1] + source[2]
            assert min(dot((1, -1, -1), ray) for ray in region) >= 0
            tally[int(tie_everywhere)] += 1
            found.add(source)
            if p >= 9:
                assert polygon(expected[p][source]) == region
                constraints = minimum_region(inequalities, region)
                assert polygon(constraints) == region
                print(f"{p} columns {source}: {constraints}; rays {sorted(region)}; tie {tie_everywhere}")
        if p in expected:
            assert found == expected[p].keys()
        assert tuple(tally) == expected_tallies[p - 1]
        print(f"{p} columns: {sum(tally)} no-strict regions, {tally[1]} coordinatewise ties")


if __name__ == "__main__":
    compare(parse(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("exact.log")))
