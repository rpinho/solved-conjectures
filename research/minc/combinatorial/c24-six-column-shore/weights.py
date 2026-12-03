"""Exact boundary-weight classification using rational polygon clipping."""

from fractions import Fraction
from pathlib import Path
import re


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def polygon_for(inequalities):
    """Clip the weight simplex by the given homogeneous inequalities."""
    polygon = [tuple(Fraction(k == i) for k in range(3)) for i in range(3)]
    for difference in inequalities:
        clipped = []
        for left, right in zip(polygon, polygon[1:] + polygon[:1]):
            a, b = dot(left, difference), dot(right, difference)
            if a >= 0:
                clipped.append(left)
            if a * b < 0:
                clipped.append(tuple((a * r - b * l) / (a - b) for l, r in zip(left, right)))
        polygon = list(dict.fromkeys(clipped))
    return polygon


def gap_polygon(options, input_profile):
    return polygon_for([tuple(a - b for a, b in zip(option, input_profile))
                        for option in options])


def profiles_from_log(path):
    columns = None
    tables = {}
    for line in Path(path).read_text().splitlines():
        triples = tuple(tuple(map(int, match)) for match in
                        re.findall(r"\((\d+),(\d+),(\d+)\)", line))
        if line.startswith("columns "):
            columns = int(line.split()[1])
        elif line.startswith("  far (0,1,2):"):
            tables[columns] = (triples[1:], {})
        elif line.startswith("    ("):
            tables[columns][1][triples[0]] = tuple(map(int, line.split(":")[1].split()))
    return tables


def expected_regions():
    """Each vector is a dot-product constraint of the form d·w >= 0."""
    base_six = {
        (7, 16, 18): ((0, 1, -1), (1, -2, -3), (-1, 8, 6)),
        (7, 16, 20): ((0, 1, -3), (1, -2, -4), (-1, 8, 4)),
        (8, 14, 18): ((1, -2, -6), (-1, 3, -1)),
        (8, 14, 20): ((1, -2, -8), (-1, 3, -3)),
    }
    reversed_six = {(a, c, b): tuple((x, z, y) for x, y, z in inequalities)
                    for (a, b, c), inequalities in base_six.items()}
    return {
        6: {(5, 12, 12): ((2, -4, -3), (2, -3, -4), (-1, 4, 4))},
        7: base_six | reversed_six,
        8: {(9, 24, 24): ((1, -2, -2), (-1, 8, 8))},
        9: {
            (12, 36, 36): ((1, -4, -4), (-1, 6, 6)),
            (14, 28, 28): ((3, -5, -5), (-1, 4, 4)),
        },
    }


def evaluate(tables):
    for size, expected in expected_regions().items():
        options, candidates = tables[size]
        found = set()
        for source in candidates:
            region = gap_polygon(options, source)
            if not region:
                continue
            center = tuple(sum(coord) / len(region) for coord in zip(*region))
            if not all(center):
                continue
            assert set(region) == set(polygon_for(expected[source]))
            assert (source in options) == (size != 7)
            assert (min(dot(o, center) for o in options) > dot(source, center)) == (size == 7)
            found.add(source)
        assert found == expected.keys()
        print(f"Original columns {size-1}: {len(found)} exact positive-weight regions without strict descent")


if __name__ == "__main__":
    evaluate(profiles_from_log(Path(__file__).with_name("exact.log")))
