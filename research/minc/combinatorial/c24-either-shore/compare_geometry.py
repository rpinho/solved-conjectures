"""Compare the referee's rational clipping with the integer-ray certificate."""

from fractions import Fraction
from pathlib import Path
import sys

from regions import difference, parse, polygon

sys.path.insert(0, str(Path(__file__).with_name("referee") / "src"))
from classify import region


def normalized(ray):
    total = sum(ray)
    return tuple(Fraction(a, total) for a in ray)


def verify():
    checked = 0
    for _, (options, candidates) in parse(Path(__file__).with_name("exact.log")).items():
        for source in candidates:
            referee, _ = region(source, options)
            exact = polygon(difference(option, source) for option in options)
            assert set(referee) == {normalized(ray) for ray in exact}
            checked += 1
    print(f"Independent Fraction clipping agrees on all {checked} candidate regions.")


if __name__ == "__main__":
    verify()
