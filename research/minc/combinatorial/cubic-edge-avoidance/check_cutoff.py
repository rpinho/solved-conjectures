"""Check the scalar certificate and verify the binary witnesses."""

from fractions import Fraction
from pathlib import Path

from verify_witness import verify


def check_gaps():
    cutoff = Fraction(122, 33)
    lower_x = Fraction(14, 15)
    lower_y = Fraction(4, 3)
    upper_y = (cutoff - lower_x) / 2
    assert cutoff < Fraction(23, 6)
    assert Fraction(1) - (cutoff - 2) / 4 >= Fraction(2, 5)
    assert cutoff - 2 < 2
    assert Fraction(1, 3) - Fraction(1, 9) - Fraction(16, 75) == Fraction(2, 225)
    assert 44 * 65 > 40**2

    vertices = ((lower_x, lower_y), (cutoff - 2 * lower_y, lower_y), (lower_x, upper_y))
    gaps = (Fraction(256, 2025), Fraction(0), Fraction(12736, 245025))
    for (x, y), expected in zip(vertices, gaps, strict=True):
        split = Fraction(2, 3) * (2 + x - 2 * y)
        assert 0 <= split <= y / 2 and y < Fraction(3, 2) * x
        gap = 4 * x * (y - x) - (y - split) ** 2 - split**2
        assert gap == expected and (gap > 0 or x + 2 * y == cutoff)
    x, y = vertices[1]
    z, t = Fraction(8, 33), Fraction(10, 33)
    assert x + 2 * y == cutoff and t == y - x
    assert x + Fraction(3, 2) * z + 2 * t == 2
    assert 4 * x * t == (y - z) ** 2 + z**2
    return cutoff


def main():
    cutoff = check_gaps()
    witnesses = sorted(Path(__file__).parent.glob("order*-binary.txt"))
    assert witnesses
    deficient_order, lower_bound = 20, 854
    for witness in witnesses:
        order, expected, *_ = map(int, witness.read_text().split())
        assert order >= deficient_order + 2
        while deficient_order < order - 2:
            lower_bound = (4 * lower_bound + 2) // 3
            deficient_order += 1
        assert expected < cutoff * lower_bound, (order, expected, lower_bound)
        verify(witness)
        limit = (cutoff.numerator * lower_bound - 1) // cutoff.denominator
        print(f"  deficient order {order - 2} >= {lower_bound}; strict cutoff through {limit}")


if __name__ == "__main__":
    main()
