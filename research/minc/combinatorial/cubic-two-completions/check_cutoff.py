"""Check the cutoff algebra and verify each included exact witness."""
from fractions import Fraction
from pathlib import Path

from verify_witness import verify


def check_gaps():
    cutoff = Fraction(729, 200)
    lower_x = Fraction(14, 15)
    lower_y = Fraction(4, 3)
    split = Fraction(1, 6)
    upper_y = (cutoff - lower_x) / 2

    for y in (lower_y, cutoff - 2):
        gap = Fraction(1, 3) - (y - 2) ** 2 / 4 - 3 * (y - lower_y) ** 2
        assert gap > 0, (y, gap)

    for x, y in ((lower_x, lower_y), (cutoff - 2 * lower_y, lower_y), (lower_x, upper_y)):
        numerator = (y - split) ** 2 + split ** 2
        completion_gap = 4 * x * (Fraction(3, 2) - x - split) - numerator
        descent_gap = 4 * x * (y - x) - numerator
        assert completion_gap > 0 and descent_gap > 0, (x, y)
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
        assert expected <= cutoff * lower_bound, (order, expected, lower_bound)
        verify(witness)
        print(f"  deficient order {order - 2} >= {lower_bound}; cutoff {int(cutoff * lower_bound)}")


if __name__ == "__main__":
    main()
