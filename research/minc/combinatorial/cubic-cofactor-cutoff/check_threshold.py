"""Check the exact cutoffs and count the included integer witnesses."""
from fractions import Fraction
from pathlib import Path

from verify_witness import verify


def deficient_bounds(max_order):
    bounds = {1: 2, 19: 628, 20: 854}
    for order in range(2, max_order + 1):
        bounds[order] = max(bounds.get(order, 0), (4 * bounds[order - 1] + 2) // 3)
    return bounds


def main():
    minimum_gap = (
        Fraction(1, 3)
        - Fraction(2, 3) ** 2 / 4
        - 3 * Fraction(4, 15) ** 2
    )
    assert minimum_gap == Fraction(2, 225)
    directory = Path(__file__).parent
    witnesses = sorted(directory.glob("order*-binary.txt"))
    assert witnesses
    orders = [int(path.read_text().split()[0]) for path in witnesses]
    bounds = deficient_bounds(max(orders) - 2)
    for path, order in zip(witnesses, orders):
        expected = int(path.read_text().split()[1])
        seed = bounds[order - 2]
        assert 5 * expected <= 18 * seed
        verify(path)
        print(f"  deficient order {order - 2} >= {seed}; cutoff {18 * seed // 5}")


if __name__ == "__main__":
    main()
