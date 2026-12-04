"""Replay the cubic order-32 comparison from a certified order-18 bound."""

import argparse
from pathlib import Path

from witness_check import verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("v18_lower_bound", type=int)
    args = parser.parse_args()

    order, expected, *rows = map(int, args.witness.read_text().split())
    if order != 32:
        raise ValueError(f"Expected a cubic order-32 witness, got order {order}.")
    value = verify(order, rows)
    if value != expected:
        raise ValueError(f"Replayed permanent {value} differs from {expected}.")

    lower = args.v18_lower_bound
    for size in range(18, order):
        print(f"v({size}) >= {lower}")
        if size < order - 1:
            lower = (4 * lower + 2) // 3
    nonbinary_lower = (5 * lower + 1) // 2
    print(f"Binary permanent: {value}")
    print(f"Nonbinary lower bound: {nonbinary_lower}")
    print(f"Margin: {nonbinary_lower - value}")


if __name__ == "__main__":
    main()
