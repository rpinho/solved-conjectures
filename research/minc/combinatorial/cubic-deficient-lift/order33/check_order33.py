"""Verify the order-33 binary witness and the propagated nonbinary lower bound."""

import argparse
from pathlib import Path

from witness_check import verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("v18_lower_bound", type=int)
    args = parser.parse_args()
    order, expected, *rows = map(int, args.witnesses.read_text().splitlines()[0].split())
    if order != 33 or verify(order, rows) != expected:
        raise ValueError("Invalid order-33 witness.")

    lower = args.v18_lower_bound
    for size in range(18, order):
        print(f"v({size}) >= {lower}")
        if size < order - 1:
            lower = (4 * lower + 2) // 3
    nonbinary_lower = (5 * lower + 1) // 2
    print(f"Binary permanent: {expected}")
    print(f"Nonbinary lower bound: {nonbinary_lower}")
    print(f"Margin: {nonbinary_lower - expected}")


if __name__ == "__main__":
    main()
