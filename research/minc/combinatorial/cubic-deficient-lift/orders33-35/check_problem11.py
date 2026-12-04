"""Verify explicit binary witnesses against exact cubic circulant minima."""

import argparse
from pathlib import Path

from circulants import minimum
from witness_check import verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    args = parser.parse_args()

    for line in args.witnesses.read_text().splitlines():
        order, expected, *rows = map(int, line.split())
        measured = verify(order, rows)
        circulant, first, second = minimum(order)
        if measured != expected or measured >= circulant:
            raise ValueError(f"Comparison failed at order {order}.")
        print(order, measured, circulant, first, second, circulant - measured)


if __name__ == "__main__":
    main()
