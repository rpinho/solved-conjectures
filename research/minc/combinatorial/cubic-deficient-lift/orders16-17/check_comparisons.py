"""Verify cubic witness permanents and integer lower bounds for nonbinary boards."""

import argparse

from witness_check import verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses")
    parser.add_argument("v17", type=int, help="proved lower bound on the order-17 deficient minimum")
    args = parser.parse_args()
    if args.v17 < 339:
        parser.error("the order-17 lower bound must be at least 339")

    lower = {17: args.v17}
    with open(args.witnesses) as source:
        for line in source:
            order, reported, *rows = map(int, line.split())
            if order < 18:
                raise ValueError("The witness order must be at least 18.")
            for n in range(max(lower) + 1, order):
                lower[n] = (4 * lower[n - 1] + 2) // 3
            value = verify(order, rows)
            if value != reported:
                raise ValueError(f"Order-{order} witness has permanent {value}, expected {reported}.")
            nonbinary_bound = (5 * lower[order - 1] + 1) // 2
            print(order, value, lower[order - 1], nonbinary_bound, value < nonbinary_bound)


if __name__ == "__main__":
    main()
