"""Count labeled regular matrices by histograms of residual column sums."""

import argparse
from functools import cache
from math import comb


def count_labeled(order, margin, max_entry):
    @cache
    def count(histogram):
        if histogram[0] == order:
            return 1
        next_state = list(histogram)

        def place(residual, entry, available, left):
            if not left:
                return count(tuple(next_state))
            if residual == 0:
                return 0
            if entry == 0 or available == 0:
                smaller = residual - 1
                return place(smaller, min(smaller, max_entry), histogram[smaller], left)

            total = 0
            for used in range(min(available, left // entry) + 1):
                next_state[residual] -= used
                next_state[residual - entry] += used
                following = place(residual, entry - 1, available - used, left - used * entry)
                total += comb(available, used) * following
                next_state[residual] += used
                next_state[residual - entry] -= used
            return total

        return place(margin, min(margin, max_entry), histogram[margin], margin)

    return count((0,) * margin + (order,))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("margin", type=int)
    args = parser.parse_args()
    if args.order < 1 or args.margin < 1:
        parser.error("order and margin must be positive")
    binary = count_labeled(args.order, args.margin, 1)
    total = count_labeled(args.order, args.margin, args.margin)
    print(f"n={args.order} k={args.margin} binary={binary} nonbinary={total-binary}")
