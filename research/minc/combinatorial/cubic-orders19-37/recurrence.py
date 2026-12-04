"""Compute the certified nonbinary bounds at cubic order 37."""
import sys


def main(deficient):
    for order in range(20, 37):
        cubic = (3 * deficient + 1) // 2
        print(order, deficient, cubic)
        if order < 36:
            deficient = (4 * deficient + 2) // 3
    print("order-37 double lower bound", cubic + deficient)
    print("order-37 triple lower bound", 3 * cubic)


if __name__ == "__main__":
    main(int(sys.argv[1]))
