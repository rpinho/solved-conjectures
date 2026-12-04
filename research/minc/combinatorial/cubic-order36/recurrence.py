"""Propagate a certified deficient minimum lower bound to cubic order 36."""
import sys


start, deficient = map(int, sys.argv[1:])
for order in range(start, 36):
    cubic = (3 * deficient + 1) // 2
    print(order, deficient, cubic)
    if order == 35:
        print("order-36 double lower bound", cubic + deficient)
        print("order-36 triple lower bound", 3 * cubic)
    deficient = (4 * deficient + 2) // 3
