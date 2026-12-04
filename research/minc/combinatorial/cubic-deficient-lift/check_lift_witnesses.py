"""Check the reported lift witnesses directly with Ryser's formula."""

import sys


def permanent(rows):
    n = len(rows)
    subsets = [(0, 1)] * (1 << n)
    for mask in range(1, 1 << n):
        bit = mask & -mask
        subsets[mask] = (bit.bit_length() - 1, -subsets[mask ^ bit][1])
    products = [sign for _, sign in subsets]
    for row in rows:
        sums = [0] * (1 << n)
        for mask in range(1, 1 << n):
            sums[mask] = sums[mask & (mask - 1)] + row[subsets[mask][0]]
            products[mask] *= sums[mask]
        products[0] = 0
    return (-1) ** n * sum(products)


with open(sys.argv[1]) as source:
    records = iter(source)
    for line in records:
        fields = line.split()
        if fields[0] == "certified":
            continue
        regular = fields[0] == "cubic"
        if regular:
            order, value = map(int, fields[1:3])
        else:
            order, value = int(fields[0]), int(fields[-1])
        kind, digits = next(records).split()
        if kind != ("cubic-witness" if regular else "witness"):
            raise ValueError(f"Missing witness at order {order}.")
        if len(digits) != order * order:
            raise ValueError(f"Wrong witness dimensions at order {order}.")
        rows = [tuple(map(int, digits[i:i+order])) for i in range(0, len(digits), order)]
        margins = (3,) * order if regular else (2,) + (3,) * (order - 1)
        if tuple(map(sum, rows)) != margins or tuple(map(sum, zip(*rows))) != margins:
            raise ValueError(f"Wrong margins at order {order}.")
        if permanent(rows) != value:
            raise ValueError(f"Wrong permanent at order {order}.")
        print("cubic" if regular else "deficient", order, value, "binary" if max(digits) <= "1" else "nonbinary")
