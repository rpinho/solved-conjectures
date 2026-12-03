"""Generate exact integer capacity-pruning tables."""
from itertools import combinations_with_replacement
from math import factorial, prod
import sys

ORDER, MARGIN, TARGET = map(int, sys.argv[1:])
if not 2 <= MARGIN <= ORDER <= 9 or TARGET <= 0:
    raise ValueError("usage: bounds.py ORDER MARGIN TARGET")
PROFILE_BITS = MARGIN.bit_length()
PROFILE_MASK = (1 << PROFILE_BITS) - 1
RADIX = ORDER + 1

def profiles():
    for entries in combinations_with_replacement(range(MARGIN + 1), ORDER):
        if sum(entries) == MARGIN:
            yield entries

def weight(entries):
    # MARGIN-th power of the capacity factor, with a common denominator for a row.
    return prod((MARGIN - a)**(MARGIN - a) for a in entries)

def capacity_excludes(weights):
    product = 1
    for count, factor in enumerate(sorted(weights, reverse=True), 1):
        if count == ORDER:
            break
        product *= factor
        residual = ORDER - count
        numerator = (MARGIN**ORDER * factorial(residual))**MARGIN * product
        denominator = (TARGET * residual**residual)**MARGIN * MARGIN**(MARGIN * (ORDER - 1) * count)
        if numerator > denominator:
            return True
    return False

def encode(entries):
    return sum(1 << (PROFILE_BITS * (a - 1)) for a in entries if a)

def decode(key):
    return [a for a in range(1, MAX_ENTRY + 1) for _ in range((key >> (PROFILE_BITS * (a - 1))) & PROFILE_MASK)]

def fmt(name, data):
    print(f"static const unsigned char {name}[] = {{")
    for start in range(0, len(data), 32):
        print("    " + ", ".join(map(str, data[start:start + 32])) + ",")
    print("};")

all_profiles = sorted(profiles(), key=weight)
binary = all_profiles[0]
assert binary == (0,) * (ORDER - MARGIN) + (1,) * MARGIN
feasible = [p for p in all_profiles if not capacity_excludes([weight(p)])]
MAX_ENTRY = max(map(max, feasible))
assert len(set(map(weight, feasible))) == len(feasible)
assert feasible == sorted(feasible, key=lambda p: tuple(reversed(p)))
index = {encode(p): i + 1 for i, p in enumerate(feasible)}
stride = [RADIX**i for i in range(len(feasible))]

print(f"enum {{ ORDER = {ORDER}, PROFILE_BITS = {PROFILE_BITS}, MARGIN = {MARGIN}, TARGET = {TARGET}, MAX_ENTRY = {MAX_ENTRY} }};")
print("static const unsigned stride[] = {" + ", ".join(map(str, stride)) + "};")
for label, profile in enumerate(feasible, 1):
    print(f"/* {label}: {profile} */")

lower_class = []
for rows_left in range(ORDER + 1):
    for key in range(1 << (PROFILE_BITS * MAX_ENTRY)):
        prefix = decode(key)
        remaining = MARGIN - sum(prefix)
        if remaining < 0 or len(prefix) + rows_left > ORDER or remaining > rows_left * MAX_ENTRY:
            lower_class.append(0)
            continue
        quotient, extra = divmod(remaining, rows_left) if rows_left else (0, 0)
        balanced = prefix + [quotient] * (rows_left - extra) + [quotient + 1] * extra
        lower_class.append(index.get(encode(balanced), 0))
fmt("lower_class", lower_class)

allowed = [0] * RADIX**len(feasible)
for count in range(ORDER + 1):
    for members in combinations_with_replacement(range(len(feasible)), count):
        if not capacity_excludes([weight(feasible[i]) for i in members]):
            allowed[sum(stride[i] for i in members)] = 1
fmt("allowed", allowed)
