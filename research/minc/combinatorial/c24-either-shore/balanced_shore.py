"""Construct balanced cubic shores and check the opposite-side replacement."""

from collections import Counter


def add_two_columns(rows):
    """Inflate an internal column by a transposed K_{3,2}."""
    columns = len(rows) - 1
    incident = [i for i, row in enumerate(rows) if columns - 1 in row]
    assert len(incident) == 3
    result = [set(row) for row in rows]
    for i, j in zip(incident, range(columns - 1, columns + 2)):
        result[i].remove(columns - 1)
        result[i].add(j)
    return result + [set(range(columns - 1, columns + 2)) for _ in range(2)]


def balanced_shore(columns):
    if columns % 2 == 0:
        rows = [{0, 1}, {0, 1}, {0, 1}]
    else:
        rows = [{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}]
    while len(rows) - 1 < columns:
        rows = add_two_columns(rows)
    assert len(rows) == columns + 1
    assert [len(row) for row in rows] == [2]*3 + [3]*(columns - 2)
    assert Counter(j for row in rows for j in row) == dict.fromkeys(range(columns), 3)
    return rows


def permanent(rows):
    """Count by used-column masks with immediate checks for closing columns."""
    future = [0] * (len(rows) + 1)
    for i in range(len(rows) - 1, -1, -1):
        future[i] = future[i + 1] | sum(1 << j for j in set(rows[i]))
    counts = Counter({0: 1})
    for i, row in enumerate(rows):
        closing = future[i] ^ future[i + 1]
        next_counts = Counter()
        for used, count in counts.items():
            for j in row:
                bit = 1 << j
                updated = used | bit
                if used & bit == 0 and updated & closing == closing:
                    next_counts[updated & future[i + 1]] += count
        counts = next_counts
    return counts[0]


def check():
    for columns in range(2, 33):
        shore = balanced_shore(columns)
        cofactor = 2**(columns//2) if columns % 2 == 0 else 3*2**((columns - 3)//2)
        for port in range(3):
            assert permanent(shore[:port] + shore[port+1:]) == cofactor
    print("Balanced profiles verified for all 31 sizes from 2 through 32.")

    left_masks = (48, 12, 10, 52, 35, 25, 7)
    left = [tuple(j for j in range(6) if mask & (1 << j)) for mask in left_masks]
    right = balanced_shore(26)
    right_transposed = [tuple(i + 6 for i, row in enumerate(right) if j in row)
                        for j in range(26)]
    glued = [row + ((i + 6,) if i < 3 else ()) for i, row in enumerate(left)] + right_transposed
    assert len(glued) == 33
    assert permanent(glued) == 196608
    addressed_old = 7*28800 + 2*(8*6292 + 9*4840)
    assert 196608 < addressed_old == 389392
    print("Previous order-33 obstruction: replacing the opposite shore gives 196608 < 389392.")


if __name__ == "__main__":
    check()
