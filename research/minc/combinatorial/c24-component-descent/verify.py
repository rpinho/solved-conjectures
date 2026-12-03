"""Exact matching counts for the component switch on Minc's derangement line."""

from collections import Counter
from functools import cache
from itertools import permutations
from math import prod
from random import Random


def transpose(board):
    return tuple(zip(*board))


def star(excesses):
    """The signed component with one active row and the stated excesses."""
    size = 1 + len(excesses) + sum(excesses)
    block = [[0] * size for _ in range(size)]
    for column, excess in enumerate(excesses):
        block[0][column] = -excess
    for column in range(len(excesses), size):
        block[0][column] = 1
    row = 1
    for column, excess in enumerate(excesses):
        for _ in range(excess + 1):
            block[row][column] = 1
            row += 1
    assert row == size
    return tuple(map(tuple, block))


def join_signed(blocks):
    size = sum(map(len, blocks))
    result = [[1] * size for _ in range(size)]
    start = 0
    for block in blocks:
        for index, row in enumerate(block, start):
            result[index][start:start + len(block)] = [1 - value for value in row]
        start += len(block)
    return tuple(map(tuple, result))


@cache
def matching_counts(board):
    size = len(board)
    states = [0] * (1 << size)
    states[0] = 1
    for row in board:
        new = states.copy()
        for used, count in enumerate(states):
            if count:
                for column, value in enumerate(row):
                    bit = 1 << column
                    if value and not used & bit:
                        new[used | bit] += count * value
        states = new
    totals = [0] * (size + 1)
    for used, count in enumerate(states):
        totals[used.bit_count()] += count
    return tuple(totals)


def submatrix(board, rows, columns):
    return tuple(tuple(board[row][column] for column in columns) for row in rows)


def excess(board):
    return sum(max(0, value - 1) for row in board for value in row)


def check_margin(board):
    assert all(sum(line) == len(board) - 1 for line in (*board, *transpose(board)))
    assert all(value >= 0 for row in board for value in row)


def check_switch(board, start, component_size):
    """Check a row-oriented component against direct matching counts."""
    size = len(board)
    component = range(start, start + component_size)
    i = start
    j = max(component, key=lambda column: board[i][column])
    r = next(row for row in component if board[row][j] == 0)
    c = next(column for column in component if board[i][column] == 0)
    multiplicity = board[i][j]
    assert multiplicity >= 2 and board[r][c] == 1
    changed = [list(row) for row in board]
    for row, column, delta in ((i, j, -1), (i, c, 1), (r, j, 1), (r, c, -1)):
        changed[row][column] += delta
    changed = tuple(map(tuple, changed))
    check_margin(changed)
    assert excess(changed) == excess(board) - 1

    rows = [row for row in range(size) if row not in (i, r)]
    columns = [column for column in range(size) if column not in (j, c)]
    residual = matching_counts(submatrix(board, rows, columns))
    signed_terms = [0] * (size - 1)
    injections = 0
    for a in rows:
        v = board[a][j] - board[a][c]
        if not v:
            continue
        for b in columns:
            u = board[i][b] - board[r][b]
            if not u:
                continue
            cofactor = matching_counts(submatrix(board, [row for row in rows if row != a],
                                                [column for column in columns if column != b]))
            if u > 0:
                local_choices = sum(board[row][b] > 0 for row in rows if row in component)
                for degree, count in enumerate(cofactor, 1):
                    assert residual[degree] >= local_choices * count
                    injections += 1
            for degree, count in enumerate(cofactor, 1):
                signed_terms[degree] += u * v * count

    before, after = matching_counts(board), matching_counts(changed)
    assert before[:2] == after[:2]
    ties = 0
    for degree in range(2, size + 1):
        difference = before[degree] - after[degree]
        formula = (multiplicity - 1) * residual[degree - 2] + signed_terms[degree - 2]
        assert difference == formula
        if difference == 0:
            assert (size, degree, excess(board), before[degree]) == (5, 5, 2, 48)
            assert sum(value == 2 for value in board[i]) == 2
            ties += 1
        else:
            assert difference > 0
    return ties, injections


def partitions(total, maximum):
    if total == 0:
        yield ()
    for first in range(min(total, maximum), 0, -1):
        for tail in partitions(total - first, first):
            yield (first, *tail)


def component_options(maximum_order):
    yield ((1,),)
    for total in range(1, maximum_order - 1):
        for parts in partitions(total, total):
            if 1 + len(parts) + total <= maximum_order:
                block = star(parts)
                yield block
                if len(parts) > 1:
                    yield transpose(block)


def assemblies(remaining, blocks, start=0):
    if remaining == 0:
        yield ()
    for index in range(start, len(blocks)):
        block = blocks[index]
        if len(block) <= remaining:
            for tail in assemblies(remaining - len(block), blocks, index):
                yield (block, *tail)


def direct_permanent(board):
    return sum(prod(board[row][column] for row, column in enumerate(order))
               for order in permutations(range(len(board))))


def derangements(maximum_order):
    result = [1, 0]
    for size in range(2, maximum_order + 1):
        result.append((size - 1) * (result[-1] + result[-2]))
    return result


def check_assemblies(maximum_order):
    options = list(component_options(maximum_order))
    d = derangements(maximum_order)
    counts = Counter()
    for size in range(3, maximum_order + 1):
        binary = matching_counts(join_signed((((1,),),) * size))
        one_double = matching_counts(join_signed((star((1,)),) + (((1,),),) * (size - 3)))
        assert binary[-1] == d[size]
        assert one_double[-1] == d[size] + d[size - 2] + 2 * d[size - 3]
        orders = Counter()
        for blocks in assemblies(size, options):
            board = join_signed(blocks)
            check_margin(board)
            matching = matching_counts(board)
            if size <= 7:
                assert direct_permanent(board) == matching[-1]
                counts["direct sums"] += 1
            if excess(board):
                assert all(a > b for a, b in zip(matching[2:], binary[2:]))
                expected_tie_orbit = size == 5 and len(blocks) == 1 and excess(board) == 2
                if expected_tie_orbit:
                    expected_tie_orbit = blocks[0] in (star((1, 1)), transpose(star((1, 1))))
                if excess(board) == 1:
                    assert matching == one_double
                elif expected_tie_orbit:
                    assert matching[-1] == one_double[-1]
                    assert all(a > b for a, b in zip(matching[2:-1], one_double[2:-1]))
                else:
                    assert all(a > b for a, b in zip(matching[2:], one_double[2:]))
            start = 0
            for block in blocks:
                if len(block) > 1:
                    active_rows = sum(any(value < 0 for value in row) for row in block)
                    oriented = board if active_rows == 1 else transpose(board)
                    ties, injections = check_switch(oriented, start, len(block))
                    counts["ties"] += ties
                    counts["injection comparisons"] += injections
                    orders["switches"] += 1
                start += len(block)
            orders["orbits"] += 1
        print(f"order {size:2}: {orders['orbits']:4} orbits, {orders['switches']:4} switches")
        counts.update(orders)
    assert counts["ties"] == 2
    return counts


def check_mixed_components():
    random = Random(24)
    count = 0
    for star_size, excesses in ((3, (1,)), (5, (1, 1)), (7, (2, 2)), (7, (3, 1))):
        for outside_size in range(1, 7):
            for _ in range(5):
                outside = [[1] * outside_size for _ in range(outside_size)]
                for _ in range(outside_size - 1):
                    columns = random.sample(range(outside_size), outside_size)
                    for row, column in enumerate(columns):
                        outside[row][column] -= 1
                board = join_signed((star(excesses), tuple(map(tuple, outside))))
                check_margin(board)
                ties, _ = check_switch(board, 0, star_size)
                assert not ties
                count += 1
    return count


if __name__ == "__main__":
    print(dict(check_assemblies(12)))
    print(f"{check_mixed_components()} additional switches with arbitrary outside boards")
