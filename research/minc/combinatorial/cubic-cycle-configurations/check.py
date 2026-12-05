from collections import Counter, deque
from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path
from random import Random

PROFILES = {
    55: ((10, 10, 10),),
    56: ((6, 6),),
    57: ((6, 6, 6),),
    58: ((6, 6, 6, 6),),
    59: ((4, 6), (4, 8, 12, 14)),
    60: ((4, 4), (4, 6, 8)),
    61: ((4, 4), (4, 6, 6)),
    62: ((4, 4), (4, 6, 6, 6)),
}


def lower_bounds(first_order, first_value, last_order):
    lower = {first_order: first_value}
    for j in range(first_order + 1, last_order + 1):
        lower[j] = (4 * lower[j - 1] + 2) // 3

    @cache
    def distance(j, r):
        adjacent = (3 * lower[j - 1] + 1) // 2
        if r == 1:
            return adjacent
        return min(adjacent, lower[j - 1] + (distance(j - 1, r - 1) + 2) // 3)

    return lower, distance


def profile_bound(j, lengths, lower, distance):
    total = (4 - len(lengths)) * lower[j - 1]
    total += sum(distance(j - 1, length // 2 - 1) for length in lengths)
    return (total + 2) // 3


def permanent(rows):
    remaining = list(rows)
    seen = 0
    counts = {0: 1}
    while remaining:
        available = repeated = 0
        for support in remaining:
            repeated |= available & support
            available |= support
        index = min(range(len(remaining)), key=lambda i: (
            (seen | remaining[i]) & available & ~(remaining[i] & ~repeated)
        ).bit_count())
        support = remaining.pop(index)
        expires = support & ~repeated
        seen |= support
        following = {}
        for used, count in counts.items():
            choices = support & ~used
            while choices:
                bit = choices & -choices
                choices ^= bit
                chosen = used | bit
                if chosen & expires == expires:
                    key = chosen & ~expires
                    following[key] = following.get(key, 0) + count
        counts = following
    return counts.get(0, 0)


def direct_permanent(board):
    counts = {0: 1}
    for row in board:
        following = Counter()
        for used, count in counts.items():
            for column, copies in enumerate(row):
                bit = 1 << column
                if copies and not used & bit:
                    following[used | bit] += copies * count
        counts = following
    return counts[(1 << len(board)) - 1]


def distances_to_column(board, goal, forbidden):
    n = len(board)
    distance = {n + goal: 0}
    queue = deque(distance)
    while queue:
        vertex = queue.popleft()
        if vertex < n:
            adjacent = (n + j for j, entry in enumerate(board[vertex])
                        if entry and j not in forbidden)
        else:
            adjacent = (i for i, row in enumerate(board) if row[vertex - n])
        for neighbor in adjacent:
            if neighbor not in distance:
                distance[neighbor] = distance[vertex] + 1
                queue.append(neighbor)
    return distance


def check_small():
    rng = Random(8524)
    cases = Counter()
    profile_count = 0
    lower, distance = lower_bounds(1, 2, 10)
    for n in range(4, 11):
        for _ in range(400):
            board = [[0] * n for _ in range(n)]
            for _ in range(3):
                for i, j in enumerate(rng.sample(range(n), n)):
                    board[i][j] += 1
            s, t = rng.choice([(i, j) for i in range(n) for j in range(n) if board[i][j]])
            board[s][t] -= 1
            ports = [j for j, entry in enumerate(board[s]) if entry]
            if len(ports) != 2 or t in ports:
                continue
            a, b = ports
            suffix = distances_to_column(board, t, ports)
            other_columns = [j for j in range(n) if j not in ports]
            merged = [[row[a] + row[b], *(row[j] for j in other_columns)]
                      for i, row in enumerate(board) if i != s]
            value = direct_permanent(board)
            assert value == direct_permanent(merged)
            child_total = 0
            lengths = []
            for i, row in enumerate(board):
                if i == s:
                    continue
                child_row = i - (i > s)
                for j in ports:
                    for _ in range(row[j]):
                        child = [r.copy() for r in merged]
                        child[child_row][0] -= 1
                        child_value = direct_permanent(child)
                        child_total += child_value
                        assert child_value >= lower[n - 1]
                        if i not in suffix:
                            continue
                        child_distance = distances_to_column(child, 1 + other_columns.index(t), ())
                        assert child_distance[child_row] <= suffix[i]
                        length = suffix[i] + 3
                        if n - 1 - (length // 2 - 1) >= 1:
                            lengths.append(length)
            assert child_total == 3 * value
            assert len(lengths) in (1, 4)
            for k in range(1, len(lengths) + 1):
                for profile in combinations(lengths, k):
                    assert value >= profile_bound(n, profile, lower, distance)
                    profile_count += 1
            cases[len(lengths)] += 1
    assert set(cases) == {1, 4}
    print("Exact deficient boards by number of covered labels", sorted(cases.items()))
    print("Exact path profiles", profile_count)


def check_witnesses():
    lower, distance = lower_bounds(20, 854, 62)
    rho_lower = Fraction(849, 1000)
    assert 0 < 9 * rho_lower - 5 and (9 * rho_lower - 5) ** 2 < 7
    data = Path(__file__).with_name("witnesses.txt").read_text()
    assert len(data.splitlines()) == len(PROFILES)
    for expected, line in zip(PROFILES, data.splitlines()):
        n, value, *rows = map(int, line.split())
        assert n == expected and len(rows) == n
        assert all(row >> n == 0 and row.bit_count() == 3 for row in rows)
        assert all(sum(row >> j & 1 for row in rows) == 3 for j in range(n))
        assert permanent(rows) == value
        for lengths in PROFILES[n]:
            c = profile_bound(n - 1, lengths, lower, distance)
            bound = min(4 * lower[n - 2], (2 + rho_lower) * c)
            assert value < bound
            print(n, lengths, value, int(bound))


if __name__ == "__main__":
    check_small()
    check_witnesses()
