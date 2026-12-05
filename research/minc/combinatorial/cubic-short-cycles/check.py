from collections import deque
from fractions import Fraction
from functools import cache
from pathlib import Path
from random import Random

HERE = Path(__file__).parent


def permanent(board):
    counts = {0: 1}
    for row in board:
        following = {}
        for mask, count in counts.items():
            for j, multiplicity in enumerate(row):
                bit = 1 << j
                if multiplicity and not mask & bit:
                    new_mask = mask | bit
                    following[new_mask] = following.get(new_mask, 0) + count * multiplicity
        counts = following
    return counts.get((1 << len(board)) - 1, 0)


def terminal_path(board):
    n = len(board)
    start = next(i for i, row in enumerate(board) if sum(row) == 2)
    finish = n + next(j for j, col in enumerate(zip(*board)) if sum(col) == 2)
    graph = [[] for _ in range(2 * n)]
    for i, row in enumerate(board):
        for j, entry in enumerate(row):
            if entry:
                graph[i].append(n + j)
                graph[n + j].append(i)
    queue = deque([(start,)])
    seen = {start}
    while queue:
        path = queue.popleft()
        if path[-1] == finish:
            return path
        for nxt in graph[path[-1]]:
            if nxt not in seen:
                seen.add(nxt)
                queue.append((*path, nxt))
    raise AssertionError("terminals must lie in the same component")


def check_board(board):
    n = len(board)
    path = terminal_path(board)
    row = path[0]
    neighbors = [i for i, entry in enumerate(board[row]) for _ in range(entry)]
    first, second = neighbors
    value = permanent(board)
    if first == second:
        minor = [[entry for j, entry in enumerate(old) if j != first]
                 for i, old in enumerate(board) if i != row]
        assert value == 2 * permanent(minor)
        return "double"
    merged = [[old[first] + old[second], *(entry for j, entry in enumerate(old)
                                           if j not in neighbors)]
              for i, old in enumerate(board) if i != row]
    assert permanent(merged) == value
    column_sum = sum(old[0] for old in merged)
    if len(path) == 2:
        assert column_sum == 3
        assert all(sum(old) == 3 for old in merged)
        assert all(sum(column) == 3 for column in zip(*merged))
        return "adjacent"
    assert column_sum == 4
    child_values = []
    marked_row = path[2] - (path[2] > row)
    for i, old in enumerate(merged):
        for _ in range(old[0]):
            child = [line.copy() for line in merged]
            child[i][0] -= 1
            assert sorted(map(sum, child)) == [2] + [3] * (n - 2)
            assert sorted(map(sum, zip(*child))) == [2] + [3] * (n - 2)
            child_values.append(permanent(child))
            if i == marked_row:
                assert len(terminal_path(child)) <= len(path) - 2
    assert merged[marked_row][0] > 0
    assert len(child_values) == 4 and sum(child_values) == 3 * value
    return "separated"



def distance_bound(lower):
    @cache
    def bound(j, r):
        adjacent = (3 * lower[j - 1] + 1) // 2
        if r == 1:
            return adjacent
        return min(adjacent, lower[j - 1] + (bound(j - 1, r - 1) + 2) // 3)

    return bound


def check_paths():
    rng = Random(8455)
    lower = {1: 2}
    for n in range(2, 10):
        lower[n] = (4 * lower[n - 1] + 2) // 3
    bound = distance_bound(lower)
    totals = {case: 0 for case in ("double", "adjacent", "separated")}
    for n in range(2, 10):
        for _ in range(250):
            board = [[0] * n for _ in range(n)]
            for _ in range(3):
                perm = rng.sample(range(n), n)
                for i, j in enumerate(perm):
                    board[i][j] += 1
            i, j = rng.choice([(i, j) for i, row in enumerate(board) for j, a in enumerate(row) if a])
            board[i][j] -= 1
            totals[check_board(board)] += 1
            pairs = len(terminal_path(board)) // 2
            if n - pairs >= 1:
                assert permanent(board) >= bound(n, pairs)
    assert min(totals.values()) > 0
    print("Deficient board checks", totals)


def check_applications():
    lower = {20: 854}
    for n in range(21, 59):
        lower[n] = (4 * lower[n - 1] + 2) // 3

    bound = distance_bound(lower)
    rho_lower = Fraction(849, 1000)
    assert 9 * rho_lower - 5 > 0
    assert (9 * rho_lower - 5) ** 2 < 7
    doubled_path = [[0, 1, 1, 1],
                    [1, 1, 1, 0],
                    [1, 1, 1, 0],
                    [1, 0, 0, 2]]
    assert permanent(doubled_path) == 10
    assert permanent([[int(i != j) for j in range(4)] for i in range(4)]) == 9
    assert 10 < min(4 * 3, (2 + rho_lower) * distance_bound({1: 2, 2: 3})(3, 2))
    for n, r in [(55, 4), (56, 2), (57, 2), (58, 2)]:
        declared_order, witness, *rows = map(int, (HERE / f"order{n}-binary.txt").read_text().split())
        assert declared_order == n and len(rows) == n
        cutoff = min(4 * lower[n - 2], (2 + rho_lower) * bound(n - 1, r))
        assert witness < cutoff
        print(n, witness, 2 * r, bound(n - 1, r), cutoff)


if __name__ == "__main__":
    check_paths()
    check_applications()
