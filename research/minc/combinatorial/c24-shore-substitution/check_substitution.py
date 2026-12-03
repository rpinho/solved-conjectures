"""Exact substitution checks for the cubic three-port comparison."""
from collections import Counter
from itertools import combinations, permutations


def rows(masks):
    return [[j for j in range(len(masks)) if mask & (1 << j)] for mask in masks]


def permanent(board):
    future = [0] * (len(board) + 1)
    for i in range(len(board) - 1, -1, -1):
        future[i] = future[i + 1] | sum(1 << j for j in set(board[i]))
    counts = {0: 1}
    for i, row in enumerate(board):
        closes = future[i] ^ future[i + 1]
        next_counts = Counter()
        for mask, count in counts.items():
            for j in row:
                bit = 1 << j
                if mask & bit == 0 and (mask | bit) & closes == closes:
                    next_counts[(mask | bit) & future[i + 1]] += count
        counts = next_counts
    return counts.get(0, 0)


def direct(board):
    return sum(all(p[i] in row for i, row in enumerate(board))
               for p in permutations(range(len(board))))


def uncap(board, cap=0):
    ports = [r for r, row in enumerate(board) if cap in row]
    assert len(ports) == 3
    return ([[j - (j > cap) for j in row if j != cap] for row in board], ports)


def cofactors(board, ports):
    return tuple(permanent(board[:row] + board[row + 1:]) for row in ports)


def cubic(board):
    n = len(board)
    assert all(len(row) == 3 for row in board)
    assert Counter(j for row in board for j in row) == dict.fromkeys(range(n), 3)


def edge_connected(board):
    cubic(board)
    assert all(len(set(row)) == 3 for row in board)
    n = len(board)
    edges = [(i, n + j) for i, row in enumerate(board) for j in row]
    for excluded in combinations(edges, 2):
        neighbors = [set() for _ in range(2*n)]
        for i, j in edges:
            if (i, j) not in excluded:
                neighbors[i].add(j)
                neighbors[j].add(i)
        seen = {0}
        todo = [0]
        for i in todo:
            new = neighbors[i] - seen
            seen.update(new)
            todo.extend(new)
        assert len(seen) == 2*n


def substitute(shore, ports, vertex, fragment, terminal_rows, order):
    """Replace a row vertex and preserve the three original boundary labels."""
    old_columns = len(shore) - 1
    incidence = [(j, False) for j in shore[vertex]]
    incidence += [(i, True) for i, row in enumerate(ports) if row == vertex]
    assert len(incidence) == 3
    insertion = [[j + old_columns for j in row] for row in fragment]
    new_shore = [row[:] for row in shore]
    new_shore.pop(vertex)
    new_ports = [r - (r > vertex) for r in ports]
    for (j, external), i in zip(incidence, order):
        target = terminal_rows[i]
        if external:
            new_ports[j] = len(new_shore) + target
        else:
            insertion[target].append(j)
    return new_shore + insertion, new_ports


def cap(shore, ports):
    board = [row[:] for row in shore]
    for r in ports:
        board[r].append(len(shore) - 1)
    return board


def glue(left, left_ports, right, right_ports, expanded):
    reach = len(left) - 1
    board = [row[:] for row in left]
    n_right = len(right) - 1
    board.extend([[i + reach for i, row in enumerate(right) if j in row]
                  for j in range(n_right)])
    if expanded:
        new_column = reach + len(right)
        board[left_ports[0]].append(new_column)
        board.append([reach + right_ports[0], new_column, new_column])
    else:
        board[left_ports[0]].append(reach + right_ports[0])
    for l, r in zip(left_ports[1:], right_ports[1:]):
        board[l].append(reach + r)
    cubic(board)
    return board


def run():
    unbalanced_cap = rows((11, 13, 21, 22, 26))
    balanced_cap = rows((11, 21, 21, 14, 26))
    for board, expected in ((unbalanced_cap, (4, 5, 4)), (balanced_cap, (4, 4, 4))):
        shore, port_rows = uncap(board)
        assert cofactors(shore, port_rows) == expected
        assert tuple(direct(shore[:r] + shore[r+1:]) for r in port_rows) == expected
        edge_connected(board)
    heavier, heavier_ports = uncap(unbalanced_cap)
    balanced, balanced_ports = uncap(balanced_cap)
    base = [[0, 1] for _ in range(3)]
    binary = [[0, 1], [0, 1, 2], [0, 1, 2], [2]]
    old_ports, new_ports = [0, 1, 2], [0, 3, 3]
    assert cofactors(base, old_ports) == (2, 2, 2)
    assert cofactors(binary, new_ports) == (2, 4, 4)

    count = 0
    for vertex in range(3):
        for order in permutations(range(3)):
            source, src_ports = substitute(base, old_ports, vertex, heavier, heavier_ports, order)
            old = cofactors(source, src_ports)
            assert all(c >= 8 for c in old) and sum(old) > 24
            edge_connected(cap(source, src_ports))
            count += 1
    print(f"All {count} one-step unbalanced substitutions dominate the balanced comparator.")
    for order, expected in (((0, 1, 2), (8, 9, 9)), ((0, 2, 1), (10, 8, 8))):
        source, src_ports = substitute(base, old_ports, 0, heavier, heavier_ports, order)
        assert cofactors(source, src_ports) == expected

    source, src_ports = base, old_ports
    target, target_ports = binary, new_ports
    for step in range(1, 8):
        source, src_ports = substitute(source, src_ports, src_ports[0], heavier, heavier_ports, (0, 1, 2))
        target, target_ports = substitute(target, target_ports, target_ports[0], balanced, balanced_ports, (0, 1, 2))
        old = cofactors(source, src_ports)
        new = cofactors(target, target_ports)
        assert new == (2 * 4**step, 4 * 4**step, 4 * 4**step)
        assert all(x >= y for x, y in zip((old[0], 2*old[1], 2*old[2]), new))
        assert sum((old[0], 2*old[1], 2*old[2])) > sum(new)
        original = glue(source, src_ports, base, old_ports, expanded=True)
        replacement = glue(target, target_ports, base, old_ports, expanded=False)
        a, b = permanent(original), permanent(replacement)
        assert a == 2*old[0] + 4*(old[1] + old[2]) and b == 2*sum(new) and b < a
        print(f"Expanded order {len(original)}: {old}, binary {new}; permanent {a} > {b}.")


if __name__ == "__main__":
    run()
