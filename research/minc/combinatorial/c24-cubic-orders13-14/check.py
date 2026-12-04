"""Check the census totals, reduction bounds, and explicit witnesses."""
from collections import Counter
from itertools import permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def decode(graph):
    order = (ord(graph[0]) - 63) // 2
    board = [[0] * order for _ in range(order)]
    bit = 0
    for second in range(2 * order):
        for first in range(second):
            if ((ord(graph[1 + bit // 6]) - 63) >> (5 - bit % 6)) & 1:
                assert first < order <= second
                board[first][second - order] = 1
            bit += 1
    check_board(board)
    return board


def check_board(board):
    assert set(map(sum, board)) == {3}
    assert set(map(sum, zip(*board))) == {3}


def ryser(board):
    order = len(board)
    sums = [0] * order
    total = 0
    last = 0
    for step in range(1, 1 << order):
        mask = step ^ (step >> 1)
        bit = mask ^ last
        column = bit.bit_length() - 1
        sign = 1 if mask & bit else -1
        product = 1
        for row in range(order):
            sums[row] += sign * board[row][column]
            product *= sums[row]
        total += product if (order + mask.bit_count()) % 2 == 0 else -product
        last = mask
    return total


def expand(board, row, column):
    assert board[row][column] == 1
    expanded = [line + [int(index == row)] for index, line in enumerate(board)]
    expanded[row][column] -= 1
    expanded.append([int(index == column) for index in range(len(board))] + [2])
    check_board(expanded)
    return expanded


def marked_equivalent(board, first, second):
    order = len(board)
    adj = [set() for _ in range(2 * order)]
    for row, values in enumerate(board):
        for col, value in enumerate(values, order):
            if value:
                adj[row].add(col)
                adj[col].add(row)

    def extend(image, pending):
        if not pending:
            assert len(image) == len(adj)
            return True
        vertex, *rest = pending
        target = image[vertex]
        if any(image[u] not in adj[target] for u in adj[vertex] if u in image):
            return False
        unmapped = sorted(adj[vertex] - image.keys())
        unused = adj[target] - set(image.values())
        if len(unmapped) != len(unused):
            return False
        return any(extend(image | dict(zip(unmapped, assignment)), rest + unmapped)
                   for assignment in permutations(sorted(unused)))

    row, col = first
    other_row, other_col = second
    return extend({row: other_row, col + order: other_col + order}, [row, col + order])


def census(order, parts, expected):
    total = 0
    combined = set()
    binary = []
    marked = []
    for part in range(parts):
        directory = ROOT / 'profiles'
        stem = f'{order}.{part}'
        lines = (directory / f'{stem}.dp.log').read_text().splitlines()
        count, _, distinct, _ = lines.pop(0).split()
        dfs_summary = (directory / f'{stem}.dfs.log').read_text().split()
        assert (int(dfs_summary[2]), int(dfs_summary[4])) == (int(count), int(distinct))
        total += int(count)
        tuples = {
            tuple(map(int, line.split()))
            for line in (directory / f'{stem}.dp').read_text().splitlines()
        }
        assert len(tuples) == int(distinct)
        combined |= tuples
        tag, permanent, graph = lines.pop(0).split()
        assert tag == 'binary'
        binary.append((int(permanent), graph))
        assert list(map(int, (directory / f'{stem}.sonnet').read_text().split())) == [
            int(count), int(permanent), min(2 * (a + b) + c for a, b, c in tuples)
        ]
        for line in lines:
            tag, score, permanent, through, row, col, graph = line.split()
            assert tag == 'marked'
            marked.append((*map(int, (score, permanent, through, row, col)), graph))
    assert total == expected
    binary_min, binary_graph = min(binary)
    assert ryser(decode(binary_graph)) == binary_min == min(map(sum, combined))
    score_min = min(result[0] for result in marked)
    assert score_min == min(2 * (a + b) + c for a, b, c in combined)
    minimizers = [witness for witness in marked if witness[0] == score_min]
    for score, permanent, through, row, col, graph in minimizers:
        board = decode(graph)
        assert len(board) == order
        assert ryser(board) == permanent
        marked_minor = [line[:col] + line[col + 1:] for i, line in enumerate(board) if i != row]
        assert ryser(marked_minor) == through
        assert ryser(expand(board, row, col)) == score
    print(f'order {order}: {total} graphs, {len(combined)} profiles, binary minimum {binary_min}, '
          f'marked minimum {score_min}')
    print('  minimizing core permanents:', dict(sorted(Counter(
        permanent for _, permanent, *_ in minimizers
    ).items())))
    for score, permanent, through, row, col, graph in minimizers:
        print(f'  {score} = 2*{permanent}-{through}, mark ({row},{col}), graph6 {graph}')
    orbits = []
    for _, _, _, row, col, graph in minimizers:
        mark = (row, col)
        if not any(graph == other_graph and marked_equivalent(decode(graph), mark, other_mark)
                   for other_mark, other_graph in orbits):
            orbits.append((mark, graph))
    assert len(orbits) == {12: 4, 13: 1}[order]
    print(f'  {len(orbits)} marked orbits under independent row and column permutations')
    return binary_min, score_min


def main():
    binary_14_masks = [4616, 515, 3073, 2432, 1064, 4354, 9220,
                       22, 176, 12320, 644, 328, 10304, 81]
    binary_14 = [[(mask >> column) & 1 for column in range(14)] for mask in binary_14_masks]
    check_board(binary_14)
    assert ryser(binary_14) == 212
    print('order 14: explicit binary witness of permanent 212')

    avoid = [0, 2]
    for _ in range(2, 14):
        avoid.append((4 * avoid[-1] + 2) // 3)
    binary_12, marked_12 = census(12, 4, 56_349)
    binary_13, marked_13 = census(13, 6, 481_309)
    nonbinary_12 = 137
    for n, binary, nonbinary, expanded in [
        (12, binary_12, nonbinary_12, marked_12),
        (13, binary_13, marked_12, marked_13),
    ]:
        triple = 3 * min(binary, nonbinary)
        repeated_core = nonbinary + avoid[n]
        assert expanded < min(triple, repeated_core)
        print(f'order {n + 1}: nonbinary minimum {expanded}, triple bound {triple}, '
              f'nonbinary core bound {repeated_core}, avoiding bound {avoid[n]}')


if __name__ == '__main__':
    main()
