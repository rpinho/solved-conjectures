from itertools import combinations, combinations_with_replacement


def regular_cores(order, degree):
    rows = []
    for neighbors in combinations_with_replacement(range(order), degree):
        rows.append(tuple(neighbors.count(col) for col in range(order)))
    rows.sort(reverse=True)

    def extend(prefix, residual, first_row):
        if len(prefix) == order:
            columns = tuple(zip(*prefix))
            if columns == tuple(sorted(columns, reverse=True)):
                yield prefix
            return

        for index in range(first_row, len(rows)):
            row = rows[index]
            if all(entry <= capacity for entry, capacity in zip(row, residual)):
                next_residual = tuple(a - b for a, b in zip(residual, row))
                yield from extend(prefix + (row,), next_residual, index)

    yield from extend((), (degree,) * order, 0)


def permanent(matrix):
    order = len(matrix)
    total = 0
    row_sums = [0] * order
    previous = 0
    for step in range(1, 1 << order):
        subset = step ^ (step >> 1)
        changed = subset ^ previous
        col = changed.bit_length() - 1
        sign = 1 if subset & changed else -1
        product = 1
        for i, row in enumerate(matrix):
            row_sums[i] += sign * row[col]
            product *= row_sums[i]
        total += product if (step + order) % 2 == 0 else -product
        previous = subset
    return total


def compare(core, degree, x, z, y, w):
    order = len(core)
    original = [list(row) + [int(i == x)] for i, row in enumerate(core)]
    original.append([int(j == y) for j in range(order)] + [degree - 1])
    original[x][y] -= 1

    replacement = [row[:] for row in original]
    replacement[z][w] -= 1
    replacement[z][-1] = 1
    replacement[-1][w] = 1
    replacement[-1][-1] -= 1

    avoiding = [list(row) for row in core]
    avoiding[x][y] -= 1
    avoiding[x][w] -= 1
    avoiding[z][y] -= 1
    f_without_e = [[entry - int((i, j) == (x, y))
                    for j, entry in enumerate(row) if j != w]
                   for i, row in enumerate(core) if i != z]

    for matrix in (original, replacement):
        assert all(min(line) >= 0 for line in matrix)
        assert all(sum(line) == degree for line in matrix)
        assert all(sum(line) == degree for line in zip(*matrix))
    gap = permanent(original) - permanent(replacement)
    base_gap = permanent(avoiding)
    assert base_gap > 0, (core, x, z, y, w)
    assert gap == base_gap + (degree - 3) * permanent(f_without_e), (core, x, z, y, w, gap)
    return gap


def main():
    cases_to_check = [(3, 3), (4, 3), (5, 3), (6, 3), (3, 4), (4, 4), (5, 4), (4, 5)]
    for order, degree in cases_to_check:
        cores = cases = repeated_cores = 0
        smallest_gap = None
        for core in regular_cores(order, degree):
            cores += 1
            repeated = any(max(row) > 1 for row in core)
            for x, z in combinations(range(order), 2):
                common = [j for j in range(order) if core[x][j] and core[z][j]]
                for y, w in combinations(common, 2):
                    for row, other_row in ((x, z), (z, x)):
                        for col, other_col in ((y, w), (w, y)):
                            gap = compare(core, degree, row, other_row, col, other_col)
                            smallest_gap = gap if smallest_gap is None else min(smallest_gap, gap)
                            cases += 1
                            repeated_cores += repeated
        print(f"order {order}, degree {degree}: {cores} cores, {cases} replacements, "
              f"{repeated_cores} with other parallels, minimum gap {smallest_gap}")


if __name__ == "__main__":
    main()
