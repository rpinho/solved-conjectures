"""Cross-check the circulant replays and derive the nonbinary lower bounds."""
from pathlib import Path


ROOT = Path(__file__).resolve().parent
witness = {}
circulant = {}
for line in (ROOT / "growth.txt").read_text().splitlines():
    kind, order, value, *_ = line.split()
    (witness if kind == "witness" else circulant)[int(order)] = int(value)

checked = (ROOT / "exact-verification.txt").read_text().splitlines()
expected = {
    f"{kind} {order} {value} passed"
    for kind, values in (("witness", witness), ("circulant", circulant))
    for order, value in values.items()
}
assert len(checked) == len(expected) and set(checked) == expected

sonnet = (ROOT / "sonnet-exact.txt").read_text().splitlines()
assert len(sonnet) == len(witness)
assert set(sonnet) == {
    f"{order} witness_perm={value} circ_min={circulant[order]} rows[3,3] cols[3,3] BEATER"
    for order, value in witness.items()
}

avoid = 40  # Both exhaustive order-10 replays below.
strict = []
for order in range(11, 23):
    lower_bound = (5 * avoid + 1) // 2
    if order in witness:
        assert witness[order] < circulant[order]
        print(order, witness[order], circulant[order], lower_bound)
        if witness[order] < lower_bound:
            strict.append(order)
    avoid = (4 * avoid + 2) // 3
assert strict == list(range(15, 23))


def check_deficient(board, row, column, value):
    order = 10
    assert [sum(line) for line in board] == [3 - (i == row) for i in range(order)]
    assert [sum(line) for line in zip(*board)] == [3 - (j == column) for j in range(order)]
    permanent = sum(
        (-1) ** (order - mask.bit_count()) * minor_product(board, mask)
        for mask in range(1 << order)
    )
    assert permanent == value


def minor_product(board, mask):
    product = 1
    for row in board:
        product *= sum(value for j, value in enumerate(row) if (mask >> j) & 1)
    return product


full = (ROOT / "avoid10.txt").read_text().splitlines()
deficient = (ROOT / "deficient10.txt").read_text().splitlines()
for label, expected_value, full_count, deficient_count in [
    ("binary", 40, 76_156, 86_248),
    ("nonbinary", 42, 3_165_150, 4_197_454),
]:
    assert any(line.startswith(f"{label}: {full_count} matrices, minimum ") for line in full)
    scores = [line.split() for line in full if line.startswith(f"avoids {label} ")]
    _, _, value, _, row, column, data = scores[-1]
    row, column = int(row), int(column.rstrip(":"))
    assert int(value) == expected_value
    assert len(data) == 100
    board = [list(map(int, data[i:i + 10])) for i in range(0, 100, 10)]
    assert all(sum(line) == 3 for line in board) and all(sum(line) == 3 for line in zip(*board))
    assert board[row][column] > 0
    board[row][column] -= 1
    check_deficient(board, row, column, expected_value)

    index = deficient.index(f"{label}: {deficient_count} matrices, minimum {expected_value}")
    board = [list(map(int, line.split())) for line in deficient[index + 1:index + 11]]
    check_deficient(board, 0, 0, expected_value)
print("Both order-10 replays give v(10) = 40; four Ryser witness checks passed.")
