"""Check the cubic witnesses, their lifts, and the exact order-50 cutoff."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'cubic-edge-avoidance'))
from verify_witness import verify


def lift(rows, first, second):
    order = len(rows)
    new_column = 1 << order
    lifted = rows.copy()
    added_row = new_column
    for row, col in (first, second):
        edge = 1 << col
        assert lifted[row] & edge
        lifted[row] ^= edge | new_column
        added_row |= edge
    return lifted + [added_row]


def main():
    here = Path(__file__).resolve().parent
    boards = {}
    for order in (48, 49, 50):
        path = here / f'order{order}-binary.txt'
        verify(path)
        stored_order, count, *rows = map(int, path.read_text().split())
        assert stored_order == order
        boards[order] = (count, rows)
    assert lift(boards[48][1], (0, 0), (3, 13)) == boards[49][1]
    assert lift(boards[49][1], (23, 10), (44, 2)) == boards[50][1]
    bound = 854
    for _ in range(20, 48):
        bound = (4 * bound + 2) // 3
    assert bound == 2_693_966
    assert 33 * boards[50][0] < 122 * bound
    print(f'Cutoff check: {33 * boards[50][0]} < {122 * bound}')


if __name__ == '__main__':
    main()
