"""Count exact permanents and all regular-column cofactors of the order-17 seeds."""

import argparse
from functools import cache
from pathlib import Path


def permanent(board):
    order = len(board)
    supports = [
        [(1 << col, entry) for col, entry in enumerate(row) if entry]
        for row in board
    ]
    supports.sort(key=len)

    @cache
    def match(used):
        depth = used.bit_count()
        if depth == order:
            return 1
        return sum(
            entry * match(used | col)
            for col, entry in supports[depth]
            if not used & col
        )

    result = match(0)
    match.cache_clear()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed_file", type=Path)
    args = parser.parse_args()
    seeds = args.seed_file.read_text().splitlines()
    if not seeds or len(seeds) != len(set(seeds)):
        raise ValueError("Expected a nonempty list of distinct seed records.")

    order = 17
    margins = [2] + [3] * (order - 1)
    minimum = float("inf")
    for index, text in enumerate(seeds, start=1):
        recorded, encoded = text.split()
        if recorded != "340" or len(encoded) != order * order or set(encoded) - set("0123"):
            raise ValueError(f"Invalid seed record {index}.")
        board = [list(map(int, encoded[i:i + order])) for i in range(0, len(encoded), order)]
        if list(map(sum, board)) != margins or list(map(sum, zip(*board))) != margins:
            raise ValueError(f"Invalid margins on seed {index}.")
        if permanent(board) != 340:
            raise ValueError(f"Permanent mismatch on seed {index}.")

        cofactors = [
            permanent([row[:column] + row[column + 1:] for row in board[1:]])
            for column in range(1, order)
        ]
        print(index, *cofactors)
        minimum = min(minimum, min(cofactors))
    print(f"Seeds: {len(seeds)}")
    print(f"Cofactors: {len(seeds) * (order - 1)}")
    print(f"Minimum cofactor: {minimum}")


if __name__ == "__main__":
    main()
