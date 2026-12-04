"""Verify the order-49 witness and strict integrality cutoff."""

from pathlib import Path
import sys


def main():
    directory = Path(__file__).resolve().parent
    sys.path.insert(0, str(directory.parent / "cubic-edge-avoidance"))
    from verify_witness import verify

    witness = directory / "order49-binary.txt"
    order, permanent, *_ = map(int, witness.read_text().split())
    assert (order, permanent) == (49, 7_458_221)
    bound = 854
    for _ in range(20, order - 2):
        bound = (4 * bound + 2) // 3
    assert bound == 2_020_474
    assert 33 * permanent < 122 * bound
    verify(witness)
    print(f"v({order - 2}) >= {bound}; strict cutoff through {(122 * bound - 1) // 33}")


if __name__ == "__main__":
    main()
