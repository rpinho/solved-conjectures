"""Compare the direct square enumerator's profiles with the genbg profiles."""
import argparse
from pathlib import Path
from check_regions import load


def read(root, size):
    connected, three_edge_connected = set(), set()
    for path in sorted(root.glob(f"c_k{size}_p*.txt")):
        with path.open() as lines:
            for line in lines:
                fields = line.split()
                if len(fields) == 3 + 6 * size:
                    fields = fields[1:]
                values = tuple(map(int, fields))
                assert len(values) == 2 + 6 * size
                permanent, flag, *entries = values
                for a, b, c in zip(entries[::3], entries[1::3], entries[2::3]):
                    assert a + b + c == permanent
                    profile = tuple(sorted((a, b, c)))
                    connected.add(profile)
                    if flag:
                        three_edge_connected.add(profile)
    assert connected, f"No connected profiles at square order {size}"
    return connected, three_edge_connected


def compare(data, profiles, last):
    all_profiles = {1: set(), 2: set()}
    for size in range(3, last + 1):
        direct, capped = read(data, size)
        full = set(direct)
        for component_size in range(3, size - 2):
            for a, b, c in all_profiles[component_size]:
                factors = {sum(profile) for profile in all_profiles[size - component_size]}
                full.update((a*f, b*f, c*f) for f in factors)
        all_profiles[size] = full
        primary = list(load(profiles, size))
        assert full == {p for p, _ in primary}, size
        assert capped == {p for p, flag in primary if flag}, size
        print(f"Square order {size}: {len(full)} distinct sorted profiles; "
              f"{len(capped)} with a 3-edge-connected cap.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("last", type=int)
    parser.add_argument("--profiles", type=Path, default=Path(__file__).parent)
    args = parser.parse_args()
    compare(args.data, args.profiles, args.last)
