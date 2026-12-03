"""Rebuild rectangular profile sets from the independent square-cap enumeration."""
from itertools import permutations
from pathlib import Path
import re
from sys import argv

from regions import parse


def square_profiles(root, n):
    return {tuple(map(int, line.split()[:3]))
            for line in (root / f"prof_n{n}.txt").read_text().splitlines()}


def marked_pairs(square):
    return {(edge, sum(profile) - edge) for profile in square for edge in profile}


def ordered(profiles):
    return {arrangement for profile in profiles for arrangement in permutations(profile)}


def frontier(profiles):
    minimal = []
    for profile in sorted(profiles):
        if not any(all(x <= y for x, y in zip(option, profile)) for option in minimal):
            minimal.append(profile)
    return set(minimal)


def verify(path, root):
    tables = parse(path)
    input_counts = {}
    for line in path.read_text().splitlines():
        if line.startswith("columns "):
            n = int(line.split()[1])
        elif match := re.match(r"  \((0,\d,\d)\): \d+ boards, (\d+) profiles", line):
            input_counts.setdefault(n, {})[match[1]] = int(match[2])

    digon_pairs = set()
    for n in range(2, 12):
        square = square_profiles(root, n) if n >= 3 else set()
        # Removing the shared row gives a square cubic board. With only two
        # ports sharing a row, suppress the digon to get a marked square board.
        all_shared = {(sum(triple),) * 3 for triple in square}
        digon_pairs = {(right, left + right) for left, right in digon_pairs}
        digon_pairs |= marked_pairs(square)
        two_shared = {(left, right, right) for left, right in digon_pairs}
        capped_square = square_profiles(root, n+1)
        assert len(all_shared) == input_counts[n]["0,0,0"]
        assert len(two_shared) == input_counts[n]["0,1,1"]
        singleton = ordered(capped_square)
        assert len(singleton) == input_counts[n]["0,1,2"]
        assert len(two_shared) == input_counts[n]["0,0,1"] == input_counts[n]["0,1,0"]
        distinct_far = all_shared | ordered(two_shared) | singleton
        primary_frontier, primary_candidates = tables[n-1]
        minima = frontier(distinct_far)
        assert minima == set(primary_frontier)
        flagged = set()
        for line in (root / f"prof_n{n}.txt").read_text().splitlines() if n >= 3 else ():
            a, b, c, flags, *_ = line.split()
            if int(flags) & 4:
                flagged.add((int(a), int(b), int(c)))
        old = {(a, 2*b, 2*c) for a, b, c in ordered(flagged)}
        leftovers = {u for u in old if not any(q != u and all(x <= y for x, y in zip(q, u))
                                               for q in minima)}
        assert leftovers == set(primary_candidates)
        if n in (10, 11):
            assert (min(map(sum, singleton)), min(map(sum, old))) == (
                (83, 100) if n == 10 else (113, 137))
        print(f"Replacement columns {n}: {len(all_shared)}, {len(two_shared)}, {len(singleton)} profiles "
              f"for the three port-row shapes; {len(old)} ordered capped input profiles.", flush=True)


if __name__ == "__main__":
    root = Path(argv[1]) if len(argv) > 1 else Path(__file__).with_name("referee") / "out"
    verify(Path(__file__).with_name("exact.log"), root)
