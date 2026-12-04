"""Run the same terminal checker on disjoint parts of the complete census."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import islice
from pathlib import Path
import subprocess
import sys


def check_batch(args):
    checker, target, count, cutoff = args
    completed = subprocess.run(
        [checker, str(target), str(cutoff), str(count)],
        check=True, capture_output=True, text=True,
    )
    target.with_suffix(".output").write_text(completed.stdout)
    return completed.stdout


def main(checker, census_path, working_dir, cutoff):
    working_dir.mkdir(exist_ok=False)
    batches = []
    expected = None
    total = 0
    with census_path.open() as source:
        for line in source:
            if line.startswith(f"18 {cutoff} "):
                expected = int(line.split()[2])
                break
        boards = (line for line in source if line.startswith("board "))
        while batch := list(islice(boards, 60_000)):
            target = working_dir / f"batch-{len(batches):03d}.txt"
            target.write_text("".join(batch))
            batches.append((checker, target, len(batch), cutoff))
            total += len(batch)
    if total != expected or not batches:
        raise ValueError(f"Expected {expected} records, read {total}.")
    seed_histogram = Counter()
    augmentation_histogram = Counter()
    children = {}
    terminal_bounds = {}
    witnesses = {}
    with ThreadPoolExecutor(max_workers=8) as pool:
        for output in pool.map(check_batch, batches):
            lines = output.splitlines()
            for line in lines:
                fields = line.split()
                if line.startswith("order-18 "):
                    seed_histogram[int(fields[1])] += int(fields[2])
                elif line.startswith("augmentation-18 "):
                    augmentation_histogram[int(fields[1])] += int(fields[2])
                elif line.startswith("candidate-19 "):
                    _, value, board = fields
                    if children.setdefault(board, int(value)) != int(value):
                        raise ValueError("Conflicting counts for equal child.")
                elif " coverage cutoff " in line:
                    name, value = line.rsplit(" ", 1)
                    if terminal_bounds.setdefault(name, int(value)) != int(value):
                        raise ValueError("Inconsistent cutoff across batches.")
            for order, label in ((19, "cubic order-19 least completion"),
                                 (20, "order-20 least augmentation")):
                value = next((int(line.split()[-1]) for line in lines if line.startswith(label + " ")), None)
                if value is None:
                    continue
                board = next(line.split()[-1] for line in lines if line.startswith(f"order-{order} witness "))
                candidate = value, board
                if order not in witnesses or candidate < witnesses[order]:
                    witnesses[order] = candidate
    if sum(seed_histogram.values()) != expected:
        raise ValueError("Wrong total in terminal histogram.")
    for board, value in sorted(children.items()):
        print("candidate-19", value, board)
    for label, histogram in (("order-18", seed_histogram), ("augmentation-18", augmentation_histogram),
                             ("order-19", Counter(children.values()))):
        for value, count in sorted(histogram.items()):
            print(label, value, count)
    for label, value in sorted(terminal_bounds.items()):
        print(label, value)
    if witnesses:
        print("cubic order-19 least completion", witnesses[19][0])
        print("order-20 least augmentation", witnesses[20][0])
        for order, (value, board) in sorted(witnesses.items()):
            print(f"order-{order} witness", board)


if __name__ == "__main__":
    main(sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]), int(sys.argv[4]))
