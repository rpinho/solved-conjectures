# Cubic permanent minima at orders 19 and 37

The minimum permanent among nonnegative integer matrices of order 19 with row and column sums three is **960**. Every minimizer at order 37 is binary. The binary witness has permanent **212,402**, while any matrix with a repeated entry has permanent at least **213,335**. For order 20 with one marked row and one marked column of sum two and all other margins three, the minimum lies in **[854, 858]**. These bounds concern finite cases of [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

The [cutoff transfer](METHOD.md) starts from an exhaustive order-18 list through permanent 479. The lift retained 8,490,219 records after label normalization. The terminal checker obtained 98,850 distinct labeled order-19 boards up to the guaranteed cutoff of 639. Their least cubic completion was 960 and their least regular-column augmentation was 858. A complementary row-set matching count checked each of those terminal boards. The coverage argument excludes cubic order-19 values through 959 and deficient order-20 values through 853. The explicit witnesses attain the stated upper bounds.

A separate disk-based lift through 477 retained 2,659,291 normalized records. It independently excludes deficient order-20 values through 850, which already implies an order-37 repeated-entry lower bound of 212,548. The lists use intermediate cutoffs of different sizes. The normalization can keep multiple labelings of the same orbit. The disk and compact implementations matched all output lines in a separate order-12 control through 84. [Run summaries](replay-output.txt) · [Independent mathematical review](REFEREE.md) · [Prior art](PRIOR_ART.md).

## Replay

Run from this directory. The main lift and terminal blocks took about 62 and 14 minutes on the verification Mac. Expect several gigabytes of intermediate files. The terminal checker processes the list in batches. It emits labeled terminal boards and summary counts.

```sh
minc_tmp=$(mktemp -d)
cc -std=c17 -O3 -Wall -Wextra -Werror ../cubic-order34/low_deficient.c -o "$minc_tmp/seed"
sed '/if (n >= 17) report_cubic(boards, n, cutoff, permanent);/d' \
  ../cubic-deficient-order19/frontier_lift.cpp > "$minc_tmp/lift.cpp"
c++ -std=c++17 -O3 -Wall -Wextra -Werror -pthread "$minc_tmp/lift.cpp" -o "$minc_tmp/lift"
c++ -std=c++20 -O3 -Wall -Wextra -Werror check_two_lifts.cpp -o "$minc_tmp/check"
c++ -std=c++20 -O3 -Wall -Wextra -Werror recheck19.cpp -o "$minc_tmp/recheck19"
c++ -std=c++17 -O3 -Wall -Wextra -Werror ../cubic-order34/verify_witness.cpp -o "$minc_tmp/binary"
"$minc_tmp/seed" 10 3 47 > "$minc_tmp/seed.txt"
"$minc_tmp/lift" "$minc_tmp/seed.txt" 479 18 8 > "$minc_tmp/census.txt"
python3 check_parallel.py "$minc_tmp/check" "$minc_tmp/census.txt" "$minc_tmp/batches" 479 \
  > "$minc_tmp/terminal.txt"
awk '/^candidate-19 /{print}' "$minc_tmp/terminal.txt" > "$minc_tmp/candidates.txt"
"$minc_tmp/recheck19" "$minc_tmp/candidates.txt"
"$minc_tmp/binary" < order19-binary.txt
"$minc_tmp/binary" < order37-binary.txt
python3 recurrence.py 854
```

To replay the smaller census with the disk-based lift and verify the deficient witness independently, continue with these commands.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pthread disk_lift.cpp -o "$minc_tmp/disk_lift"
"$minc_tmp/disk_lift" "$minc_tmp/seed.txt" 477 18 3 "$minc_tmp/disk" > "$minc_tmp/disk.txt"
python3 check_parallel.py "$minc_tmp/check" "$minc_tmp/disk.txt" "$minc_tmp/disk-batches" 477 \
  > "$minc_tmp/terminal477.txt"
python3 -c 'from recheck19 import verify_witness; verify_witness("order20-deficient-witness.txt")'
```
