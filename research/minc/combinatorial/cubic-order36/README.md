# Cubic integrality at order 36

Every minimum-permanent nonnegative integer matrix of order 36 with row and column sums three is binary. A binary matrix has permanent **157,333**. Any matrix of this order and margin with a repeated entry has permanent at least **157,718**. This is a finite case of [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

The deficient minimum at order 20 lies between **842 and 866**, and the cubic minimum at order 19 lies between **947 and 960**. The [proof](METHOD.md) obtains the lower bounds by lifting exact lists with one deficient row and column. The preceding [order-19 deficient certificate](../cubic-deficient-order19/README.md) provides the starting values.

The order-18 lift through permanent 472 took 7m17s and retained 103,481 labeled records after normalization. The overlap through 470 matches all 13,313 orbits of the earlier census. The terminal checker recounted every record, tested 1,759,177 regular-column augmentations, and recovered 15 order-19 records after splitting the five qualifying augmentations. All 15 have permanent 628. Their smallest regular-column augmentation is 866, which excludes deficient order-20 permanents through 841. Their least cubic completion is 972, which excludes cubic order-19 permanents through 946. Independent half-matching counts reproduced both terminal minima. [Census and controls](replay-output.txt) · [Terminal output](terminal-output.txt).

Starting at the new lower bound of 842, the rounded recurrence gives a deficient lower bound of 63,087 at order 35 and a cubic lower bound of 94,631. Suppressing a double entry at order 36 gives the sum of those bounds. A triple entry gives at least three times the cubic lower bound. The binary witness lies below both bounds. [Recurrence](recurrence-output.txt) · [Order-36 witness](order36-binary.txt) · [Independent review](REFEREE.md) · [Sources](PRIOR_ART.md).

## Replay

From this directory, build the direct order-ten generator, the inverse lift, the two-step cofactor checker, and the binary witness checker. The `sed` command omits the earlier program's optional report on cubic completions at intermediate orders. It leaves the deficient-board enumeration and its checks intact.

```sh
minc_tmp=$(mktemp -d)
cc -std=c17 -O3 -Wall -Wextra -Werror ../cubic-order34/low_deficient.c -o "$minc_tmp/seed"
sed '/if (n >= 17) report_cubic(boards, n, cutoff, permanent);/d' \
  ../cubic-deficient-order19/frontier_lift.cpp > "$minc_tmp/lift.cpp"
c++ -std=c++17 -O3 -Wall -Wextra -Werror -pthread "$minc_tmp/lift.cpp" -o "$minc_tmp/lift"
c++ -std=c++20 -O3 -Wall -Wextra -Werror check_two_lifts.cpp -o "$minc_tmp/check"
c++ -std=c++17 -O3 -Wall -Wextra -Werror ../cubic-order34/verify_witness.cpp -o "$minc_tmp/binary"
"$minc_tmp/seed" 10 3 46 > "$minc_tmp/seed.txt"
"$minc_tmp/lift" "$minc_tmp/seed.txt" 472 18 8 > "$minc_tmp/census.txt"
minc_records=$(awk '$1 == 18 && $2 == 472 {print $3}' "$minc_tmp/census.txt")
"$minc_tmp/check" "$minc_tmp/census.txt" 472 "$minc_records" > "$minc_tmp/terminal.txt"
python3 recheck19.py "$minc_tmp/terminal.txt" order20-deficient-witness.txt
"$minc_tmp/binary" < order36-binary.txt
"$minc_tmp/binary" < order19-binary-960.txt
```
