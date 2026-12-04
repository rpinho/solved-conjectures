# Cubic permanent minima at orders 16 and 17

The exact minimum at order 16 and margin three is **386**, attained by a binary matrix. The exact edge-deleted minimum at order 17 is **340**. These are two different matrix classes. At cubic order 17 the minimum is between 519 and 522. [Proof of coverage](METHOD.md) · [Independent review](REFEREE.md) · [Prior art](PRIOR_ART.md).

The order-16 edge-deleted list contains every orbit through permanent 258. If a cubic matrix has permanent at most 386, deleting one copy from some occupied entry gives a deficient matrix with permanent at most 257 by the three-copy average. Completing every listed matrix at its deficient intersection gives smallest permanent 386. Double suppression gives the order-16 nonbinary lower bound $286+187=473$. The order-17 list through 345 contains a matrix of permanent 340 and none smaller. Completing the order-17 list gives smallest permanent 522. Any cubic matrix of permanent at most 518 would have a deletion of permanent at most 345, so this also proves the lower bound 519. Direct Ryser sums verify the displayed witnesses. [Exact lift output](lift-output.txt) · [Ryser output](ryser-output.txt).

The exact value 340 raises the order-32 nonbinary lower bound from 47,648 to 47,920. A binary witness with permanent 47,930 narrows the gap to 10. This comparison leaves the margin-three case at order 32 open. [Previous witness and nonbinary bound](../README.md) · [Conjecture statement](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

Run the following from this directory. The seed list starts with all deficient boards of order 10 through permanent 45. The independent replay begins at order one and uses a separate exact matching implementation. Its brute-force controls through order five and backwards coverage checks run by default.

```sh
work=$(mktemp -d)
cc -std=c17 -O3 -Wall -Wextra -Werror ../low_deficient.c -o "$work/base"
c++ -std=c++17 -O3 -Wall -Wextra -Werror lift.cpp -o "$work/lift"
c++ -std=c++17 -O3 full_lift.cpp -o "$work/replay"
"$work/base" 10 3 45 > "$work/seed.txt"
"$work/lift" "$work/seed.txt" 345 17 > "$work/lift-output.txt"
diff -u lift-output.txt "$work/lift-output.txt"
python3 ../check_lift_witnesses.py "$work/lift-output.txt" > "$work/ryser-output.txt"
diff -u ryser-output.txt "$work/ryser-output.txt"
"$work/replay" 17 345 --restricted --relabel 0 --horizon 33 > "$work/independent-output.txt"
diff -u independent-output.txt "$work/independent-output.txt"
PYTHONPATH=.. python3 check_comparisons.py order32.txt 340
```
