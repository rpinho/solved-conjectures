# Exact cubic permanent minimum at order 14

At order 14 and margin three, the minimum permanent over all nonnegative integer matrices is **209**. A binary matrix attains it, and the previously proved nonbinary minimum is 253. The new search also gives the exact edge-deleted minima $v(11)=54$, $v(12)=74$, $v(13)=100$, $v(14)=137$, and $v(15)=187$, and proves $v(16)\ge254$. [Prior order-14 bounds](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7397632767) · [Proof and prior art](METHOD.md).

The order-14 certificate completes every edge-deleted matrix of permanent at most 141. Every cubic matrix with permanent at most 209 has an edge deletion of permanent at most 139. The smallest completion is 209. The enumeration starts from every order-ten edge-deleted matrix of permanent at most 43, then lifts the lists through cutoffs 58, 78, 105, 141, and 189. No lift from the final list has permanent at most 253. [Exact output and witnesses](lift-output.txt).

The larger cutoff also certifies the cubic minimum 286 at order 15 and the exact edge-deleted minimum 254 at order 16. [Follow-up proof and replay](ORDER15.md).

## Cubic comparisons at higher orders

The table compares binary witnesses to a lower bound on the nonbinary minimum and the exact binary circulant minimum. Every strict gap in the nonbinary column proves an order of strict integrality for Minc Conjecture 24. Every strict gap in the circulant column gives a witness for Problem 11. The binary witness values are upper bounds for the unrestricted minima. [Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Problem 11](https://yair-lavi.com/mincs-list/problem-11/index.html).

| Order | Binary witness | Circulant minimum | Nonbinary lower bound | Strict integrality certified |
| ---: | ---: | ---: | ---: | :--- |
| 23 | 3,228 | 4,097 | 3,575 | Yes |
| 24 | 4,382 | 5,508 | 4,768 | Yes |
| 25 | 5,884 | 7,633 | 6,358 | Yes |
| 26 | 7,970 | 10,561 | 8,478 | Yes |
| 27 | 10,688 | 14,874 | 11,305 | Yes |
| 28 | 14,520 | 20,296 | 15,075 | Yes |
| 29 | 19,688 | 28,249 | 20,100 | Yes |
| 30 | 26,519 | 38,405 | 26,800 | Yes |
| 31 | 35,610 | 53,571 | 35,735 | Yes |
| 32 | 47,970 | 73,473 | 47,648 | Open at this bound |

## Replay

Run these commands from this directory. The order-ten enumeration fixes the deficient row and column, then enumerates regular rows and columns in decreasing lexicographic order. Every orbit contains such a representative because the row-major maximum under the allowed permutations has both orders. Counts from this program can include several representatives of one orbit.

```sh
work=$(mktemp -d)
cc -std=c17 -O3 -Wall -Wextra -Werror low_deficient.c -o "$work/base"
c++ -std=c++17 -O3 -Wall -Wextra -Werror lift_fast.cpp -o "$work/lift"
"$work/base" 10 3 43 > "$work/low10.txt"
"$work/lift" "$work/low10.txt" 43 16 > "$work/lift.txt"
diff -u lift-output.txt "$work/lift.txt"
python3 check_lift_witnesses.py "$work/lift.txt"
python3 witness_check.py witnesses.txt --anchor-order 16 --anchor-value 254
```

The witness verifier uses a matching recursion that chooses the row with fewest available columns. The independent circulant verifier uses determinant coefficients. To reproduce the witness search and the subset count for every circulant support, build and run `grow_more.cpp`. The output includes the earlier witness before local switches and the final improved witness. [Independent review](REFEREE.md).
