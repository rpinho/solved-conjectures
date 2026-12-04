# Cubic permanent minimizers at order 34

Every minimum-permanent nonnegative integer matrix of order 34 with line sums three is binary. A binary witness has permanent 86,849, while every nonbinary matrix in the same class has permanent at least 87,068. The census also gives the exact cubic minimum 522 at order 17 and an edge-deleted minimum of at least 464 at order 18. The general integrality conjecture stays open. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Previous bounds](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7403309295)

## Census coverage

Let Uₙ be the nonnegative integer matrices with all row and column sums three, and Vₙ the matrices with one row and one column of sum two and all other margins three. Write u(n) and v(n) for their minimum permanents. Treat parallel edges as distinct labeled copies. If a column contains d edge copies, the sum of the permanents after deleting each copy in turn is d−1 times the original permanent. Every perfect matching uses precisely one of the copies. The same identity holds for a row. [Voorhoeve, Section 2](https://ir.cwi.nl/pub/6832/6832D.pdf)

The direct order-ten enumerator fixes both deficient lines at index zero and lists every board through permanent 45 up to row and column relabeling. The successive cutoffs, from order 10 through order 18, are 45, 60, 81, 109, 146, 195, 260, 347 and 463. Each preceding cutoff is three quarters of the next cutoff, rounded down.

For a deficient row with a double, deletion of that row and its occupied column leaves a smaller cubic or deficient residual and the permanent is twice that of the residual. The previous minimum and the three-copy deletion identity exclude this case at each lift in the replay. When the deficient row has two ones, deleting the row and merging the two occupied columns preserves the permanent by expansion along the row and linearity in the merged column.

- If one merged column was deficient, the residual is cubic. Completing a deficient seed of permanent at most two thirds of the child cutoff, rounded down, recovers the residual by the deletion identity. The inverse considers each occupied copy in each column as the singleton in the split.
- Otherwise, the merged column contains four copies. At least one deletion gives a smaller deficient seed of permanent at most three quarters of the cutoff, rounded down. The inverse restores a copy at the deficient row in each possible regular column and splits that column into two pairs in every way up to exchanging the two columns.

The lifts preserve completeness up to independent row and column permutations. Color refinement and fallback sorting only permute labels and preserve both deficient lines. Equality of stored matrices therefore suffices for safe deduplication. The replay's record counts can include several representatives of an orbit.

## From the cutoff to the bounds

The order-17 list through 347 has minimum permanent 340. Completing each surviving board at its deficient intersection gives smallest permanent 522. If any cubic order-17 matrix had permanent at most 521, a deletion at any fixed row would have permanent at most 347, by the three-copy average. Its completion would therefore have appeared in the list. The attaining matrix is binary and a separate Ryser sum checks its permanent.

The order-18 list through 463 is empty, so v(18) ≥ 464. Voorhoeve's recurrence gives v(n+1) ≥ the ceiling of 4v(n)/3 and u(n) ≥ the ceiling of 3v(n)/2. Iterating gives v(33) ≥ 34,827 and u(33) ≥ 52,241.

For a double edge, suppress its two endpoints and insert a marked copy between their remaining neighbors, obtaining a cubic core. Each core matching using the marked copy lifts once, while each matching avoiding it lifts twice. The identity counts copies even if the marked edge is parallel to an existing edge. The permanent of the expanded graph is the sum of the core permanent and the permanent of the core with the marked copy deleted, at least u(33) + v(33) ≥ 87,068. A triple edge is an isolated component with three choices, so its lower bound is 3u(33). The checked binary witness lies strictly below both bounds.

Claude Opus 5.5 independently reconstructed the four inverse cases, verified the cutoff chain and the permissibility of relabeling, and separately rebuilt the double suppression and three-copy completion argument. The order-17 witness and all deficient witnesses in the replay were checked by direct integer Ryser evaluation. The order-34 witness was checked by a separate exact join of partial matchings over complementary column sets.

## Replay

Run with a C17 compiler, a C++17 compiler and Python 3.

```sh
work=$(mktemp -d)
cc -std=c17 -O3 -Wall -Wextra -Werror low_deficient.c -o "$work/base"
c++ -std=c++17 -O3 -Wall -Wextra -Werror lift.cpp -o "$work/lift"
c++ -std=c++17 -O3 -Wall -Wextra -Werror verify_witness.cpp -o "$work/verify"
"$work/base" 10 3 45 > "$work/seed.txt"
"$work/lift" "$work/seed.txt" 463 18 > "$work/lift-output.txt"
diff -u lift-output.txt "$work/lift-output.txt"
python3 check_lift_witnesses.py "$work/lift-output.txt"
"$work/verify" < order34.txt
```

[Recorded census](lift-output.txt) · [Order-34 binary witness](order34.txt)
