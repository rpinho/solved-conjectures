# Exact census at cubic orders 18 and 19

Let Uₙ be the square nonnegative integer matrices with all margins three. Let Vₙ have one row and one column of margin two and all other margins three. Write u(n) and v(n) for the two minima. An element of Vₙ can be completed to Uₙ by adding one copy at the intersection of its deficient lines. We count parallel copies separately in the matching interpretation of the permanent. [Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Voorhoeve](https://ir.cwi.nl/pub/6832/6832D.pdf).

## Coverage

Fix the deficient row and column at index zero. A lexicographic maximum under permutations of the other rows and columns has its unmarked rows and columns sorted in decreasing lexicographic order. The direct order-ten seed enumerator visits every such maximum through permanent 45. It lays out a row with the remaining column sums as caps and compares that row's entries in each group of columns with an identical prefix. All remaining column caps are zero at the end because their sum equals the sum of the remaining row margins. [Direct seed replay and prior certificate](https://github.com/rpinho/solved-conjectures/tree/9254226825b174292846ec8ce3ae1171463228df/research/minc/combinatorial/cubic-order34).

For each lift, a double in the deficient row gives twice the permanent of a smaller cubic or deficient residual. Since u(n) ≥ v(n), a checked preceding minimum excludes this case when twice the minimum exceeds the child cutoff. Otherwise the deficient row uses two columns. Remove the row and merge those columns. The permanent is preserved by expansion along the removed row.

If one column was deficient, the residual is cubic. At least one of the deletions from a fixed row has permanent at most two thirds of the child cutoff, rounded down. Completing back at the deficient intersection recovers the cubic seed. Splitting each possible column by choosing one of its three labeled copies for the deficient column inverts the merge.

If both columns were regular, the merged column has four edge copies. Each matching survives three of the four individual deletions, so a deleted-copy seed has permanent at most three quarters of the child cutoff, rounded down. The inverse restores the copy in the deficient row in each possible regular column, and partitions the four copies into two pairs up to exchange. This visits every child up to row and column relabeling. Deduplication after relabeling preserves the two marked lines. Equal keys are identical labeled boards, so retaining only one is safe even if some orbits retain several representatives.

The ascending cutoffs are 45, 61, 82, 110, 147, 196, 262, 350, 467 for the first replay and 45, 61, 82, 110, 147, 197, 263, 351, 468 for the second.

## Terminal checks

For a cubic matrix A with permanent at most 703, the three deletions from any chosen row sum to twice its permanent. Some deletion has permanent at most 468. Completing every order-18 deficient board through 468 therefore checks every candidate below 704 up to relabeling. A binary cubic witness of permanent 704 was independently counted by Ryser's formula.

For a V₁₉ candidate through 625, the preceding deficient minimum 467 excludes a double in the deficient row, and the cubic lower bound of 701 excludes a merge involving the deficient column. In the four-copy case, some deletion gives a V₁₈ seed through floor(3 × 625 / 4) = 468. Evaluate each regular-column augmentation on each final V₁₈ record. This covers all residuals that could lift through 625. Any augmentation within that cutoff is attainable at order 19 by a two-pair split of its augmented column. The least augmentation is 628. This excludes every order-19 deficient board through 625 and gives a witness at 628 by splitting the attaining augmented column.

Voorhoeve's deletion argument gives u(n) ≥ ceil(3v(n)/2) and v(n+1) ≥ ceil(4v(n)/3). A double edge in an order-35 cubic matrix can be suppressed to a marked edge in a cubic order-34 core. Matchings using the marked copy lift once, while matchings avoiding it lift twice. The order-35 permanent is therefore at least u(34)+v(34). A triple is an isolated component and gives at least 3u(34). Starting with v(19) ≥ 626 gives v(34) ≥ 46,948 and u(34) ≥ 70,422. The double and triple cases give lower bounds 117,370 and 211,266, respectively. The independently checked binary witness has permanent 117,031.

## Replay

Compile with a C17 compiler, a C++20 compiler and Python 3. From this directory run:

```sh
minc_tmp=$(mktemp -d)
cc -std=c17 -O3 -Wall -Wextra -Werror ../cubic-order34/low_deficient.c -o "$minc_tmp/base"
c++ -std=c++17 -O3 -Wall -Wextra -Werror packed_lift.cpp -o "$minc_tmp/lift"
c++ -std=c++17 -O3 -Wall -Wextra -Werror grouped_lift.cpp -o "$minc_tmp/grouped"
c++ -std=c++20 -O3 -Wall -Wextra -Werror check_cofactors.cpp -o "$minc_tmp/cofactors"
"$minc_tmp/base" 10 3 45 > "$minc_tmp/seed.txt"
"$minc_tmp/lift" "$minc_tmp/seed.txt" 468 18 > "$minc_tmp/lift.txt"
"$minc_tmp/grouped" "$minc_tmp/seed.txt" 468 18 > "$minc_tmp/grouped.txt"
"$minc_tmp/cofactors" "$minc_tmp/lift.txt"
python3 check_final.py "$minc_tmp/lift.txt" > "$minc_tmp/final.txt"
python3 check_binary_witness.py order35.txt
```

The grouped program uses the sufficient criterion that also covers a deletion of an attaining cubic matrix and prints an upper bound of 704. The packed program tests the cutoff needed to exclude smaller values and certifies 704 as exact. The forward cofactor checker propagates counts of partial matchings by their occupied column sets, keeping parallel copies distinct. The final Python checker recounts the retained boards and all marked-row cofactors by an independent matching recursion. Its regular-column minimum can be lifted by splitting the augmented column into two pairs. The binary witness checker uses adaptive sparsest-row branching and exact integer arithmetic.
