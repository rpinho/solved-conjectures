# Certifying the order-19 deficient minimum

Let U(n) be the nonnegative integer matrices of order n with all margins three, and V(n) the matrices with one row and one column of margin two and all other margins three. Their respective permanent minima are u(n) and v(n). Entries count labeled parallel copies. Fix the deficient row and column at index zero.

## Complete census

An order-ten seed is a matrix in V(10) with permanent at most 46. The direct seed program chooses rows with the remaining column totals as caps, compares rows lexicographically and orders columns within ties of their prefixes. Every orbit under independent permutations of the unmarked rows and columns has a lexicographic maximum whose rows and columns are weakly decreasing in that order. The recursion visits that maximum. It then evaluates the permanent in exact integer arithmetic.

For a child at order n + 1 and cutoff C, expand along the deficient row. If its two copies use one column, the permanent is twice that of the residual. The residual belongs to U(n) if the column was deficient and to V(n) otherwise. Completion implies u(n) ≥ v(n), so this case is excluded whenever 2v(n) > C.

When the deficient row uses two distinct columns, remove the row and merge the surviving copies in those columns. Expansion along the removed row and along the merged column proves equality of permanents. If one merged column was deficient, the merged board lies in U(n). Deleting one of the three copies from any row has permanent at most floor(2C/3), since each matching survives two of the three deletions. Its zero-index completion reconstructs the parent, and choosing one of the three labeled copies to assign to the deficient split column inverts the merge.

If both columns were regular, the merged column has four copies, the original deficient column stays deficient, and all remaining rows are regular. Each matching survives three single-copy deletions from the four-copy column. At least one deletion has permanent at most floor(3C/4). Its row becomes the deficient row, giving a parent in V(n). To invert, add the new copy at that row and each possible regular column, partition the resulting four labeled copies into two unordered pairs, and add a new deficient row incident once to each split column. Three pair partitions cover all possibilities, even with repeated source rows.

The required cutoffs in ascending order from ten through eighteen are 46, 62, 83, 111, 148, 198, 264, 352 and 470. Each lift decreases through its required cutoff by the factor three quarters. The two-thirds cutoff is no larger. At every stage the programs verify that a deficient row containing a double is excluded by the preceding minimum. Relabeling preserves the two marked lines and their orientation. Equal normalized keys give equal labeled matrices, which makes deduplication safe even if a single orbit has multiple keys.

## Terminal computation

The preceding minima u(18) = 704 and v(18) = 467 exclude both the single-column deficient-row case and the two-column case involving the deficient column for a V(19) board of permanent at most 627. A four-copy merge has at least one deletion through floor(3 × 627/4) = 470. Therefore all candidates of permanent at most 627 are covered by adding one copy at the marked row and a regular column of every final order-18 seed. A regular-column augmentation has permanent equal to the seed count plus the cofactor of the added position.

The terminal checker independently propagates exact matching counts of all unmarked rows to masks of occupied columns. Its terminal mask omitting a column gives the cofactor of the corresponding marked-row position. It checks the listed permanent, margins and uniqueness of every seed and computes all seventeen regular-column augmentations per seed. The Ryser checker independently reads the order-19 witness and verifies its integer entries, margins and permanent.

## Replay

From this directory, compile the seed enumerator, the frontier-ordered lift and the independent terminal checker. The lift uses four batch workers. Each batch keeps exact counts, and merging batches checks that repeated keys have the same permanent.

```sh
minc_tmp=$(mktemp -d)
cc -std=c17 -O3 -Wall -Wextra -Werror ../cubic-order34/low_deficient.c -o "$minc_tmp/seed"
c++ -std=c++17 -O3 -Wall -Wextra -Werror -pthread frontier_lift.cpp -o "$minc_tmp/lift"
c++ -std=c++20 -O3 -Wall -Wextra -Werror check_cofactors.cpp -o "$minc_tmp/check"
"$minc_tmp/seed" 10 3 46 > "$minc_tmp/seed.txt"
"$minc_tmp/lift" "$minc_tmp/seed.txt" 470 18 4 > "$minc_tmp/census.txt"
minc_records=$(awk '$1 == 18 && $2 == 470 {print $3}' "$minc_tmp/census.txt")
"$minc_tmp/check" "$minc_tmp/census.txt" 470 "$minc_records"
python3 verify_witness.py order19-witness.txt
```

The [original packed and grouped lift implementations](../cubic-orders18-19/) can use the same seed file, cutoff 470 and final order 18. The ordered lift changes the row order of the cofactor recursion, cancels states whose remaining columns are outside the union of their remaining row supports and evaluates separate batches in parallel. The split loops and normalization preserve the same coverage argument.

## Independent seed and first-lift controls

The independent four-case inverse implementation starts with the unique order-one board and uses a colored incidence graph to compare orbits. Each parallel copy is a separate incidence vertex, and the two deficient lines have fixed distinct colors. Install `pynauty==2.8.8.1` to repeat these two small-order checks using the temporary paths above.

```sh
python3 referee_base.py "$minc_tmp/seed.txt"
"$minc_tmp/seed" 11 3 62 > "$minc_tmp/direct-11.txt"
c++ -std=c++17 -O3 -Wall -Wextra -Werror ../cubic-orders18-19/packed_lift.cpp -o "$minc_tmp/packed"
"$minc_tmp/packed" "$minc_tmp/seed.txt" 62 11 > "$minc_tmp/lift-11.txt"
python3 compare_orbits.py 11 "$minc_tmp/direct-11.txt" "$minc_tmp/lift-11.txt"
```
