# Exact cubic minimum at order 15

The seed cutoff 44 gives complete lists through 59, 79, 106, 142, 190 and 254 at orders 11 through 16. The smallest cubic completion at order 15 is **286**, attained by a binary matrix. A cubic matrix with permanent at most 286 has an edge deletion of permanent at most 190 by the three-copy average along any row. Thus the complete order-15 deficient list certifies the minimum.

The same search finds a binary deficient board of order 16 attaining the lower bound **254**. Claude Sonnet 5.5's independent replay agrees on both exact values. Direct Ryser sums check both witnesses and their margins. The cubic witness of order 16 has permanent 386 and supplies an upper bound. Its exact cubic minimum remains open in this calculation. [Proof of the reductions](METHOD.md) · [Exact replay and witnesses](order15-lift-output.txt) · [Ryser replay](order15-witnesses.txt) · [Independent output](order15-referee-output.txt).

Use the build commands in the [main replay](README.md), then raise the cutoff by one.

```sh
"$work/base" 10 3 44 > "$work/low10-44.txt"
"$work/lift" "$work/low10-44.txt" 44 16 > "$work/lift-44.txt"
diff -u order15-lift-output.txt "$work/lift-44.txt"
python3 check_lift_witnesses.py "$work/lift-44.txt"
"$work/referee" file 16 44 "$work/low10-44.txt"
```

## Completing the recursion at every cutoff

Claude Opus 5.5 reconstructed the missing cases. For any nonnegative integer cutoff $T$, the complete order-$`n`$ list through $T$ can be reconstructed from the order-$`(n-1)`$ list through $\lfloor 3T/4\rfloor$. Keep the four-copy split from the [original reduction](METHOD.md) and add these three operations.

- If the deficient row has a two in a regular column, deleting that row and column leaves a deficient board of permanent at most $\lfloor T/2\rfloor$. Reverse by adjoining a new row and column with a two at their intersection and a one in the old deficient row and new column.
- If the deficient row has a two in the deficient column, deleting both leaves a cubic board of permanent at most $\lfloor T/2\rfloor$. Its three-copy average gives a deficient seed through $\lfloor 2\lfloor T/2\rfloor/3\rfloor$. Complete the seed and adjoin the one-entry block $[2]$.
- If the deficient row has two ones including one in the deficient column, merging those columns after deleting the row leaves a cubic board of permanent at most $T$. Its three-copy average gives a seed through $\lfloor 2T/3\rfloor$. Complete the seed and split any column into groups of one and two copies. Adjoin a row with a one in each split column.

Each reverse operation preserves membership in the deficient class after relabeling. Filter by the exact permanent at each stage. With the base board $[2]$, starting at order one now suffices for all finite cutoffs. Opus's independent implementation agrees with direct enumeration through order five on this small control.
