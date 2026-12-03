# Independent exact check of Minc's Conjecture 24

## Enumeration and orbit coverage

The enumerator compares matrices lexicographically in row-major order. For a fixed row order, sorting the columns in descending lexicographic order maximizes that sequence under column permutations. During construction, the existing row prefix divides the columns into consecutive blocks of equal column prefixes. Appending a row requires descending entries within each block, and equal values refine the block for subsequent rows. The code generates every row satisfying this condition, the previous-row lexicographic upper bound, the row sum, and the column capacity bounds. At the final depth, the total residual column capacity is zero because every one of the `n` rows has consumed exactly `k`.

The program checks each generated prefix for lexicographic maximality among all permutations of its rows and all columns. At each step of that check, the chosen row's entries must be sorted within the blocks tied by the previously chosen rows. The resulting row profile is the greatest attainable next row for that choice. A greater profile proves that the prefix can be improved, a smaller profile rules out that branch, and an equal profile requires considering the remaining rows in the refined blocks. Identical candidate rows can share a branch because exchanging them has no effect. Profiles are fixed-length base-eight numbers, so numeric comparison gives the required lexicographic comparison. In the complete-matrix check, a competing order that ties the first `n − 1` rows necessarily ties the final row, which is fixed by the column sums.

In any full orbit, take the lexicographically greatest matrix. Its rows and columns are each in descending lexicographic order, since swapping any out-of-order pair improves the full matrix. Every initial row prefix of that matrix must also be greatest among its own row and column permutations. Any improvement could be applied to the full matrix by permuting just those initial rows and applying the same column permutation to all rows. The resulting full matrix would be greater. Thus the greatest matrix in every orbit passes each construction constraint and prefix check. Each complete matrix that passes is itself the greatest matrix of its orbit. The row generator produces each such matrix once, so the reported evaluation counts are orbit counts.

## Exact arithmetic and independent checks

For each complete matrix, a subset dynamic program processes the rows in a fixed order for that matrix. Its state records the available columns, which also determines the next row. For each available column, it multiplies that row's entry by the value with the column removed and sums the products. The empty subset has value 1. Reordering rows leaves the permanent invariant. The binary class has every entry at most 1.

Every subset recurrence and intermediate nonnegative sum is bounded by `k^n`, since allowing column reuse would give the product of the corresponding row sums, and restricting the available columns can only decrease it. The independent witness calculation uses Ryser's inclusion-exclusion formula and signed 64-bit integers. Every product of restricted row sums is at most (k^n), so the absolute value of every partial alternating sum is bounded by `2^n k^n`. Even the uniform bound for all supported parameters, `2^12 × 4^12 = 2^36`, fits both arithmetic types.

For all pairs with `1 ≤ n,k ≤ 4`, a separate cell-by-cell generator enumerated all labeled matrices without ordering constraints and used the defining sum over permutations. The validator also enumerated all row permutations of each labeled matrix, sorted the resulting columns, and counted distinct canonical matrices. The defining sum and each of its products are bounded by the same `k^n` bound used for the subset recurrence. Both minima and orbit counts agreed with the reduced search in all 16 cases, including cases where a class is empty. The complete output is in [validation.checked.log](validation.checked.log).

| (n,k) | Labeled binary | Binary orbits | Binary minimum | Labeled nonbinary | Nonbinary orbits | Nonbinary minimum |
|---|---:|---:|---:|---:|---:|---:|
| (1,1) | 1 | 1 | 1 | 0 | 0 | — |
| (1,2) | 0 | 0 | — | 1 | 1 | 2 |
| (1,3) | 0 | 0 | — | 1 | 1 | 3 |
| (1,4) | 0 | 0 | — | 1 | 1 | 4 |
| (2,1) | 2 | 1 | 1 | 0 | 0 | — |
| (2,2) | 1 | 1 | 2 | 2 | 1 | 4 |
| (2,3) | 0 | 0 | — | 4 | 2 | 5 |
| (2,4) | 0 | 0 | — | 5 | 3 | 8 |
| (3,1) | 6 | 1 | 1 | 0 | 0 | — |
| (3,2) | 6 | 1 | 2 | 15 | 2 | 4 |
| (3,3) | 1 | 1 | 6 | 54 | 4 | 8 |
| (3,4) | 0 | 0 | — | 120 | 9 | 16 |
| (4,1) | 24 | 1 | 1 | 0 | 0 | — |
| (4,2) | 90 | 2 | 2 | 192 | 3 | 4 |
| (4,3) | 24 | 1 | 9 | 1984 | 11 | 10 |
| (4,4) | 1 | 1 | 24 | 10146 | 42 | 28 |

The validation run took 0.0495739 seconds.

The evaluation counters also fit in 64 bits for these runs. The count from a four-row job is bounded by the number of sorted multisets of `n − 5` rows chosen from all weak compositions of `k` into `n` entries, since the last row is forced by column sums. Multiplying by the observed job counts gives upper bounds of 130,791,320 at (8,3), 85,511,360,880 at (8,4), 42,365,196,110,160 at (9,4), and 85,572,032,330,681,520 at (12,3).

## Reproduction

Build and run from this directory with an optimizing C++17 compiler. The third argument is the number of worker threads. Work is distributed over disjoint canonical row prefixes. Each worker keeps its own counts, minima, and witnesses, and the final reduction breaks minimum ties by lexicographic matrix order.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -pthread referee.cpp -o referee_checked
./referee_checked validate
./referee_checked 8 3 4
./referee_checked 8 4 8
./referee_checked 9 4 9
./referee_checked 12 3 9
```

## Exhaustive results

Counts give the numbers of matrices evaluated in the two classes. The wall times measure each full invocation, including job generation and the witness check. Runs overlapped, so these timings include contention from other searches. The retained `.discarded.log` files record a trial that omitted the final canonicality check and counted duplicate representatives.

| (n,k) | Binary count | B | Nonbinary count | N | Wall seconds | Log |
|---|---:|---:|---:|---:|---:|---|
| (8,3) | 51 | 33 | 1,680 | 39 | 0.0134996 | [n8k3.checked.log](n8k3.checked.log) |
| (8,4) | 194 | 248 | 1,012,262 | 268 | 21.1315 | [n8k4.final.log](n8k4.final.log) |
| (9,4) | 3,529 | 440 | 30,498,791 | 472 | 733.882 | [n9k4.checked.log](n9k4.checked.log) |
| (12,3) | 56,349 | 113 | 3,155,782 | 137 | 666.735 | [n12k3.checked.log](n12k3.checked.log) |


## Attaining matrices

All witnesses have the required row and column sums. The permanent shown for each witness agrees with the subset dynamic program, Ryser's inclusion-exclusion formula, and a separate direct sum enumerating permutations with nonzero products.

### (8,3)

Binary witness (Ryser permanent 33)

```text
1 1 1 0 0 0 0 0
1 0 0 1 1 0 0 0
1 0 0 0 0 1 1 0
0 1 0 1 0 1 0 0
0 1 0 0 1 0 0 1
0 0 1 0 1 0 1 0
0 0 1 0 0 1 0 1
0 0 0 1 0 0 1 1
```

Nonbinary witness (Ryser permanent 39)

```text
2 1 0 0 0 0 0 0
1 0 1 1 0 0 0 0
0 1 1 0 1 0 0 0
0 1 0 0 0 1 1 0
0 0 1 0 0 1 0 1
0 0 0 1 1 0 0 1
0 0 0 1 0 0 1 1
0 0 0 0 1 1 1 0
```

### (8,4)

Binary witness (Ryser permanent 248)

```text
1 1 1 1 0 0 0 0
1 1 1 1 0 0 0 0
1 1 0 0 1 1 0 0
1 1 0 0 0 0 1 1
0 0 1 0 1 1 1 0
0 0 1 0 1 0 1 1
0 0 0 1 1 1 0 1
0 0 0 1 0 1 1 1
```

Nonbinary witness (Ryser permanent 268)

```text
2 1 1 0 0 0 0 0
1 0 0 1 1 1 0 0
1 0 0 1 0 0 1 1
0 1 1 1 1 0 0 0
0 1 0 1 1 1 0 0
0 1 0 0 1 0 1 1
0 0 1 0 0 1 1 1
0 0 1 0 0 1 1 1
```

### (9,4)

Binary witness (Ryser permanent 440)

```text
1 1 1 1 0 0 0 0 0
1 1 1 0 1 0 0 0 0
1 0 0 1 0 1 1 0 0
1 0 0 0 1 0 0 1 1
0 1 0 1 0 1 0 1 0
0 1 0 0 1 0 1 0 1
0 0 1 0 0 1 1 1 0
0 0 1 0 0 0 1 1 1
0 0 0 1 1 1 0 0 1
```

Nonbinary witness (Ryser permanent 472)

```text
2 1 1 0 0 0 0 0 0
1 0 0 1 1 1 0 0 0
1 0 0 1 0 0 1 1 0
0 1 1 0 1 0 0 0 1
0 1 0 1 1 1 0 0 0
0 1 0 0 1 0 1 1 0
0 0 1 1 0 0 1 0 1
0 0 1 0 0 1 0 1 1
0 0 0 0 0 1 1 1 1
```

### (12,3)

Binary witness (Ryser permanent 113)

```text
1 1 1 0 0 0 0 0 0 0 0 0
1 0 0 1 1 0 0 0 0 0 0 0
1 0 0 0 0 1 1 0 0 0 0 0
0 1 0 1 0 0 0 1 0 0 0 0
0 1 0 0 0 1 0 0 1 0 0 0
0 0 1 0 1 0 0 0 0 1 0 0
0 0 1 0 0 0 0 1 0 0 1 0
0 0 0 1 0 0 1 0 1 0 0 0
0 0 0 0 1 0 0 1 0 0 0 1
0 0 0 0 0 1 0 0 0 1 0 1
0 0 0 0 0 0 1 0 0 0 1 1
0 0 0 0 0 0 0 0 1 1 1 0
```

Nonbinary witness (Ryser permanent 137)

```text
2 1 0 0 0 0 0 0 0 0 0 0
1 0 1 1 0 0 0 0 0 0 0 0
0 1 0 0 1 1 0 0 0 0 0 0
0 1 0 0 0 0 1 1 0 0 0 0
0 0 1 0 1 0 0 0 1 0 0 0
0 0 1 0 0 0 0 0 0 1 1 0
0 0 0 1 0 0 1 0 1 0 0 0
0 0 0 1 0 0 0 0 0 1 0 1
0 0 0 0 1 0 1 0 0 1 0 0
0 0 0 0 0 1 0 1 1 0 0 0
0 0 0 0 0 1 0 0 0 0 1 1
0 0 0 0 0 0 0 1 0 0 1 1
```

VERDICT: N > B at (9,4): YES; N > B at (12,3): YES
