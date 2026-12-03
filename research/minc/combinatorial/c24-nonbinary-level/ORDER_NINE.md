# Exact comparison at order nine and margin eight

The binary minimum is **133,496** and the nonbinary minimum is **135,880**. The numerical gap is 2,384. The nonbinary minimum equals $D_9+D_7+2D_6$ and has a single orbit under row and column permutations. The cutoff is attained by a matrix with its leading $3\times3$ block changed from $J_3-I_3$ to $`\mathop{\mathrm{diag}}(2,J_2)`$. All entries outside the leading block agree with $J_9-I_9$. [Binary benchmark](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf#page=7) · [One-double polynomial](NONBINARY_LEVEL.md).

For an integer line $a$ of sum $k=8$, set $W(a)=\prod_j(k-a_j)^{k-a_j}$, with $0^0=1$. From the selected-column capacity lemma applied to $A/k$, a set of $m$ columns excludes a board from the cutoff $T=135880$ if, with $r=9-m$,

```math
(k^9 r!)^k\prod_{i=1}^m W(a_i)>(T r^r)^k k^{8km}.
```

Transposition gives the same test on rows. For each number of selected lines, the test is strongest on the largest available weights. For a column fixed only in its first rows, its smallest possible weight with the given remaining sum is achieved by distributing that sum among the unused cells as evenly as possible. This follows from convexity of $(k-x)\log(k-x)$, with its continuous endpoint convention. Thus applying the test to these lower weights discards no feasible completion. For these parameters the single-line test excludes every entry of size at least four. [Capacity bound, Lemma 2.1](https://yair-lavi.com/publications/zero-diagonal-permanent-minimum/paper.pdf#page=3).

Each orbit has a row-major lexicographic maximum. Its rows and columns are separately in nonincreasing lexicographic order, because a swap correcting an inversion would increase the matrix reading. The first row also lexicographically dominates the decreasing rearrangement of any later row. Moving that row first and sorting columns would otherwise increase the first row. The generator checks that the feasible profiles are ordered compatibly by their weights and decreasing rearrangements. Thus the search can enforce these three conditions and still visit at least one representative from each orbit in the cutoff. The last row is forced by the remaining column sums.

The enumerator divides accepted three-row prefixes by their indices modulo 32. On each branch it extends an exact subset dynamic program that counts weighted assignments of the first $i$ rows to each set of $i$ columns. The recurrence multiplies the new row entry by the count for the smaller assigned column subset and sums over the possibilities. The counts are bounded by $8^9<2^{32}$. The replay checks the full partition and recalculates every returned attaining value by Ryser's formula and by summing over the $9!$ permutations. [Table generator](bounds.py) · [Enumerator](enumerate.c) · [Replay script](replay.py) · [Exact results](exact.log).

All 32 shards finished. They evaluated one binary leaf and 33,357,769 nonbinary leaves. Exactly one nonbinary leaf attained the cutoff. Every orbit at the cutoff has a retained representative, so this proves uniqueness of the minimizing nonbinary orbit. Run `python3 replay.py` from this directory to rebuild and replay the certificate.
