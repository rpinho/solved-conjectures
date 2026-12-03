# Exact permanent minima at order eight

Among order-eight nonnegative integer matrices of common margin six, the minimum permanent is **4,738** for binary matrices and **4,888** for nonbinary matrices. At margin seven, those minima are **14,833** and **15,186**. At each margin the nonbinary minimum has one orbit under independent row and column permutations, and its representative has exactly one entry equal to two and all other entries binary. The strict gaps complete order eight of Minc Conjecture 24 together with the earlier margins. The all-order conjecture remains open. [List statement and prior cases](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Margin four](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7342596501) · [Margin five](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7344714167) · [Published binary minima, Table 1](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf#page=7).

| Margin | Binary minimum | Nonbinary minimum | Gap | Binary leaves evaluated | Nonbinary leaves evaluated |
| --- | ---: | ---: | ---: | ---: | ---: |
| 6 | 4,738 | 4,888 | 150 | 155 | 34,274,265 |
| 7 | 14,833 | 15,186 | 353 | 1 | 139,256 |

## Finite search and pruning

Write $k$ for the margin, let $A$ be an integer board, and use $T=4888$ at margin six and $T=15186$ at margin seven. Explicit attaining boards lie in both sublevels. For a row or column $a$ of sum $k$, define its integer weight $W(a)=\prod_j(k-a_j)^{k-a_j}$ with $0^0=1$. On $A/k$, Lemma 2.1 of Lavi gives a permanent lower bound for any $m$ selected columns, where $1\le m<8$. Transposition gives the same bound on selected rows. For $r=8-m$, the selected lines exclude $A$ from the sublevel when

```math
(k^8 r!)^k\prod_{i=1}^{m} W(a_i) > (T r^r)^k k^{7km}.
```

Each line has $\sum_j(k-a_j)=7k$, which gives the denominator in this comparison after raising the bound to power $k$. For a given $m$, the $m$ largest weights give the strongest test among the lines considered. Using single lines excludes every entry above three at either cutoff. [Lavi, Lemma 2.1](https://yair-lavi.com/publications/zero-diagonal-permanent-minimum/paper.pdf#page=3).

For the row test, use the rows fixed so far. For the column test, retain the entries fixed so far and distribute each column's remaining sum as evenly as possible among its unfilled slots. This gives a lower bound on its actual weight, since the sum of the convex function $(k-x)\log(k-x)$ on integer entries of given sum is minimized by balancing the entries. The same inequality then excludes any extension when it holds for the lower weights. The Python generator evaluates every comparison as an integer inequality and encodes the results by multiplicity of line profiles.

The row-major lexicographic maximum of an orbit has rows and columns in nonincreasing lexicographic order. A pair out of order could be swapped to make the matrix larger at its first changed entry. Each column tie in a prefix is resolved by the next entry. A maximum's first row also dominates the sorted entries of any row. Moving that row first and sorting columns by its entries would otherwise increase the first row. For these two margins the generator checks that the surviving profile IDs have the same ordering as the corresponding sorted rows. These tests preserve at least one representative per orbit. The recorded leaf counts count representatives and may count multiple leaves from an orbit.

The search distributes complete three-row prefixes by their index modulo the shard count. Every worker generates the same prefixes in the same order before the split. Each worker evaluates its surviving full boards by exact subset dynamic programming. For a set $S$ of $t$ columns, the weight for the first $t$ rows is the sum over $j\in S$ of $a_{t,j}$ times the weight for $`S\setminus\{j\}`$ and the first $t-1$ rows. All numbers in this recurrence are bounded by $7^8$.

## Replay

Run `python3 replay.py --jobs 8` from this directory with a C17 compiler available as `cc`. The script regenerates the weight tables, rebuilds the solver, checks all 96 margin-six shards and all 32 margin-seven shards, and verifies each reported shard witness by both Ryser's formula and a direct sum over all $8!$ permutations. The log includes attaining matrices for each class. There is one attaining nonbinary leaf at each margin. Every minimizing orbit has a surviving representative, so the single leaf at each margin certifies the uniqueness assertion. [Solver](enumerate.c) · [Table generator](bounds.py) · [Replay script](replay.py) · [Exact output](exact.log).
