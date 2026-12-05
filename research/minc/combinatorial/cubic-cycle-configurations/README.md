# Short-cycle configurations through a suppressed cubic double

For Minc's Conjecture 24 at margin three, consider a nonnegative integer cubic permanent minimizer of order $`n`$. Suppose suppressing a double leaves a simple core and let $`e=st`$ be the edge inserted by the suppression. At orders **59–62**, the edge $`e`$ belongs to at most one four-cycle. Further exclusions involving longer cycles are given below for orders 55–62. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/).

## A bound from distinct edges in the merged column

Delete $`e`$ from the core. The resulting board of order $`j=n-1`$ has deficient row $`s`$ and deficient column $`t`$. The two neighbors $`a,b`$ of $`s`$ are distinct and different from $`t`$. Let $`C`$ be the permanent of this board. To count a cycle through $`e`$ in a configuration, delete $`e`$ from the cycle and orient the remaining path from $`s`$ to $`t`$. After its first column the path must avoid both $`a`$ and $`b`$. The paths in a configuration must have pairwise distinct second edges. They may share other vertices or edges. The test also applies with the shores interchanged.

Suppose $`k`$ such cycles have lengths at most $`2r_1,\ldots,2r_k`$. Denote by $`L_j`$ a certified lower bound for the minimum $`v(j)`$ over order-$`j`$ boards with one row and one column of sum two and all other margins three. Write $`B(j,r)`$ for the earlier distance bound on such boards when their deficient vertices are at distance at most $`2r-1`$. Then

```math
C\geq \left\lceil\frac{(4-k)L_{j-1}+\sum_{i=1}^k B(j-1,r_i-1)}{3}\right\rceil.
```

Expand along $`s`$ by deleting it and merging $`a,b`$. A matching of the merged board uses one labeled edge of the merged column. The matching of the original board is recovered by restoring that edge to its own column and matching $`s`$ to the other column. The merged column has degree four. Delete each of its four labeled edges in turn. The permanent sum of these four deficient children is $`3C`$ because a matching of the merged board survives three deletions.

For each path, choose the child that deletes its second edge. The row reached by the second edge becomes the deficient row. The rest of the path survives, since it avoids both merged columns. It reaches the original deficient column in at most $`2r_i-3`$ edges. The corresponding child therefore contributes at least $`B(j-1,r_i-1)`$. The distinct second edges guarantee that each contribution belongs to a different child in the labeled sum. Parallel edges after the merge may give identical boards and still contribute separately. Every other child contributes at least $`L_{j-1}`$. This refines the earlier single-path use of the same expansion. [Voorhoeve, Section 2](https://ir.cwi.nl/pub/6832/6832D.pdf) · [Distance bound](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7431337104).

In particular, any two distinct four-cycles through $`e`$ automatically meet the path conditions. The two three-edge paths have distinct second edges because that edge determines the first column and next row. Their final column is $`t`$, outside the merged pair.

In a 3-edge-connected core, all four second-edge labels admit some path of the required form. To see this, look at the component of $`t`$ after removing $`s,a,b`$ from the deficient graph. If $`h`$ labels enter this component from $`a,b`$, the internal row and column degree sums are $`3|R|-h`$ and $`3|Q|-1`$. Their equality gives $`h\equiv1\pmod 3`$. The component is separated from the rest of the original core by these $`h`$ edges and $`e`$. The case $`h=1`$ would give a two-edge cut, so $`h=4`$. Each label reaches a row inside the component, which has a path there to $`t`$.

## Exact applications

The seed is $`L_{20}=854`$ and the recurrence is $`L_{j+1}=\lceil4L_j/3\rceil`$. The previous distance bound has $`B(j,1)=\lceil3L_{j-1}/2\rceil`$. For larger $`r`$ it is the minimum of this adjacent bound and $`L_{j-1}+\lceil B(j-1,r-1)/3\rceil`$. The terminal-completion inequality bounds the original permanent below by the minimum of $`4v(n-2)`$ and $`(2+(5+\sqrt7)/9)C`$. The replay uses the strictly smaller rational multiplier $`2849/1000`$. Earlier structural bounds ensure that every hypothetical nonbinary minimizer at orders 55–62 has a single double and a simple core. [Seed](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990) · [Terminal-completion inequality](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7431337104) · [Core structure at 55](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7423437723) · [Core structure at 56–62](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7425971096).

Each row lists upper bounds on the lengths of an excluded cycle configuration with the path conditions above. In particular, the order-59 row with lengths four and six also excludes two four-cycles. The last column gives the rounded-down lower bound for a minimizer having that configuration.

| Order | Cycle lengths | Binary witness | Lower bound |
| ---: | :--- | ---: | ---: |
| 55 | 10, 10, 10 | 43,179,106 | 43,186,982 |
| 56 | 6, 6 | 58,303,849 | 58,396,830 |
| 57 | 6, 6, 6 | 78,223,420 | 78,461,385 |
| 58 | 6, 6, 6, 6 | 105,028,106 | 105,413,772 |
| 59 | 4, 6 | 140,837,132 | 141,616,482 |
| 59 | 4, 8, 12, 14 | 140,837,132 | 140,838,691 |
| 60 | 4, 4 | 189,074,232 | 191,354,940 |
| 60 | 4, 6, 8 | 189,074,232 | 189,176,907 |
| 61 | 4, 4 | 253,421,285 | 255,139,920 |
| 61 | 4, 6, 6 | 253,421,285 | 253,655,592 |
| 62 | 4, 4 | 340,134,558 | 340,186,560 |
| 62 | 4, 6, 6, 6 | 340,134,558 | 340,186,560 |

The exact minima and the existence of binary minimizers at these orders remain open. The witness file gives one line per order containing the order, permanent and decimal row masks, with column zero at the least significant bit. Run `python3 check.py` to check the margins, recalculate the witness permanents by integer column-frontier counting and replay the lower-bound comparisons. The small-board controls count the merged board and all four children directly, including cases where different deletion labels give the same child matrix. [Order-55 witness](https://github.com/rpinho/solved-conjectures/tree/85883cceee05ef18661ff1ef56f929075e609d24/research/minc/combinatorial/cubic-short-cycles) · [Orders 56–62 witnesses](https://github.com/rpinho/solved-conjectures/tree/618e0b763e84fcd02f4ae8a5833f333242399407/research/minc/combinatorial/cubic-simultaneous-cuts).

## Prior art

Voorhoeve's four-child expansion supplies the permanent identity. The previous marked-edge bound used one child corresponding to a shortest path. The new bound uses distinct deletion labels to add contributions from several paths in the same expansion. The catalogue and its references, the arXiv literature on cubic bipartite permanent lower bounds, and the existing Minc discussion yielded no earlier version of this configuration bound. Csikvári's short-cycle improvement applies to vertex-transitive graphs. [Csikvári](https://arxiv.org/abs/1407.5409) · [Minc research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/139).
