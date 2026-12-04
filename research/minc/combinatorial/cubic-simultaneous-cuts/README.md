# Simultaneous double-edge suppression in cubic permanent minimizers

For order $n$, let $u(n)$ be the minimum permanent of a nonnegative integer matrix with all row and column sums three. Let $v(n)$ be the corresponding minimum with one marked row and one marked column of sum two. Parallel edges are labeled. For $n\geq39$, put $S_n=854(4/3)^{n-20}$.

A cubic witness strictly below $81S_n/32$ forces every minimizer to be connected, with at most two double edges. Its only possible two-edge cuts isolate a double. Suppressing the doubles leaves a simple 3-edge-connected cubic graph. If the witness is also strictly below $4v(n-2)$, every minimizer has at most one double. The prior cut cutoff was $303S_n/128$. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Previous cutoff](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7425173786).

## Simultaneous suppression

Given a cubic core $H$ of order $m$, replace each of $k$ distinct marked edge occurrences by a three-edge path with a duplicated middle edge. Each path has two fresh vertices. A matching of $H$ missing exactly $j$ marked edges lifts in $2^j$ ways. For a used mark the two outer edges are forced. For a missed mark one of its two middle copies is forced up to its label. Conversely, a matching of the expansion uses both outer edges at each path or neither, so it contracts uniquely. This works for intersecting marked endpoints and parallel labels.

For each marked label $e$, let $D_e$ be the permanent of $H-e$. Summing $j$ over core matchings counts $\sum_e D_e$, and $2^j\geq2j$ for every nonnegative integer $j$. Thus the expanded permanent is at least $2\sum_e D_e\geq2kv(m)$. With two marks the exact count is $2(D_e+D_f)+A$, where $A$ is the count through both.

## Excluding larger two-edge cuts

The direction imbalance across a cut equals three times the imbalance between the numbers of row and column vertices on its shore. There are no bridges and every two-edge cut has balanced shores, with one edge crossing in each direction. Let their orders be $s\leq t$. Denote internal permanents and marked cofactors by $D_s,C_s$ and $D_t,C_t$. The cut gives permanent $D_sD_t+C_sC_t$. Inserting one labeled edge between the two marked vertices of either shore completes it to a cubic graph. A decomposition of that graph into three perfect matchings gives $D_i,C_i\geq1$. Voorhoeve gives $D_t\geq v(t)$, $D_t+C_t\geq3v(t)/2$, and $v(t)\geq S_n(3/4)^s$ since $t\geq20$. In particular the original permanent is at least
```math
\left(D_s+\frac{\min(D_s,C_s)}2\right)(3/4)^s S_n.
```
For $s\geq10$, the parenthesis is at least $5v(s)/4$ by the same completion inequalities. Its normalized value is at least $50(3/4)^{10}>81/32$, using $v(10)=40$. [Voorhoeve's recurrence and completion bound](https://ir.cwi.nl/pub/6832/6832D.pdf) · [Deficient order ten](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7398532493) · [Deficient order-20 seed](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990).

For $2\leq s\leq9$, the replay retains every board with $D_s\leq\lfloor (81/32)(4/3)^s-1/2\rfloor$. All other boards pass the cutoff because $C_s\geq1$. The direct row enumeration and inverse deficient lift give the same exceptional profiles. The direct enumeration uses a lexicographic maximum fixing the first row and column within each row and column permutation orbit. Such a maximum has its remaining rows and columns in decreasing lexicographic order, which the code implements by prefix comparisons. The inverse lift uses [the previously checked deficient reduction](https://github.com/rpinho/solved-conjectures/blob/4adbfe297ca07bf1a7b3b8077e2dd431b8107d8e/research/minc/combinatorial/cubic-cut-criterion/README.md).

To handle the exceptions, complete the larger shore. A row replacement by $K_{3,2}$ assigns its three old edge occurrences to separate rows, adds two to the order and doubles the permanent. A second replacement uses $J_4-I_4$ with one column removed. Assign the three old occurrences to the three deficient rows. The gadget adds three to the order and triples the permanent. Every matching uses all internal columns and one leg. Fixing a leg leaves a permanent of two or three respectively. In the second gadget this count is three because the completed board has nine derangements and its three edges in the removed column are symmetric. Both constructions preserve labeled multiplicity even if several legs reach the same exterior column.

Composing the two replacements gives a same-order competitor of count $h(D_t+C_t)$ for each listed profile. If $h=C_s$ the comparison is strict since $D_s>h$. Otherwise, failure of strict descent forces $C_t/D_t\geq(D_s-h)/(h-C_s)$. The last column gives the consequent lower bound on the original permanent in units of $S_n$.

| Smaller order | $D_s$ | $C_s$ | $h$ | Bound if no strict descent |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 3 | 2 | 2 | Strict descent for every exterior |
| 3 | 4 | 2 | 3 | $81/32$ |
| 4 | 6 | 3 | 4 | $243/64$ |
| 5 | 8 | 4 | 6 | $729/256$ |
| 5 | 8 | 5 | 6 | $2187/512$ |
| 6 | 11 | 6 | 8 | $3645/1024$ |

## Structure under the cutoff

A disconnected cubic graph splits into two nonempty balanced groups. The standard bounds $u(s)\geq3(4/3)^{s-1}$ and $u(t)\geq3v(t)/2$ for $t\geq20$ give a product of at least $27S_n/8$. A minimizer below the cutoff is therefore connected and has no two-edge cut with both shores of order at least two.

A triple edge is a component. Distinct double edges have disjoint endpoint pairs. If two such pairs are adjacent, their union either forms a component or defines a forbidden two-edge cut. Thus any three doubles, if present, can be suppressed independently and give three distinct inserted labels on unchanged core vertices. Their expansion counts at least $6v(n-3)\geq6(3/4)^3S_n=81S_n/32$, a contradiction. For two doubles the bound similarly gives $4v(n-2)\geq9S_n/4$.

Suppression preserves connectivity. A two-edge cut of the core lifts by restoring each double to one shore. For an internal inserted edge use its own shore, and for a crossing edge either shore works. A double in the core has an inserted label among its copies, since the original graph had no doubles between surviving vertices. The two-edge cut at the core double therefore lifts with at least two vertex pairs on each shore by restoring that inserted label on its own side. A triple would disconnect the core, which has order at least 37. The core is simple. In a simple cubic graph both shores of a two-edge cut have at least two pairs, so lifting again excludes the cut. Bridges are excluded by the direction imbalance.

## Exact applications and replay

Let $L_{20}=854$ and $L_{m+1}=\lceil4L_m/3\rceil$, so that $v(m)\geq L_m$. Existing binary witnesses give the following strict comparisons.

| Order | Permanent | $4L_{n-2}$ |
| ---: | ---: | ---: |
| 56 | 58,303,849 | 60,545,896 |
| 57 | 78,223,420 | 80,727,864 |
| 58 | 105,028,106 | 107,637,152 |
| 59 | 140,837,132 | 143,516,204 |
| 60 | 189,074,232 | 191,354,940 |
| 61 | 253,421,285 | 255,139,920 |
| 62 | 340,134,558 | 340,186,560 |

At each of these orders every minimizer has a simple 3-edge-connected core after suppressing at most one double. The integer recurrence is needed for the displayed order-62 witness, which exceeds $9S_{62}/4$. Binary attainment and exact minima remain open at these orders. The old cutoff already certified at most one double at order 55. [Prior order-56 witness](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7423437723) · [Orders 57–58](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7424273473) · [Orders 59–62](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7425173786).

    cc -std=c17 -O3 dependencies/low_deficient.c -o /tmp/minc-cut-direct
    python3 check.py /tmp/minc-cut-direct order*-binary.txt

The replay checks both shore censuses, the exact fallback ratios, 120 row replacements and 7,266 marked expansions, including intersecting endpoints and parallel labels. Witness files use decimal row masks with column zero stored in the least significant bit.
