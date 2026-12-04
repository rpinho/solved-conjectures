# A two-edge-cut criterion for cubic permanent minimizers

Let $u(n)$ be the least permanent of a nonnegative integer matrix of order $n$ with all row and column sums three. Let $v(n)$ be the corresponding minimum when one marked row and one marked column have sum two. Regard these matrices as bipartite multigraphs, with parallel edge copies counted separately.

For $n\geq39$, set $S_n=854(4/3)^{n-20}$. If a cubic witness of order $n$ has permanent strictly below $135S_n/64$, every minimizer is connected. Every binary minimizer is 3-edge-connected. A nonbinary minimizer has exactly one double edge. Suppressing it gives a simple 3-edge-connected cubic graph, and the inserted edge lies on no four-cycle.

The cutoff applies at orders 51 and 52. The exact witnesses below give upper bounds on $u(n)$. Whether a nonbinary minimizer exists at either order remains open. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Previous order-38 argument](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7416266643).

| Order | Binary witness | Floor of the structural cutoff |
| ---: | ---: | ---: |
| 51 | 13,340,418 | 13,449,696 |
| 52 | 17,906,348 | 17,932,929 |

## Cut estimates

For a subset of vertices, three times the difference of the numbers of row and column vertices equals the difference of the two oriented edge-cut counts. Each component is therefore balanced, one-edge cuts are impossible, and a two-edge cut has one edge in each direction. Its two shores have orders $s\leq t$ with $s+t=n$. Each shore has one deficient row and one deficient column. Write $D_i$ for its perfect matching count and $C_i$ for the matching count after removing the two marked vertices. A full matching crosses both cut edges or neither, so the total is $D_sD_t+C_sC_t$.

Completing the larger shore with an edge at its marked position gives $D_t+C_t\geq u(t)$, and $D_t\geq v(t)$. Put $m_s=\min(D_s,C_s)$. Then
```math
D_sD_t+C_sC_t\geq m_su(t)+(D_s-m_s)v(t)\geq(D_s+m_s/2)v(t).
```
The last step uses $u(t)\geq3v(t)/2$. Also $C_i\geq1$. The added labeled edge belongs to a perfect matching because every regular bipartite multigraph decomposes into perfect matchings by Hall's theorem.

The small-shore census gives the following lower bounds $b_s$ for $D_s+m_s/2$. The third column is the minimum $C_s$ among shores through the displayed $D_s$ cutoff. Above that cutoff, $D_s$ is at least the cutoff plus one. The last two rows also use $C_s\geq1$.

| $s$ | Census cutoff for $D_s$ | Minimum $C_s$ | $b_s$ |
| ---: | ---: | ---: | ---: |
| 2 | 3 | 2 | 4 |
| 3 | 4 | 2 | 5 |
| 4 | 6 | 3 | 7 |
| 5 | 8 | 4 | 9 |
| 6 | 11 | 6 | 12 |
| 7 | 15 | 9 | 16 |
| 8 | 20 | No boards | $43/2$ |
| 9 | 27 | No boards | $57/2$ |

For $s\geq10$ we use $b_s=40(4/3)^{s-10}$ by the deficient recurrence and the known minimum at order ten. Since $t\geq20$, the recurrence gives $v(t)\geq854(4/3)^{t-20}$. The cut score is therefore at least $b_s(3/4)^s S_n$. For $s\geq2$, the least normalized coefficient is $5(3/4)^3=135/64$ at $s=3$. The only remaining two-edge cut has $s=1$ and isolates a double edge. [Voorhoeve's Lemmas 1–2](https://ir.cwi.nl/pub/6832/6832D.pdf) · [Order-ten seed](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7398532493) · [Order-20 lower bound](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990).

## Components and repeated entries

In a disconnected graph, group components into two balanced shores of orders $s\leq t$. The product of their permanents is at least $u(s)u(t)$. The recurrence from $v(1)=2$ gives $u(s)\geq3(4/3)^{s-1}$. Since $t\geq20$, the disconnected bound is at least $(27/8)S_n$.

A triple edge is an isolated component and costs at least $3u(n-1)$. Suppressing a double edge removes its endpoints and joins their remaining neighbors by a new labeled edge. The original permanent is the sum of the core permanent and the count avoiding the new edge. Indeed, a core matching that uses the new edge lifts once, and one that avoids it lifts twice. A second double survives suppression because different double edges have disjoint endpoints. If the core contains a double edge, suppress it again. If it contains a triple edge, separate that component. Either way a nonbinary core has permanent at least $u(n-2)+v(n-2)$. The original permanent is then at least
```math
u(n-2)+v(n-2)+v(n-1)\geq(69/32)S_n.
```
Both the repeat bound and the disconnected bound exceed the criterion. Thus a nonbinary minimizer has exactly one double, with a simple core. Every two-edge cut of that core lifts to one of the original graph. When the inserted edge crosses the cut, place both suppressed vertices on one shore. When it stays inside a shore, place both vertices on that shore. In a simple core neither shore of a two-edge cut can have size one, since a size-one shore would contain a double edge. This proves the connectivity claims. The previously checked four-cycle switch excludes a four-cycle containing the inserted edge. [Four-cycle switch](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7343906937).

## Exact census and replay

The census starts with the order-one deficient board $[2]$, holds the marked labels fixed, and reverses the deficient-row expansion. To see completeness, consider a child of permanent $P$.

- If the marked row uses two distinct regular columns, merging their remnants after row deletion produces a column of sum four. Deleting one of its four labeled copies gives a deficient parent. The four deletion counts sum to $3P$, so some parent is within $\lfloor3P/4\rfloor$. The inverse adds one labeled copy to a regular column at the marked row, then enumerates its two-plus-two splits.
- If the marked row uses two distinct columns including the marked column, the merge yields a cubic parent with permanent $P$. Complete a deficient parent to obtain it, then split its chosen column one-plus-two. At least one labeled deletion in a row of the cubic parent has permanent at most $\lfloor2P/3\rfloor$, so the same parent cutoff suffices.
- If both copies of the marked row use one column, deleting that row and column gives a deficient parent of permanent $P/2$ when the incident column is regular, and a cubic parent of permanent $P/2$ when it is marked. The inverse adds the appropriate repeated column or an isolated double edge.

Sorting the unmarked rows and columns uses only relabelings. Distinct relabelings may remain in the enumeration, but every retained matrix is recounted exactly. The two witness files contain the order, the claimed permanent and one row mask per row, with bit zero denoting column zero. The Python replay checks both margins, the witness permanent, the census and the rational comparisons. The separate C++ replay branches on a vertex of minimum remaining degree.

```sh
python3 check_cuts.py order51-binary.txt order52-binary.txt
c++ -std=c++20 -O3 ../cubic-edge-avoidance/count_matchings.cpp -o /tmp/minc-cut-count
/tmp/minc-cut-count order51-binary.txt order52-binary.txt
```
