# A cubic integrality criterion for Minc Conjecture 24

Let $u(n)$ be the minimum permanent of an order-$`n`$ nonnegative integer matrix with every row and column sum three. Let $v(n)$ be the minimum with one marked row and one marked column of sum two and all other sums three. For $n\geq3$, **if an order-$`n`$ cubic matrix has permanent at most $18v(n-2)/5$, then every minimizer at that order is binary.** An earlier exact census gives $v(20)\geq854$. The recurrence and the included binary witnesses prove that every cubic minimizer is binary at orders 38 through 44. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Order-20 deficient bound](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990) · [Voorhoeve, Lemmas 1–2](https://ir.cwi.nl/pub/6832/6832D.pdf).

## Suppression

Use the matrix as a cubic bipartite multigraph and distinguish parallel copies when counting perfect matchings. Put $M=v(n-2)>0$. Voorhoeve's inequalities give $v(n-1)\geq 4M/3$ and $u(n-1)\geq 2M$. A triple edge isolates a component and therefore costs at least $3u(n-1)\geq 6M$.

Suppress a double edge by deleting its endpoints and connecting their two external neighbors by a new labeled edge $e=xy$. In the resulting cubic core, write $P$ for the number of perfect matchings through $e$ and $C$ for the number avoiding it. A matching through $e$ lifts once and a matching avoiding it lifts twice. Thus the original count is $P+2C$, with $C\geq v(n-1)$ since deleting $e$ leaves a deficient matrix. If the core is nonbinary, a triple gives permanent at least $3u(n-2)$ and a second suppression gives permanent at least $u(n-2)+v(n-2)$. Each is at least $5M/2$. The original permanent would then be at least $(5/2+4/3)M>18M/5$. This handles parallel edges remaining in the core, including a parallel edge created by suppression. [Double-edge suppression and the earlier order-38 reduction](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7416266643).

## The simple core

Write $a_1,a_2$ for the other neighbors of $y$ and $b_1,b_2$ for those of $x$. Delete $x,y$ to get $H$. Its permanent is $P$. Write $c_{ij}$ for the permanent after deleting $a_i,b_j$ from $H$, and $T$ for the permanent after deleting all four terminals. Expanding the matchings avoiding $xy$ gives $C=\sum_{i,j}c_{ij}$. Adding an edge $a_i b_j$ to $H$ restores those two terminal degrees while leaving the other two marked degrees at two. The augmented graph is eligible for the minimum $v(n-2)$ even when this creates a parallel copy. Its permanent is $P+c_{ij}$, so each $c_{ij}\geq M-P$.

Let $u,v$ be the two suppressed vertices in the original graph. Remove the edges $a_1y$, $xb_1$ and one copy of $uv$, then insert $a_1v$, $ub_1$ and $xy$. Degrees stay three. The inserted edges were absent, and the remaining copy of $uv$ is the only edge at that position. Since the core was simple, the switched graph is binary. Group matchings by the number of outer legs used on each side of the four vertices $x,u,y,v$. With zero legs on each side the switched interior has two matching choices, with one leg on each side it has one choice for each terminal pair, and with two legs on each side it has one choice for all four terminals together. The switched permanent is $2P+C+T$. The same switch works for either choice on each side. [Six-edge switch and alternating-path identity](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7365729564).

Overlay a perfect matching of $H$ with a matching missing all four terminals, in two colors. The terminals are joined by alternating paths, each connecting opposite sides. Swap colors on the path incident to $a_1$. This produces an ordered pair of matchings missing complementary terminal pairs. The overlay and the path from $a_1$ recover the input. Hence $PT\leq c_{11}c_{22}+c_{12}c_{21}$. Also $P>0$, since a cubic bipartite graph decomposes into three perfect matchings and one contains $e$.

The candidate bound $P+2C\leq18M/5$ together with $P+C\geq2M$ and $C\geq4M/3$ gives
```math
\frac25M\leq P\leq\frac{14}{15}M,\qquad \frac43M\leq C\leq\frac85M.
```
In particular $m=M-P>0$. Subtract $m$ from each $c_{ij}$. The four residuals are nonnegative with total $C-4m$, so the sum of their two opposite products is at most $(C-4m)^2/4$. This follows by bounding each product by one quarter of the square of its pair's sum, then adding. Restoring $m$ gives
```math
PT\leq \frac{C^2}{4}-mC+2m^2.
```
Completing the squares gives a positive gap.
```math
P(C-P)-\left(\frac{C^2}{4}-mC+2m^2\right)
=\frac{M^2}{3}-\frac{(C-2M)^2}{4}-3\left(P-\frac{2M}{3}\right)^2
\geq\frac{2M^2}{225}>0.
```
So the switch strictly reduces the permanent of any remaining candidate minimizer. The claim follows. If only a certified positive lower bound $L\leq v(n-2)$ is available, the same argument applies to a witness of permanent at most $18L/5$.

## Exact replay

| Order | Binary witness permanent | Certified cutoff |
| ---: | ---: | ---: |
| 38 | 286,602 | 307,202 |
| 39 | 390,564 | 409,604 |
| 40 | 523,088 | 546,141 |
| 41 | 702,534 | 728,190 |
| 42 | 951,492 | 970,920 |
| 43 | 1,291,336 | 1,294,560 |
| 44 | 1,722,854 | 1,726,081 |

Each witness lists the order, permanent and binary row masks, with bit zero labeling column zero. The checker verifies every margin, counts perfect matchings exactly by column-set dynamic programming, and compares the permanent to the rational cutoff using integer arithmetic.

```sh
python3 check_threshold.py
```

The independent Claude Opus review rebuilt the suppression and switch identities, checked the cofactor bound, and tested the identities by exact enumeration on 1,243 simple-core examples of orders six through nine. Claude Sonnet separately obtained the positive gap by optimizing over the feasible region for the two core counts. The criterion concerns strict descent below a cutoff. The exact cubic minima and the least nonbinary permanents remain undetermined at these orders.
