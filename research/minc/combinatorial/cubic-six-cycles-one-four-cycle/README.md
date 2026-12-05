# Six-cycle bounds when the suppressed edge lies on one four-cycle

For Minc Conjecture 24 at cubic margin, suppose an integer permanent minimizer at order $`n`$ has a double whose suppression inserts an edge in a simple cubic core. Suppose that edge lies on exactly one four-cycle. Let $`k`$ be the number of six-cycles through the edge and $`h`$ the number of those six-cycles that also use the edge opposite it in the four-cycle. The two-ended expansion gives the following bounds. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

| Order | Upper bound on weighted count | Binary witness | Lower bound at the next weighted count, rounded down |
| ---: | ---: | ---: | ---: |
| 59 | 0 | 140,837,132 | 141,616,482 |
| 60 | 1 | 189,074,232 | 190,241,692 |
| 61 | 1 | 253,421,285 | 253,655,592 |
| 62 | 2 | 340,134,558 | 340,186,560 |

The weighted count is $`k+h`$. Thus at orders 60 and 61 a six-cycle through the mark cannot contain the opposite edge of the four-cycle. This is a restriction on a hypothetical nonbinary minimizer. The exact minima and binary attainment remain open at these orders.

## The common deletion label

Write $`st`$ for the inserted edge, with row $`s`$ and column $`t`$. Delete it to obtain a deficient board of permanent $`C`$. The neighbors of $`s`$ are columns $`a,b`$ and the neighbors of $`t`$ are rows $`c,d`$. The block between these two neighbor pairs contains exactly one edge. Name it $`ca`$.

Delete $`s`$ and merge its two columns, then delete $`t`$ and merge its two rows. Each merge preserves the permanent by expanding along the degree-two terminal and retaining the original edge labels on the merged vertex. The first merge leaves the neighbors of $`t`$ unchanged. The merged row and column each have degree four and meet at the single label $`ca`$.

Select one of the four incident labels at each merged vertex and delete their union. Each perfect matching in the merged board survives in exactly nine of the 16 children. Each of its incident labels excludes one choice at the corresponding merged vertex, even when the two forbidden choices refer to the same edge. Selecting $`ca`$ twice deletes it once, giving one cubic child. Selecting it exactly once removes two edges at one merged vertex and one at the other. The degree-two vertices are the merged vertex losing two edges and the exterior endpoint of the other deleted label. With two exterior choices, the degree-two vertices are the two exterior endpoints. All 15 children other than the cubic child have one degree-two vertex on each shore and degree three elsewhere.

## Counting adjacent deficient pairs

When both deletion labels are exterior, adjacency of the new deficient vertices corresponds bijectively to six-cycles through $`st`$ that avoid $`ca`$. In the original graph the deleted labels give the second and fourth edges of the alternate five-edge path from $`s`$ to $`t`$. The surviving edge between the deficient vertices gives the third edge. Its multiplicity is one because its endpoints were outside the merged pairs.

Consider a pair that selects $`ca`$ at the merged column and an edge to an exterior column $`y`$ at the merged row. Its deficient vertices are the merged row and $`y`$. They are adjacent exactly when both $`c`$ and $`d`$ had an edge to $`y`$. In that case both ways of choosing the row label give adjacent children, each with a single surviving edge between the deficient vertices. The two ways correspond to the single six-cycle with alternate path $`s,a,c,y,d,t`$. With the shores interchanged, the same argument applies when $`ca`$ is selected at the merged row. Every six-cycle using $`ca`$ uses it as the second or fourth edge of the alternate path, since the neighbor block contains only that edge. The number of adjacent deficient children is therefore $`(k-h)+2h=k+h`$.

Let $`v(i)`$ be the minimum permanent over integer boards of order $`i`$ with one degree-two vertex on each shore and all other degrees three, and let $`L_i`$ be a certified lower bound for it. Put $`q=n-3`$, the child order, and $`w=k+h`$. The cubic child has permanent at least $`\lceil3L_q/2\rceil`$. In an adjacent deficient child, merging along one deficient vertex gives a cubic board of order $`q-1`$. The single edge between the deficient vertices ensures that the other neighbor is distinct and that the merged vertex has degree three. Its bound is $`\lceil3L_{q-1}/2\rceil`$. Summing all child bounds gives

```math
C\geq \left\lceil\frac{\lceil3L_q/2\rceil+(15-w)L_q+w\lceil3L_{q-1}/2\rceil}{9}\right\rceil.
```

## Exact replay and prior art

Use $`L_{20}=854`$ and $`L_{i+1}=\lceil4L_i/3\rceil`$. At the four orders in the table, the earlier terminal-completion comparison bounds the permanent of the original minimizer below by $`\min(4v(n-2),(23+\sqrt7)C/9)`$. The replay uses the smaller rational multiplier $`2849/1000`$. Previous structural and short-cycle results give a single double, a simple core, and at most one four-cycle through the mark. [Seed](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990) · [Terminal comparison](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7431337104) · [Core structure and witnesses](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7425971096) · [Four-cycle bound](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7432292298).

Run `python3 check.py` to verify the exact comparisons, the child margins, the permanent identity and the cycle-to-child count on small graphs. The witness rows are decimal bit masks with column zero at the least significant bit. For separate exact recounts, compile `count_matchings.cpp` and `count_halves.cpp` from the linked earlier package with C++20. Pass each witness line as a separate file to both programs. [Witness counters](https://github.com/rpinho/solved-conjectures/tree/85883cceee05ef18661ff1ef56f929075e609d24/research/minc/combinatorial/cubic-short-cycles).

Voorhoeve gives the individual merge and the cubic and deficient minimum comparisons. The previous two-ended count covers a zero block between the two terminal neighborhoods. The shared label here changes one child to cubic and doubles the adjacent-child contribution of each six-cycle that uses that label. The catalogue references, Minc research discussion and the literature search on cubic matching lower bounds yielded no prior count for this configuration. [Voorhoeve, Section 2](https://ir.cwi.nl/pub/6832/6832D.pdf) · [Zero-block count](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7433174804) · [Csikvári](https://arxiv.org/abs/1407.5409) · [Esperet et al.](https://arxiv.org/abs/1012.2878).
