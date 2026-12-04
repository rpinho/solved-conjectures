# Separation of two marks in a cubic permanent minimizer

Let $`H`$ be a simple cubic bipartite graph with $`m`$ vertices on each shore. Replace two edges $`e,f`$ with disjoint endpoints by paths of length three whose middle edges are doubled. Suppose the resulting graph $`G`$ minimizes the permanent among order-$`m+2`$ nonnegative integer boards with all margins three. Put $`Q=H-\{e,f\}`$. The shortest path in $`Q`$ from either degree-two row vertex to either degree-two column vertex has odd length $`2r-1`$. If $`v(j)`$ is the minimum permanent of order-$`j`$ nonnegative integer boards with one margin two on each shore and all other margins three, then

```math
\mathop{\mathrm{per}}(G)\geq 4v(m)+2v(m-r).
```

This bound excludes distances below **31, 27 and 25** at cubic orders **63, 64 and 65**, respectively, if a minimizer has two doubles. All minimizers at those orders have simple 3-edge-connected cores after suppressing at most two doubles. The new binary witness at order 65 has permanent **817,915,312**. Binary attainment remains open at these three orders.

## Counting matchings through the path

Let $`D`$ count the perfect matchings of $`Q`$. Let $`B_e,B_f,A`$ count matchings of $`H`$ containing exactly $`e`$, exactly $`f`$, or both. Count edges with distinct labels when they are parallel. Restoring one doubled path gives two choices on a matching avoiding its mark and one choice on a matching using it. Hence

```math
\mathop{\mathrm{per}}(G)=4D+2(B_e+B_f)+A.
```

In $`H`$, a different way to add two to the order is to replace one row by three rows adjacent to two new columns, assigning the old row's three labeled edges to separate new rows. Once the leg is fixed, the remaining two new rows can match the two new columns in two ways. This gives a same-order cubic competitor of permanent $`2(D+B_e+B_f+A)`$. Minimality yields $`A\geq 2D`$. Also $`D+B_e`$ and $`D+B_f`$ are the permanents after deleting one mark and hence both at least $`v(m)`$. Thus $`\mathop{\mathrm{per}}(G)\geq4v(m)+2D`$. [Two-mark comparison](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7426705081).

Each component of $`Q`$ contains the same number of deficient vertices on both shores. Indeed, the difference of the degree sums is zero, so the difference in deficiency counts is three times the difference in shore sizes. There are only two deficient vertices per shore in the whole graph. The shortest path therefore exists. It is induced, and no internal vertex is deficient, since it would give a shorter path between opposite deficiencies. Every path vertex has exactly one edge to the exterior, using simplicity of $`H`$.

Pair consecutive path vertices starting with its first edge. Delete the path vertices and, for each pair, add a labeled edge joining the exterior neighbors of its two vertices. This restores the original degree of every exterior vertex, even when several new edges reach the same vertex or are parallel to existing edges. Exactly one deficient vertex on each shore survives, so the new graph has permanent at least $`v(m-r)`$. Lift a matching of the new graph by substituting both exterior legs for every chosen added edge and choosing the internal pair edge for every unchosen added edge. Exterior labels already in $`Q`$ are kept. This is a matching of $`Q`$, and which legs it uses recovers the newly chosen labels. Hence $`D\geq v(m-r)`$.

## Exact applications and checks

Use $`L_{20}=854`$ and $`L_{j+1}=\lceil4L_j/3\rceil`$, so that $`v(j)\geq L_j`$ by Voorhoeve's recurrence. At each order the witness is below $`81\cdot854(4/3)^{n-20}/32`$, so the earlier structural theorem applies. If there are two doubles, the marks are disjoint by the earlier joint switch. At the displayed largest excluded path length, $`4L_{n-2}+2L_{n-2-r}`$ is strictly above the witness. This lower bound increases as the path shortens. [Voorhoeve, Section 2](https://ir.cwi.nl/pub/6832/6832D.pdf) · [Seed bound](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990) · [Structural theorem](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7425971096) · [Disjoint marks](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7424273473) · [Orders 63–64 witnesses](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7425173786).

| Order | Witness permanent | Largest excluded length | Lower bound at that length |
| ---: | ---: | ---: | ---: |
| 63 | 456,164,843 | 29 | 456,612,790 |
| 64 | 610,772,556 | 25 | 611,960,018 |
| 65 | 817,915,312 | 23 | 819,139,542 |

The order-65 board is a one-pair cubic lift of the order-64 board at edges (46, 36) and (56, 61), with indices starting at zero. Its row masks are decimal with column zero in the least significant bit. The lift search used exact column-frontier dynamic programming. The included independent verifier checks all margins and counts by recursive matching on whichever shore has a vertex of smallest remaining degree. The Bregman bound $6^{65/3}<2^{64}$ bounds the permanent of every residual binary board in that recursion, so the unsigned 64-bit sums are exact. The Python replay checks the recurrence, exhaustive labeled simple cubic cores through order five, and literal matching injections on small and seeded larger cases, including cases where the reduced graph has parallel copies and where the original edge deletions disconnect the core.

```sh
python3 check.py
c++ -std=c++20 -O3 count_matchings.cpp -o /tmp/minc-count-path-witness
/tmp/minc-count-path-witness order65-binary.txt
```

The local matching lift is the usual odd-path reduction in matching theory. Kardoš, Máčajová and Zerafa trace the corresponding cubic reduction to Voorhoeve. Here the degree-two endpoints allow several reductions together, and the avoidance bound yields a separation constraint for minimizers. [Three-Cuts are a Charm, proof of Claim 4](https://link.springer.com/article/10.1007/s00493-024-00126-y).

Minc's original question asks for binary attainment at arbitrary equal margins and remains open. [Minc Conjecture 24 and references](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Matching minors and bisubdivision](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i1p36/pdf/#page=4).
