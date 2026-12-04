# A switch for three-pair shores of cubic two-edge cuts

Let $u(n)$ be the minimum permanent of a nonnegative integer matrix of order $n$ with every margin three. Let $v(n)$ be the corresponding minimum when one marked row and one marked column have margin two. Matrix entries count labeled edges of a bipartite multigraph. Both minima allow disconnected graphs.

For $n\geq39$, write $S_n=854(4/3)^{n-20}$. If a cubic witness has permanent strictly below $9S_n/4$, every minimizer is connected and every two-edge cut of a minimizer isolates a double edge. There are at most two doubles, and suppressing them gives a simple 3-edge-connected graph. If the witness has permanent strictly below $69S_n/32$, a nonbinary minimizer has exactly one double edge and its inserted edge lies on no four-cycle.

| Order | Exact binary witness | Floor of $69S_n/32$ | Floor of $9S_n/4$ |
| ---: | ---: | ---: | ---: |
| 53 | 24,061,936 | 24,441,918 | 25,504,610 |
| 54 | 32,363,234 | 32,589,224 | 34,006,147 |
| 55 | 43,441,918 | 43,452,299 | 45,341,529 |
| 56 | 58,303,849 | 57,936,399 | 60,455,373 |

The single-double conclusion applies at orders 53 through 55. The cut and two-double conclusions also apply at order 56. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) remains open, including whether any of these orders has a nonbinary minimizer.

## The switch

Suppose a two-edge cut has a shore isomorphic to $K_{3,3}$ minus the edge between its marked vertices. Let $D$ be the perfect matching count of the other shore and $C$ the count after deleting its marked vertices. The original count is $4D+2C$. Complete the other shore to a cubic graph $H$ by inserting a labeled edge $e=ax$ from row vertex $a$ to column vertex $x$. Select any different labeled edge $f=ay$ at $a$, allowing $x=y$.

Start with the disjoint union of $H$ and a fresh $K_{3,3}$. Remove $e,f$ and two disjoint edges $bu,cv$ of the copy of $K_{3,3}$. Insert $au,av,bx,cy$. This preserves order and every margin. A perfect matching that stays within both parts consists of a matching of $H$ avoiding both $e,f$ and one of three internal matchings of the new gadget.

Every other matching crosses once in each direction, because the two outgoing edges share $a$. The incoming edge $bx$ or $cy$ determines whether to contract the crossing to $e$ or $f$. For $bx$, the outgoing edge $au$ leaves a two-by-two gadget missing one edge, with one matching. The outgoing edge $av$ leaves an intact two-by-two gadget, with two matchings. The same counts hold with the roles exchanged for $cy$. These categories retain the labels when $x=y$. Thus every matching of $H$ has exactly three lifts, and the new count is $3(D+C)$.

If $D>C$, the switch gives strict same-order descent. If $D\leq C$, the original count is at least $6D\geq6v(n-3)\geq(81/32)S_n$. This also covers equality at $D=C$ under the claimed cutoff.

## The cut criterion

For a two-edge cut in a cubic bipartite multigraph, the difference between its two directed edge counts is three times the order imbalance. The cut therefore crosses once in each direction and has balanced shores. Write $s\leq t$ for their orders and $D_i,C_i$ for their two matching counts. Restoring a labeled edge at the marked position gives $D_t+C_t\geq u(t)$. The edge lies in a perfect matching by the matching decomposition of regular bipartite multigraphs, so every $C_i\geq1$. Together with $u(t)\geq3v(t)/2$ and $D_t\geq v(t)$ this gives
```math
D_sD_t+C_sC_t\geq \left(D_s+\tfrac12\min(D_s,C_s)\right)v(t).
```

Since $s+t=n$ and $n\geq39$, the larger shore satisfies $t\geq20$. The lower bound $v(20)\geq854$ and Voorhoeve's recurrence give $v(t)\geq S_n(3/4)^s$. For $s\geq10$, the bound $v(10)=40$ similarly gives $D_s(3/4)^s\geq40(3/4)^{10}>9/4$.

For $2\leq s\leq9$, put $T_s=(9/4)(4/3)^s$. Only $D_s\leq\lfloor T_s-1/2\rfloor$ needs enumeration, since $C_s\geq1$. The relevant integer cutoffs in order are 3, 4, 6, 8, 12, 16, 21, and 29. The inverse deficient-row census checks every board through these cutoffs. The only board with $D_s+\min(D_s,C_s)/2<T_s$, up to relabeling fixing the marked positions, is the order-three board of the switch above. Its counts are $(4,2)$. The previous census describes why its inverse lifts cover all eligible boards. [Previous proof and replay](../cubic-cut-criterion/README.md).

Thus every cut with $s\geq2$ either forces permanent at least $9S_n/4$ or admits strict descent. A cut at $s=1$ isolates a double edge. A one-edge cut is impossible by the same order-balance identity. For a disconnected graph, group components into two nonempty balanced parts and apply $u(s)\geq3(4/3)^{s-1}$ and $u(t)\geq3v(t)/2$ to get a permanent of at least $(27/8)S_n$.

## Repeated entries and the suppressed graph

A triple edge is an isolated component. The pairs of endpoints of different doubles are disjoint, and an edge between two such pairs would give a two-edge cut of shore order two or an isolated component of order two. Thus the free neighbors of each double lie outside all double pairs. Suppression replaces the path through a double by one labeled edge and preserves connectedness.

The permanent before suppression is the permanent after plus the matching count that avoids the added edge. At order $m$ the latter is at least $v(m-1)$. If there are three doubles, suppressing any three in succession gives
```math
\mathop{\mathrm{per}}(G)\geq u(n-3)+v(n-3)+v(n-2)+v(n-1)\geq \frac{303}{128} S_n.
```
This exceeds $9S_n/4$. Similarly, two doubles force permanent at least $u(n-2)+v(n-2)+v(n-1)\geq(69/32)S_n$.

Any two-edge cut in the fully suppressed graph lifts to the original graph. Restore both vertices of each suppressed pair on the same shore. For an inserted edge internal to a shore, restore them on that shore. For an inserted edge crossing the cut, either side preserves the cut size. A double in the suppressed graph must contain an inserted edge, since all original doubles were removed. The two-edge cut isolating its endpoints then lifts to a cut with both shores of order at least two, because at least one suppressed pair is restored into the smaller shore. A triple is impossible by connectedness and the suppressed order of at least 37. This proves simplicity. Every two-edge cut of a simple cubic graph already has both shores of order at least two and is therefore excluded by lifting. The balance identity excludes bridges. In the one-double case the earlier four-cycle switch excludes a four-cycle containing the inserted edge. [Four-cycle switch](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7343906937).

## Replay

The four witness files give the order, the count and a row mask for each row. Bit zero represents column zero. The replay checks margins and exact permanents, enumerates the small shores, checks both rational cutoffs and tests the switch over every cubic labeled multigraph through order three.

```sh
python3 check_switch.py order53-binary.txt order54-binary.txt order55-binary.txt order56-binary.txt
c++ -std=c++20 -O3 ../cubic-edge-avoidance/count_matchings.cpp -o /tmp/minc-switch-count
/tmp/minc-switch-count order53-binary.txt order54-binary.txt order55-binary.txt order56-binary.txt
```

[Voorhoeve's Lemmas 1–2](https://ir.cwi.nl/pub/6832/6832D.pdf) · [Order-ten seed](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7398532493) · [Order-20 lower bound](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990) · [Standard two-edge-cut factorization](https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/html/LIPIcs.MFCS.2026.11/LIPIcs.MFCS.2026.11.html).
