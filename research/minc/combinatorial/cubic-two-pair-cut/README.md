# A two-pair cut switch for cubic permanent minimizers

Let $u(n)$ be the least permanent of a nonnegative integer matrix of order $n$ with all margins three. Let $v(n)$ be the least permanent with margins three except for one marked row and one marked column of margin two. For $n\geq39$, put $S_n=854(4/3)^{n-20}$.

If a cubic witness has permanent strictly below $303S_n/128$, every minimum-permanent matrix at that order is connected. Its only possible two-edge cuts isolate a double edge. There are at most two double edges, and suppressing them gives a simple 3-edge-connected graph. This raises the previous cutoff of $9S_n/4$. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Previous cutoff](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7423437723).

## The order-two switch

In the cubic bipartite multigraph, count parallel copies as labeled edges. Suppose a two-edge cut has an order-two shore with rows $(1,1)$ and $(1,2)$, in which the first row and first column meet the cut. Complete the other shore to a cubic graph by inserting a labeled edge $e=ax$ joining its two cut endpoints. Write $D$ and $C$ for the matching counts avoiding and using $e$, respectively. The order-two shore has three matchings internally and two after deleting both marked vertices. A matching crosses a balanced cut either twice or zero times. Thus the original count is $3D+2C$.

In the completed exterior, replace row $a$ by three rows and add two new columns. Connect all three rows to both new columns. Attach the three original incident edge occurrences of $a$ to the three rows, one each, keeping the external column endpoints. All margins are three, and there are two additional vertices per shore. Each matching uses both new columns and exactly one external leg of the new rows. Contracting that leg recovers a matching of the completed exterior, and each such matching has two lifts by assigning the other two rows to the new columns. Labels preserve the argument when some external legs lead to the same column. The replacement has count $2(D+C)$, strictly smaller by $D$. The completed exterior decomposes into three perfect matchings, two of which avoid the labeled copy $e$.

## The stronger cutoff

A cut of size one is impossible because the difference between directed cut counts is three times the bipartition imbalance on a shore. A two-edge cut separates balanced shores, with one cut edge each way. Let the orders be $s\leq t$, and let $D_i,C_i$ count shore matchings before and after deleting its two marked vertices. The total is $D_sD_t+C_sC_t$. Completion by a labeled edge gives $D_i+C_i\geq u(i)$ and $C_i\geq1$. The deficient bound $D_t\geq v(t)$ and Voorhoeve's $u(t)\geq3v(t)/2$ give the lower bound $(D_s+\min(D_s,C_s)/2)v(t)$. Subtract $D_sv(t)$ and bound both nonnegative excesses $D_t-v(t)$ and $C_t$ using the smaller coefficient. Since $t\geq20$, $v(t)\geq S_n(3/4)^s$ by the recurrence $v(m+1)\geq4v(m)/3$. [Voorhoeve's bounds](https://ir.cwi.nl/pub/6832/6832D.pdf) · [Order-20 seed](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990).

- For $2\leq s\leq9$, the deficient-row census finds two exceptions to $D_s+\min(D_s,C_s)/2\geq(303/128)(4/3)^s$. The census cutoff is the floor of the right side minus $1/2$, since $D_s,C_s\geq1$. The order-two exception is eliminated by the switch above. The order-three exception is $K_{3,3}$ minus the marked edge, with counts $(4,2)$. The [three-pair switch](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7423437723) replaces its total $4D+2C$ by $3(D+C)$. If $D\leq C$, the original total is at least $6D\geq6v(n-3)\geq(81/32)S_n$. The [inverse census](https://github.com/rpinho/solved-conjectures/blob/4adbfe297ca07bf1a7b3b8077e2dd431b8107d8e/research/minc/combinatorial/cubic-cut-criterion/README.md) explains coverage and the checker records the cutoffs and record counts.
- For $s\geq10$, write the coefficient as $\min(3D_s/2,(D_s+(D_s+C_s))/2)$. Since $D_s\geq v(s)$ and completion gives $D_s+C_s\geq 3v(s)/2$, this is at least $5v(s)/4$. The exact $v(10)=40$ and the recurrence give a normalized coefficient of at least $50(3/4)^{10}>303/128$. [Deficient order ten](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7398532493).

A disconnected graph splits into two nonempty balanced groups of components. Using $u(s)\geq3(4/3)^{s-1}$ and $u(t)\geq3v(t)/2$ gives a count of at least $(27/8)S_n$. Hence a minimizer under the strict cutoff is connected, and every two-edge cut has a singleton shore, which must contain a double edge.

## Suppression

A triple edge forms a component. Distinct double edges have disjoint pairs of endpoints. If two such pairs are joined by an edge, their union has a two-edge cut or is an isolated component. Both are excluded, so inserted edges join vertices outside all double pairs.

Suppressing a double replaces its length-three path, including the doubled middle edge, by a labeled edge. The permanent drops by the number of matchings avoiding that inserted edge, at least $v(m-1)$ when the graph before suppression has order $m$. Three doubles would therefore give a count at least $u(n-3)+v(n-3)+v(n-2)+v(n-1)\geq(303/128)S_n$.

A two-edge cut of the fully suppressed graph lifts by restoring each suppressed pair on one shore. Restore a pair on the shore containing the corresponding inserted edge if that edge is internal. Either shore works for a crossing inserted edge. If the suppressed graph has a double, at least one copy is inserted, and the two-edge cut at its endpoints lifts with at least two pairs on each shore by restoring that inserted pair there. A triple in the suppressed graph would disconnect it. Thus the core is simple. Every two-edge cut of a simple cubic graph has both shore orders at least two, and lifting again gives a contradiction. The cut balance identity excludes bridges.

## Exact applications

| Order | Binary witness permanent | Floor of $9S_n/4$ | Floor of $303S_n/128$ |
| ---: | ---: | ---: | ---: |
| 59 | 140,837,132 | 143,301,625 | 150,765,251 |
| 60 | 189,074,232 | 191,068,833 | 201,020,335 |
| 61 | 253,421,285 | 254,758,445 | 268,027,114 |
| 62 | 340,134,558 | 339,677,926 | 357,369,485 |
| 63 | 456,164,843 | 452,903,902 | 476,492,647 |
| 64 | 610,772,556 | 603,871,870 | 635,323,530 |

The witnesses certify simple 3-edge-connected cores at all six orders. The displayed witnesses at orders 62–64 meet the new cutoff and exceed the old one. For a minimizer with two doubles, the [previous joint switch](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7424273473) further restricts the two inserted edges to vertex-disjoint edges off all four-cycles. The exact minima and whether these orders admit nonbinary minimizers remain open.

## Replay

Each witness gives its order, permanent and row masks in decimal, with column zero in the least-significant bit. The following commands check the finite shores, test the order-two switch, compare each witness with the rational cutoff and verify each permanent by two methods. The [inverse census](https://github.com/rpinho/solved-conjectures/blob/4adbfe297ca07bf1a7b3b8077e2dd431b8107d8e/research/minc/combinatorial/cubic-cut-criterion/check_cuts.py) and [column-set verifier](https://github.com/rpinho/solved-conjectures/blob/f3265864d0a466ba702c8055d612169609180e3e/research/minc/combinatorial/cubic-edge-avoidance/verify_witness.py) are included under dependencies for standalone replay.

    python3 check_cutoff.py order*-binary.txt
    c++ -std=c++20 -O3 column_count.cpp -o /tmp/minc-two-pair-columns
    /tmp/minc-two-pair-columns order*-binary.txt
    c++ -std=c++20 -O3 count_matchings.cpp -o /tmp/minc-two-pair-count
    /tmp/minc-two-pair-count order*-binary.txt
