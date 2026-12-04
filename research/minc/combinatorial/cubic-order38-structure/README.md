# Cubic permanent bounds at orders 20–22 and structure at order 38

For Minc Conjecture 24, let $u(n)$ denote the minimum permanent among nonnegative integer matrices with all margins three, and let $v(n)$ denote the minimum with one marked row and one marked column of margin two and all other margins three. We get the following intervals and binary upper witnesses.

| Order | Lower bound | Binary witness | Previous upper witness |
| ---: | ---: | ---: | ---: |
| 20 | 1,281 | 1,293 | 1,308 |
| 21 | 1,709 | 1,759 | 1,768 |
| 22 | 2,279 | 2,370 | 2,406 |

At order 38, every minimizer is connected. A binary minimizer is 3-edge-connected. Any nonbinary minimizer has exactly one double edge. Suppressing that edge's endpoints gives a simple 3-edge-connected cubic bipartite graph, with the new edge on no four-cycle. A binary witness has permanent 286,602. The bound of 284,448 for the one-double case leaves integrality at order 38 open.

[Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Previous cubic witnesses](https://github.com/rpinho/solved-conjectures/tree/98238c77631ba0c342846d08d9adef07142b1bab/research/minc/combinatorial/cubic-orders15-22) · [Order-19 deficient minimum](../cubic-deficient-order19/README.md) · [Order-20 deficient lower bound](../cubic-orders19-37/README.md).

## Lower bounds and repeated entries

Count parallel copies separately in the graph of a matrix. Fix a row of a cubic board with permanent $P$. Each matching survives exactly two of the three deletions of labeled edges in that row. The resulting boards have a deficient row and column, so $u(n)\geq\lceil3v(n)/2\rceil$. Delete the marked row of a deficient board and merge the two columns containing its labeled edges when the columns are distinct. When the endpoints are distinct regular columns, the merged column has four edges, and deleting one edge there leaves a smaller deficient board. The four deletions retain each matching of the merged board exactly three times. If the two endpoints coincide, expansion of the marked row gives twice a cubic or deficient permanent. If the endpoints are distinct and one column was marked, the merge gives a cubic board. Together the cases give $v(n+1)\geq\lceil4v(n)/3\rceil$. The cited computations give $v(19)=628$ and $v(20)\geq854$. Also $v(1)=2$. These seeds and the recurrences give the displayed lower bounds. [Voorhoeve, Lemmas 1 and 2](https://ir.cwi.nl/pub/6832/6832D.pdf) · [Detailed four-copy reduction](../cubic-orders19-37/METHOD.md).

A triple edge is an isolated cubic component and gives a lower bound of $3u(37)\geq512{,}007$. To suppress a double edge, delete its endpoints and join their two external neighbors by a new labeled edge $e$. The core stays cubic. A core matching using $e$ lifts once and a matching avoiding $e$ lifts twice. The permanent equals the core permanent plus the permanent after deleting $e$. Different repeated entries share no endpoint at margin three, so if there are two double edges, the second persists in the core. If suppression creates another double edge, the core is also nonbinary. Applying the same suppression inequality to a nonbinary core gives a lower bound of $u(36)+v(36)+v(37)\geq327{,}114$. A triple in the core gives a bound at least as strong, since deleting an edge copy cannot increase a permanent and therefore $v(36)\leq u(36)$. Thus a nonbinary minimizer at order 38 has one double edge and its core is simple. The [four-cycle switch](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7343906937) gives strict descent at fixed order if the new edge belongs to a four-cycle, excluding that case.

## Small cuts

Every component of a cubic bipartite graph is balanced between the two vertex classes. A disconnected order-38 board has permanent at least the minimum of $u(s)u(38-s)$ over $1\leq s\leq19$. The same seeds give a lower bound of 512,007. For any shore, three times its imbalance between vertex classes equals the difference of the two counts of cut edges oriented from row to column. Thus a one-edge cut is impossible and a two-edge cut has one edge of each orientation. Its shores have $s$ and $38-s$ vertices in each vertex class, with one deficient row and one deficient column on each shore.

For shore $i$, let $D_i$ be its permanent and let $C_i$ be the minor at the marked row and column. A perfect matching either avoids both cut edges or uses both. The total is $D_1D_2+C_1C_2$. For $4\leq s\leq19$, the recurrence bounds $v(s)v(38-s)$ below by 288,000. For $s=2,3$, enumerate the smaller shore's pairs $(D_1,C_1)$, put $m=\min(D_1,C_1)$, and bound the total below by $mu(38-s)+(D_1-m)v(38-s)$, since completing the larger shore adds $C_2$ to $D_2$. The resulting bounds are 341,336 and 320,000, respectively. All three cut bounds exceed the witness.

The only remaining two-edge cut can isolate a single row and column joined by a double edge. A binary minimizer therefore has no two-edge cut. In the nonbinary case, every cut of size two in the core would lift to a cut of size two in the original graph. Place the two suppressed vertices on the shore containing the inserted edge if it stays on one side. If the edge crosses, put both vertices on either shore, replacing one crossing edge by one crossing edge. In a simple cubic core each shore of a two-edge cut contains at least three row vertices and three column vertices. One pair cannot give degree two, and with two pairs any unmarked row cannot give degree three. The lifted cut is therefore among the excluded cuts. Suppression preserves connectivity. This proves the 3-edge-connectivity assertions.

## Exact replay

Each witness file lists the order, permanent and row masks. Bit zero labels column zero. The verifier checks all margins and counts perfect matchings recursively on the remaining vertex sets, branching on a row or column with fewest available neighbors. The structural replay enumerates all marked integer shores of sizes two and three, computes their permanents by the defining permutation sum, and applies the displayed bounds with exact integers.

```sh
python3 verify_witness.py order20-binary.txt order21-binary.txt order22-binary.txt order38-binary.txt
python3 structural_bounds.py
```

The order-20 upper witness was obtained by extending an order-19 binary minimizer and applying row-column switches. The order-21 and order-22 witnesses follow the same search from the preceding new witness. The order-38 witness comes from the verified order-37 board by replacing two disjoint edges with edges through a new row and column. These are constructive upper bounds.
