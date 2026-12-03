# Fixed-exterior binary replacement can fail at a cubic three-edge cut

A double created by subdividing one port of a simple cubic bipartite shore can always be removed by a same-order binary replacement of that shore when it has five, seven, or eight internal columns and the suppressed core is simple and 3-edge-connected. The replacement keeps the exterior and all three far endpoints. At six internal columns there is a simple 3-edge-connected core of order 32 for which subdivision gives permanent 389,392 and the best fixed-exterior binary replacement gives 390,844. The comparison persists in an infinite family. The minimization here is over replacements of the specified shore. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) remains open.

## Boundary coefficients

Take a bipartite shore with `p+1` rows and `p` columns in a simple cubic core, all three cut edges going from its rows to exterior columns. In a perfect matching, the internal columns take `p` rows, leaving exactly one port in use. For port `i` let `s_i` be the permanent of the square internal shore with its port row removed, and let `w_i` count exterior matchings after deleting its far column. The weights are positive by Hall's theorem applied to the regular graph and the consequent decomposition into three perfect matchings. Mark port zero and write `(a,b,c) = (w_0,w_1,w_2)`.

Subdivide port zero with a new row, a new column, and a double edge between those vertices. If port zero is used, the old port row must take the new column. If either other port is used, the new row takes one of the two copies. The expanded permanent therefore has coefficient triple `(s_0,2s_1,2s_2)` against `(a,b,c)`. A replacement has `p+2` rows and `p+1` internal columns and is binary on the shore and its ports. Its coefficients come from the same row deletion rule.

When the exterior has more than one vertex, the three ports have distinct endpoints on each side. Indeed, moving a vertex that meets two ports across the cut would give a cut of size at most two. For the same reason a vertex meeting all three ports would disconnect a nonempty remainder. Adding one cap vertex at the far end of the three ports of either shore produces a 3-edge-connected graph. A cut of size at most two of that cap graph, on its side avoiding the cap vertex, would survive upon replacing that vertex by the full other shore. These conclusions also apply to a column-heavy shore after transposing.

## Exact regions

Here `B=b+c`. In each row the closed constraints describe all positive weights for which there is no strictly improving replacement at that source profile. Interchanging the last two coordinates of a listed six-column profile interchanges `b` and `c` in its constraints. Every other profile, and every positive weight outside the listed regions, gives strict descent. At six columns all replacements strictly increase the permanent in the interior of each region and the optimum ties on its boundary. In the other sizes the optimum ties throughout each listed region.

| Original internal columns | Expanded coefficients | Region without strict descent |
| --- | --- | --- |
| 5 | `(5,12,12)` | `max(2b+3c/2,3b/2+2c) ≤ a ≤ 4B` |
| 6 | `(7,16,18)` | `b ≥ c` and `2b+3c ≤ a ≤ 8b+6c` |
| 6 | `(7,16,20)` | `b ≥ 3c` and `2b+4c ≤ a ≤ 8b+4c` |
| 6 | `(8,14,18)` | `2b+6c ≤ a ≤ 3b−c` |
| 6 | `(8,14,20)` | `2b+8c ≤ a ≤ 3b−3c` |
| 7 | `(9,24,24)` | `2B ≤ a ≤ 8B` |
| 8 | `(12,36,36)` | `4B ≤ a ≤ 6B` |
| 8 | `(14,28,28)` | `5B/3 ≤ a ≤ 4B` |

With a single exterior vertex, all three weights equal one and the replacement must put all ports on distinct rows. The old and new minimum coefficients summed over the ports, in order of original size five through eight, are 28 and 24, 39 and 33, 54 and 42, and 70 and 60. Thus there is strict descent at every one of these sizes in the single-vertex case.

## Exact enumeration and checks

Partition the labeled ports among rows in the five possible ways. For each occupied row use precisely three internal ones minus its number of ports. All other rows have three internal ones. Fill the rows subject to each column having three ones. Rows without ports and the columns can be permuted freely. The lexicographically largest board in any orbit, read across rows with the port rows first, has decreasing row masks among the unnamed rows and decreasing columns when read top to bottom. A swap of an inverted adjacent pair of unnamed rows or columns otherwise increases the board. The enumeration imposes both conditions as it fills the rows, by restricting the next row only within blocks of columns with equal prefixes. It needs at least one representative of each orbit and may retain several.

For the source, attach the cap to the three named rows and reject a graph if deleting any edge leaves a disconnected graph or a bridge. For the replacement, permit all five patterns at distinct far endpoints and only distinct port rows when there is one far endpoint. Each minor permanent is an integer sum over assignments of the remaining rows, one column at a time.

| Internal columns | Boards across the five patterns | Distinct capped source triples |
| --- | ---: | ---: |
| 5 | 63 | 13 |
| 6 | 342 | 47 |
| 7 | 2,208 | 198 |
| 8 | 16,177 | 788 |
| 9 | 132,866 | |

A replacement with componentwise greater or equal coefficients than another is redundant in positive weights. If a source survives the test for a strict coordinatewise improvement, intersect the half-planes `(replacement − source) · (a,b,c) ≥ 0` for all remaining profiles on the simplex `a+b+c=1`. The checker uses rational vertices and compares the resulting polygons with those obtained from the displayed regions. It checks whether a polygon contains positive weights by averaging its vertices. If the average has a zero coordinate, every point in the polygon does. The test keeps ties because a weakly improving binary result still removes a double. In the six-column regions the source is absent from the minimizing frontier, so a replacement can tie only on a bounding line. Each region is two-dimensional and every interior point has strictly positive gap. The other rows contain the source itself as a binary profile.

## A 3-edge-connected obstruction

Use the following row masks, with columns numbered from zero and the least significant bit representing column zero. The outside seed is written before transposing it. Its first three rows become the three far columns.

| Piece | Row masks |
| --- | --- |
| Original left shore, ports on rows 0, 1, 2 | `48 12 10 52 35 25 7` |
| Transpose of the exterior seed | `96 80 12 82 44 41 19 7` |
| Two identical nine-row blocks | `273 7 194 56 296 196 132 259 48` |
| Optimal binary replacement, ports on rows 0, 1, 1 | `96 16 104 70 37 25 19 14` |

In the exterior seed, replace the two internal edges into far column zero together. Connect their old row ends, in row order, to columns 3 and 6 of the first block. Connect rows 6 and 8 of each block to columns 3 and 6 of the next, or to far column zero if the block is last. The seed cofactors are `(18,13,10)`. The block has 40 perfect matchings if both links on each side are unused. If one incoming link is used, one outgoing link must be used, with counts 4 and 18 in one order or the other. When the chosen exterior cofactor deletes far column zero, every link is unused. Otherwise exactly one link is used at each interface, and it contributes 22 extensions per block. With two blocks the exterior weights are `(28800,6292,4840)`.

The left shore has `(s_0,s_1,s_2)=(7,8,9)`. Its expanded coefficients `(7,16,18)` are strictly inside the failure region, and direct frontier minimization finds `(7,17,17)` attains the best binary value. The exact replay verifies the three incidence matrices, the exterior weights, all 4,560 pairs of removed core edges, and the full permanents 295,496 before subdivision, 389,392 after subdivision, and 390,844 after binary replacement.

To generate the infinite family, replace any degree-three exterior row by the three rows of a complete bipartite graph with two internal columns, giving one old edge to each new row. Every choice at the original row has two matching extensions, including in each exterior deletion minor. The weights and all expanded and replacement permanents double. The substitution preserves 3-edge connectivity. A cut splitting the inserted block uses at least two of its internal edges. With exactly two it isolates one of its three port rows inside the block. If there are no additional crossing edges, putting the old vertex on the side of the other two port rows yields a cut of size one in the old core. A cut keeping the inserted block intact contracts without changing size.

## Replay

Run these commands in this directory.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror profiles.cpp -o profiles
./profiles > exact.log
python3 weights.py
python3 witness.py
```

[Prior art](PRIOR_ART.md) · [Independent referee](REFEREE.md)
