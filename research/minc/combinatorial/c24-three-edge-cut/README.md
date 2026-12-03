# Removing a cubic double by replacing one side of a three-edge cut

Consider a cubic bipartite multigraph with a simple cut made of three labeled edges from rows of a shore to exterior columns. The shore contains $p+1$ rows and $p$ columns, with no parallel edges. Subdivide one of the cut edges using a fresh row, a fresh column and two parallel copies of the middle edge. At $p=3$ and $p=4$, the minimum permanent among same-order binary replacements of the expanded shore is an exact minimum of at most six linear forms. The replacement keeps the exterior and every far endpoint. The exterior may contain parallel edges. The transpose gives the same conclusion for a column-heavy shore.

In particular, when the suppressed core is simple and 3-edge-connected, any such shore of either size admits a binary replacement of no larger permanent. The replacement is strict except for specific profiles and exterior weight ranges below. This removes the double from the shore, so these configurations cannot occur in a permanent minimizer selected to minimize the number of parallel pairs. The unrestricted [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) remains open.

## Exact boundary profiles

Label the marked port 0. Let $(a,b,c)$ be the respective exterior cofactors, obtained by deleting the exterior column incident to the chosen port. Each is positive because every edge copy in a regular bipartite multigraph belongs to a perfect matching. This follows by decomposing the edges into three perfect matchings using Hall's theorem and induction. Coincident far endpoints give equal weights. Exactly one port is used in every perfect matching, since all shore columns must be matched to shore rows and the shore has one more row than column.

Before subdivision let $s_i$ be the permanent of the internal shore with the row touching port $i$ deleted. The three coefficients after subdivision are $(s_0,2s_1,2s_2)$. When the marked port is used, its new row matches out and the old port row must take the new column. When either other port is used, the new row must take the new column using one of its two copies. The same balance rule after replacement gives a linear form in $(a,b,c)$ with one coefficient for each port. Several ports can be assigned to the same new row if their far endpoints are distinct. Call a coefficient triple minimal if no different admissible triple is weakly smaller in all coordinates.

| Columns in the original shore | Minimal triples for the binary replacement |
| --- | --- |
| 3 | $(4,4,4)$ and each permutation of $(3,6,6)$ for which the two ports receiving six have distinct far endpoints |
| 4 | All permutations of $(4,8,8)$ and $(5,6,6)$, for every far endpoint pattern |

For reproducibility, partition the three port labels according to their assigned rows. For a block of $r$ port labels, choose $3-r$ internal columns for its row. The other rows each choose three columns, and can be sorted since they have no distinguished ports. Require every column sum to be three. Reject assigning two ports with the same far endpoint to one row. For each board sum over permutations of the internal columns after deleting the row of the requested port. This enumerates every binary replacement after permuting unnamed rows. The full counts below keep the columns labeled and are before rejecting port coincidences at the far side.

| Internal columns | One block of three | Each of three two-block partitions | Three singleton blocks |
| --- | ---: | ---: | ---: |
| 3 | 1 | 3 | 6 |
| 4 | 1 | 24 | 114 |
| 5 | 22 | 420 | 2,800 |

The input profiles at $p=3$ in the three partition types are $(6,6,6)$, permutations of $(2,4,4)$ and $(3,3,3)$. At $p=4$ they are $(9,9,9)$, permutations of $(3,6,6)$ or $(4,6,6)$, and permutations of $(4,4,4)$ or $(5,4,4)$. The input profile for a shared port row has equal coefficients at those ports. [Exact checker](verify.py) · [Output](exact.log).

## Strict descent and equality

Put $B=b+c$. The signs in this table compare the best admissible replacement with the original expanded shore. If a threshold is an equality, there is a binary replacement tying the original. All expanded profiles absent from the table admit strict descent for all positive exterior weights.

| Original columns | Expanded profile | Strict descent | If the weight of the mark exceeds the threshold |
| --- | --- | --- | --- |
| 3 | $(2,8,8)$ | $a\lt2B$ | Every replacement increases the permanent |
| 3 | $(3,6,6)$ | $a\lt2B$ | The minimum ties if the two unmarked far endpoints are distinct, and increases otherwise |
| 4 | $(3,12,12)$ | $a\lt4B$ | Every replacement increases the permanent |
| 4 | $(4,8,8)$ | $a\lt2B$ | The minimum ties |

For three original columns, the all-four profile attains the strict range and reaches equality at $2B$ for both exceptional profiles. The candidate with coefficient three at the mark, when available, gives the same threshold for $(2,8,8)$ and an unconditional tie for $(3,6,6)$. Putting its three at an unmarked port introduces a larger mark coefficient and can improve only inside the same strict range. Every other input has all three expanded coefficients at least four and one above four, so the all-four profile strictly improves it.

For four original columns, the profile $(4,8,8)$ is best relative to the $(3,12,12)$ boundary at $4B$. Any other candidate has mark coefficient at least five and each other coefficient at least four. At $a\ge4B$ its increase on the mark is at least $2a\ge8B$, which covers its savings. For the $(4,8,8)$ input, $(5,6,6)$ improves below $2B$. Its other permutations require at least two extra units on the mark and save at most $3B$, and placing the four of $(4,8,8)$ elsewhere needs four more units at the mark and saves at most $4B$. The other input profiles admit strict coordinatewise improvement. For original profiles with two ports on a row and the mark on that row, take $(5,6,6)$ with its five at the mark. For the remaining nonexceptional profiles, either $(4,8,8)$ in that order or $(5,6,6)$ strictly improves coordinatewise.

If the suppressed core is 3-edge-connected, the three ports leave distinct rows and reach distinct columns. Indeed, a vertex with two ports can be moved across the cut and leaves a cut of size at most two, with both sides nonempty. The all-three case disconnects the rest of its shore. The resulting input profiles at $p=3,4$ only reach the tie or strict-descent cases. Moving a vertex across the cut works equally on the exterior side, unless the exterior is only a single vertex. In that case all three weights are equal, and the strict inequalities apply. A cut with two coinciding exterior endpoints and one other endpoint always has exterior size greater than one.

## Sharp thresholds with simple exteriors

Use the exterior with two rows and three columns, all six internal entries one, if the three far endpoints are distinct. Its weights are $(2,2,2)$. For the unmarked endpoints coinciding and distinct from the mark, use rows `1011`, `1011`, `0111`, with the marked column first and the shared column second. Its weights are $(2,4,4)$. Every column has its required degree after the ports are joined.

Replace each of the two internal edges into the marked column by a chain of $s$ opened copies of $K_{3,3}$. At each copy remove one edge and connect its two degree-two vertices to the previous and next parts of the chain. A perfect matching uses both joining edges or neither, with local counts two and four, respectively. Balance propagates the state along each chain. When the marked column is deleted both chains are unused. Otherwise exactly one is used. The quotient $a/(b+c)$ is multiplied by $2^s$, and the exterior stays simple. The two initial quotients are $1/2$ and $1/4$, respectively. This realizes the displayed boundaries and strict increase ranges whenever the port incidences permit them. In particular $(2,8,8)$ and $(3,12,12)$ require different far endpoints for the two unmarked ports, because those ports are originally on one row.

## A family outside the terminal component and six-edge criteria

Use these two rectangular cubic shores, with columns indexed from zero. The entries on each line are its internal column neighbors. The first three rows on each side are the ordered port vertices. Transpose the right shore and join the three ports in order. The resulting core has order 11, is simple and 3-edge-connected, and has no four-cycle through the marked first port.

```text
left      right       left replacement
1 2       1 5         0 1
1 3       1 4         2 3
0 2       3 5         2 4
0 1 3     0 1 4       0 1 2
0 2 3     0 2 3       0 3 4
          0 2 4       1 3 4
          2 3 5
```

The original left coefficients are $(5,4,4)$ and the exterior weights are $(13,9,9)$. After subdivision the order is 12 and the permanent is $5\cdot13+8\cdot9+8\cdot9=209$. The displayed binary replacement has the minimizing profile $(5,6,6)$ and permanent 173. Every one of the four six-edge switches at the repeat raises the permanent to 212. In the notation of that switch, the core counts are $P=65$, $C=72$ with single-pair cofactors $(25,11,11,25)$, and $T=10$. The exact replay constructs and counts all four switched matrices, and tests all 528 pairs of core edges for connectivity after deletion. The earlier terminal-component criterion requires a two-edge cut in the core, which is excluded here. A four-edge switch elsewhere may still work. [Six-edge switch](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7365729564) · [Terminal-component criterion](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7368869089).

Replace an exterior row away from the marked edge and its four other incident legs by $K_{3,3}$ with one column deleted. Its three rows each take one of the original row's edges. In every matching count used above, the inserted shore has exactly one port used when the old row was present, and contributes two extensions for each original choice. Some old neighbors can be deleted in a cofactor. Each surviving port still has two extensions and gives the same factor for that minor. Repetition leaves the left shore fixed, increases the order by two each time and doubles every displayed count. It preserves 3-edge connectivity. A cut of size at most two with the new block intact would contract to one in the old graph. A cut splitting the new block contains at least two edges inside $K_{3,2}$. Equality inside that block isolates one port row from the other four vertices. For such a cut to have size two it crosses none of the original edges, so putting the contracted vertex on the side of the two other ports would give a cut of size one in the old graph. The original no-four-cycle assertion follows directly from the cut: a four-cycle using the marked port would need a reverse-direction edge between the two shores, which does not exist. The integer replay also checks the first two enlargements.
