# Removing a cubic double by replacing either shore

Take a simple 3-edge-connected cubic bipartite graph and a three-edge cut with nontrivial shores. Subdivide one cut edge with two new vertices joined by a double edge. A binary replacement absorbs the new vertices into either shore and may change its internal edges and reassign the three port edges. The opposite shore and the three far endpoints stay fixed.

If both shores originally have two through ten internal columns, measured after transposing the column-heavy shore, at least one choice strictly decreases the permanent. A nine-column shore always admits a weak decrease for any fixed exterior in this core class. A ten-column shore can fail, as an order-37 example shows. Replacing the opposite shore gives strict descent in that example and in the earlier order-33 obstruction. The unrestricted conjecture remains open. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

## Comparing the two choices

The difference between the numbers of cut edges leaving the two color classes on a shore is three times the difference of the class sizes. For a cut of size three the edge counts must be three and zero. Each shore has one more vertex of the color carrying the cut. A vertex meeting at least two ports could move across the cut and leave a cut of size at most two, so nontrivial shores have distinct port endpoints. Joining the three ports of one shore to a cap vertex gives a simple 3-edge-connected cubic graph. A cut of size at most two in that cap graph would lift to the original core by putting the other shore on the side containing the cap.

Number the ports $0,1,2$, with port zero subdivided. Let $s_i$ count matchings of the first shore after deleting the endpoint of port $i$, and let $t_i$ count matchings of the opposite shore after deleting its endpoint. The counts are positive because every edge of a regular bipartite graph occurs in some perfect matching. A matching of the whole board uses exactly one port. It has one extension across the new pair when it uses port zero, and two choices of the middle edge otherwise. The expanded permanent is

```math
P=s_0t_0+2s_1t_1+2s_2t_2.
```

The best binary replacement on either side minimizes $q\cdot w$ over its available profiles $q$, where $w$ is the other side's cofactor triple. The expanded profile on the first side is $(s_0,2s_1,2s_2)$, and on the second side it is $(t_0,2t_1,2t_2)$.

The exact comparison at sizes two through ten shows that if the expanded profile $u$ has no strictly improving replacement at positive exterior weights $w$, then

```math
2u_0\lt u_1+u_2,\qquad w_0\ge w_1+w_2.
```

If strict descent failed on both sides, the first inequality from one side would give $s_0<s_1+s_2$ and the second inequality from the other would give $s_0\ge s_1+s_2$. The contradiction gives strict descent on at least one side, including when one side alone has a strict obstruction.

## Nine- and ten-column shores

Set $B=b+c$ for the positive exterior triple $(a,b,c)$. These are all nine-column regions without strict descent. Each listed expanded triple is attained by a binary replacement, so the optimum ties throughout its region.

| Expanded profile | Range without strict descent |
| --- | --- |
| $(16,52,52)$ | $6B\le a\le 8B$ |
| $(17,46,46)$ | $2B\le a\le 6B$ |
| $(18,44,44)$, $(19,42,42)$, $(20,40,40)$ | $a=2B$ |

There are three tie profiles and 72 profiles with regions of increase at ten columns. In the first three rows the optimum ties throughout the range. In the other four rows and their reflections, every replacement strictly increases the permanent in the interior and the optimum ties on the boundary. Reflection interchanges $b,c$ and the last two coordinates of the profile.

| Expanded profile | Possible $d$ | Range without strict descent |
| --- | --- | --- |
| $(21,76,76)$ | | $4B\le a\le 20B/3$ |
| $(22,72,72)$ | | $a=4B$ |
| $(24,64,64)$ | | $7B/2\le a\le 4B$ |
| $(25,60,d)$ | $62,66,68,72,76,84$ | $3b+(d-57)c\le a\le 4b+(64-d)c$ |
| $(26,56,d)$ | $58,60,62,64,68,70,72,74,76,80$ | $10b+(d-46)c\le 5a$, $2a\le 8b+(64-d)c$, $(d-57)c\le b$ |
| $(27,54,d)$ | Even $d$ from 58 through 76 | $8b+(d-46)c\le 4a$, $a\le 3b+(57-d)c$ |
| $(28,52,d)$ | $58,60,62,64,68,70,72,74,76,80$ | $6b+(d-46)c\le 3a$, $2a\le 5b+(57-d)c$ |

For a single exterior vertex, the three weights equal one and the replacement must assign ports to distinct rows. The minimum sum of expanded coefficients is 100 at nine columns and 137 at ten. The respective binary minima are 83 and 113, so both cases give strict descent.

## Exact certificate

Partition the three labeled ports among rows in the five possible ways. A row carrying $j$ ports has $3-j$ internal ones. Every unnamed row and internal column has three ones. Distinct far endpoints permit all partitions. The source ports are on distinct rows and the cap is tested by deleting each edge and checking connectivity and bridges.

A row-major lexicographic maximum over column permutations and unnamed row permutations has nonincreasing columns and nonincreasing unnamed rows. An adjacent inversion would give a larger representative. The search imposes both necessary conditions, using column prefix classes as rows are filled. It enumerates exact matching assignments after deleting each port row. The main search evaluated 1,210,344 and 12,131,890 boards for the ten- and eleven-column replacement sizes. A replacement weakly smaller in all coordinates and different in at least one gives strict descent at all positive weights. Dominated replacement profiles are redundant for the minimum.

An independent enumeration starts from square cubic graphs instead. A cap on three distinct port rows gives an ordinary simple cubic graph. If all three ports share a row, deleting that row leaves a simple square cubic graph and all three cofactors equal its permanent. In the remaining case, delete the row that carries two ports and add a marked edge from the singleton port row to the deleted row's only internal neighbor. The resulting square cubic graph is simple or has its only double at the mark. If $X$ counts matchings through the marked copy and $Y$ counts matchings avoiding it, the shore profile is $(X,Y,Y)$ with its singleton first. Suppressing a double again creates a simple graph or a sole double at the new mark. Conversely subdividing a marked edge and marking one copy of the new double changes the pair from $(X,Y)$ to $(Y,X+Y)$. Thus all repeated-port profiles can be generated exactly from the smaller square graphs.

For each remaining source $u$, the region without strict improvement satisfies $(q-u)\cdot w\ge 0$ for all remaining replacements $q$, along with $w_i\ge 0$. The checker stores the vertices on the weight simplex as primitive integer rays and clips exactly using integer combinations. A region contains positive weights precisely when the sum of its rays has all coordinates positive. For each such region the checker verifies the two inequalities used in the two-shore comparison and, at nine and ten columns, matches the computed rays to the regions above. In a full-dimensional region whose source profile is unavailable to the replacement, every nonzero comparison is positive throughout the interior. At each positive boundary point at least one comparison vanishes. [Enumeration](profiles.cpp) · [Region checker](regions.py) · [Exact region log](regions.log).

## Realized failures and their opposite-side replacements

There is a balanced simple shore with $m$ internal columns and equal port cofactors $h_m$ for every $m\ge 2$. At $m=2,3$ use the cap-deleted $K_{3,3}$ and cap-deleted cube, whose cofactors are two and three respectively. To add two columns, replace an internal column with three columns and two rows. Join both new rows to all three new columns and give one old edge to each new column. Each port deletion minor uses exactly one leg of this block and gets two extensions. Thus $h_m=2^{m/2}$ for even $m$ and $h_m=3\cdot 2^{(m-3)/2}$ for odd $m$.

In the earlier order-33 example, the left cofactor triple is $(7,8,9)$ and the opposite cofactors are $(28800,6292,4840)$. The permanent after subdivision is 389,392, and the left binary optimum is 390,844. The opposite shore needs 26 internal columns after absorbing the pair. The balanced construction gives $h_{26}=8192$ and a binary permanent of $8192(7+8+9)=196608$. [Earlier obstruction and masks](https://github.com/rpinho/solved-conjectures/tree/fc0245ba89c17c82754319b3c98679eaa248c30f/research/minc/combinatorial/c24-six-column-shore).

Keep the same exterior and use left row masks `768 192 48 896 524 266 161 82 69 38 25`, with the first three rows carrying the ports in order. The left cofactor triple is $(26,28,29)$ and the suppressed core is simple and 3-edge-connected of order 36. The exterior triple lies strictly inside the region for $(26,56,58)$. The order-37 matrix has expanded permanent 1,381,872. The left binary optimum is 1,383,324, attained at $(26,57,57)$. The balanced replacement on the opposite shore gives $8192(26+28+29)=679936$. Repeated two-vertex insertions on the exterior double every exterior cofactor and double the balanced benchmark, preserving both strict inequalities in each family. The exact checker constructs both full boards and checks all 5,778 pairs of removed core edges in the order-37 example. [Balanced construction](balanced_shore.py) · [Ten-column witness](obstruction.py).

## Replay

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror profiles.cpp -o profiles
./profiles 11 > exact.log
python3 regions.py
python3 balanced_shore.py
python3 obstruction.py
```

[Prior art](PRIOR_ART.md) · [Referee report](REFEREE.md)
