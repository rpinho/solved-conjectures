# Six-cycle bounds from expansion at both deficient vertices

For Minc Conjecture 24 at margin three, suppose an integer permanent minimizer at order $`n`$ has a double, and the edge inserted by suppressing it lies on no four-cycle in its simple cubic core. The table gives upper bounds on the number of six-cycles through that edge. The criterion also counts cycles whose paths share individual labels at either end. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/).

| Order | At most this many six-cycles | Binary witness | Lower bound with one more six-cycle, rounded down |
| ---: | ---: | ---: | ---: |
| 57 | 2 | 78,223,420 | 78,461,385 |
| 58 | 3 | 105,028,106 | 105,413,772 |
| 59 | 4 | 140,837,132 | 141,616,482 |
| 60 | 5 | 189,074,232 | 190,241,692 |
| 61 | 5 | 253,421,285 | 253,655,592 |
| 62 | 6 | 340,134,558 | 340,186,560 |

At orders 57 and 58 the no-four-cycle hypothesis already follows from the earlier bounds. At orders 59–62 the possibility of one four-cycle remains separate. These are structural restrictions on a hypothetical nonbinary minimizer. Binary attainment and the exact minima remain open at these orders. [Earlier short-cycle bounds](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7431337104) · [Four-cycle count](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7432292298).

## Two expansions and a count of adjacent children

Let $`s`$ and $`t`$ be the endpoints of the inserted edge, with $`s`$ a row and $`t`$ a column. Deleting $`st`$ leaves a deficient board of order $`j=n-1`$. Write $`C`$ for its permanent, $`a,b`$ for the neighbors of $`s`$, and $`c,d`$ for the neighbors of $`t`$. The no-four-cycle hypothesis says the block between $`\{c,d\}`$ and $`\{a,b\}`$ is zero.

Delete $`s`$ and merge columns $`a,b`$. This preserves the permanent. A labeled matching of the merged board identifies which original column it uses, and $`s`$ fills the other column. Likewise, delete $`t`$ and merge rows $`c,d`$. The zero block ensures that the second merge still uses the original neighbors of $`t`$, and the two merged vertices are nonadjacent in the resulting board. At order $`j-2`$, the merged row and column have degree four. All other margins are three. [Voorhoeve's single-vertex expansion, Section 2](https://ir.cwi.nl/pub/6832/6832D.pdf).

Construct 16 children by deleting one of the four labeled edges at each merged vertex. Each child has one deficient row and one deficient column, both outside the merged pair. Each matching uses one edge at each merged vertex, so it survives exactly $`3\cdot3=9`$ of the labeled pairs of deletions. Thus the children's permanents sum to $`9C`$.

A six-cycle through $`st`$ has an oriented path $`s,a',x,y,c',t`$ after removing $`st`$, with $`a'\in\{a,b\}`$ and $`c'\in\{c,d\}`$. The zero block forces $`x\notin\{c,d\}`$ and $`y\notin\{a,b\}`$. Delete the labels $`a'x`$ and $`yc'`$ at the merged vertices. The resulting deficient vertices $`x,y`$ are adjacent by the surviving middle edge. Conversely, an adjacent pair of deficient vertices in a child recovers a six-cycle from its two deletion labels and the middle edge, which is unique in the simple core. The $`k`$ six-cycles through $`st`$ therefore index exactly $`k`$ adjacent children among the 16. Different pairs may produce equal child matrices, which still contribute separately to the sum.

Write $`L_i\leq v(i)`$, where $`v(i)`$ is the minimum permanent over order-$`i`$ nonnegative integer boards with one degree-two vertex on each shore and all other margins three. Each child has permanent at least $`L_{j-2}`$. In an adjacent child, expanding the deficient row and merging its two columns yields a cubic board of order $`j-3`$. The edge between the deficient vertices is a single edge, so the two columns are distinct and the merge has degree $`(2-1)+(3-1)=3`$. Voorhoeve's inequality for integer cubic boards gives the stronger lower bound $`\lceil 3L_{j-3}/2\rceil`$. Hence

```math
C\geq \left\lceil
\frac{(16-k)L_{j-2}+k\lceil 3L_{j-3}/2\rceil}{9}
\right\rceil.
```

Use the certified seed $`L_{20}=854`$ and $`L_{i+1}=\lceil 4L_i/3\rceil`$. The earlier terminal-completion inequality bounds the permanent of the original minimizer below by $`\min(4v(n-2),(2+(5+\sqrt7)/9)C)`$. The replay uses the smaller rational multiplier $`2849/1000`$. Earlier structural results give one double and a simple core for every hypothetical nonbinary minimizer at the orders in the table. [Seed](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990) · [Terminal inequality](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7431337104) · [Core structure and binary witnesses](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7425971096).

## Exact replay and prior art

Run `python3 check.py` to check the strict comparisons and the 16-child identity against direct integer counts on small cubic graphs. The control independently enumerates six-cycles and checks their correspondence with adjacent children, including repeated labels on both sides. The witness rows are decimal bit masks with column zero at the least significant bit. Two existing counters independently reconstruct their permanents by residual branching and complementary matching. [Witness counter sources](https://github.com/rpinho/solved-conjectures/tree/85883cceee05ef18661ff1ef56f929075e609d24/research/minc/combinatorial/cubic-short-cycles).

Voorhoeve supplies the single-vertex merge and baseline lower bounds. The previous Minc note uses one merge and tests distinct labels on one side. The result here uses pairs of deletion labels from both sides and gives a bound on the total number of six-cycles even when some labels recur on each side. The catalogue, its references, the Minc discussion, and arXiv work on cubic matching lower bounds yielded no earlier version of this paired count. [Single-merge note](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7432292298) · [Esperet et al.](https://arxiv.org/abs/1012.2878).
