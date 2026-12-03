# Cubic permanent descent after splicing at shore ports

Start with two simple cubic bipartite shores that meet in a tight three-edge cut with distinct endpoints on each side. Cap each shore by adding one vertex joined to its three ports. The left and right profiles $s$ and $t$ count perfect matchings through the three separately labeled cap edges. Each profile is positive because a cubic bipartite graph decomposes into three perfect matchings. Subdivide port zero in the joined graph with a row and column joined by a double edge. The permanent of this matrix is $s_0t_0+2s_1t_1+2s_2t_2$. A matching across port zero uses both ends of the subdivision path. A matching across either other port chooses between the two copies of the middle edge. A binary replacement absorbs the extra row and column into one shore, may reassign its near endpoints, and keeps the opposite shore and its endpoints fixed. At positive exterior weights $w$, the permanent becomes $q\cdot w$ for that replacement profile $q$. [Previous seed certificates](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7391757372).

## Splicing at a port

Let $e$ be cap edge $i$ of one shore and $f$ an edge of a disjoint simple cubic bipartite square graph $H$. Delete $e$ and $f$ and cross-connect their endpoints, preserving the two colors. The new edge at the retained cap vertex inherits label $i$. Let $x$ and $y$ count the perfect matchings of $H$ using and avoiding $f$, respectively. Both are positive by the decomposition of $H$ into three perfect matchings. A perfect matching of the enlarged cap graph crosses the join twice or zero times, since each half has equally many vertices of each color. When it crosses twice, reinsert $e$ and $f$ in the two halves to recover their respective perfect matchings. When it does not cross, both old edges are absent. This bijection multiplies coordinate $i$ by $x$ and each other coordinate by $y$. [Balanced two-edge cuts and matching dependence](https://arxiv.org/abs/1902.09260).

For any binary replacement of the seed, run the same splice on the corresponding cap edge. Coincident near endpoints in the replacement are represented by separately labeled parallel cap edges. Removing one such edge leaves the other labels available. After uncapping, the inserted vertices are disjoint from the old ones, the new internal edge is simple, and the fixed opposite endpoints are distinct. Each splice adds the same number of rows and columns to the source and its replacement. The three source ports remain distinct because a splice moves just one of them to a new vertex. Thus the lifted replacement is binary and keeps both the order and the specified opposite shore. The source may have a two-edge cut. Balanced vertex substitutions can be interleaved by lifting the same balanced fragment on each side of the comparison, multiplying all three coordinates by its common cofactor. [Balanced substitution proof](https://github.com/rpinho/solved-conjectures/tree/2f8d7e90417eec2335e3fbf6fd5590da239bab5a/research/minc/combinatorial/c24-shore-substitution).

## A sufficient condition on the multipliers

Suppose the two seed shores have the following previously certified property, with constants $c_L,c_R\ge 1$ respectively. If a seed has no strict binary replacement at positive weights $w$, its marked cofactor is strictly below the sum of its two unmarked cofactors and $w_0\ge c(w_1+w_2)$. The prior certificates allow $c=1$ for seed shores with two through twelve internal columns, and $c=2$ at eleven columns. These sizes concern the original 3-edge-connected simple cubic cores.

Write $L_i,R_i$ for the products of the profile multipliers from the two sequences of splices, and let $D_i=L_iR_i$. The enlarged subdivided graph admits strict same-order binary descent on at least one shore if

```math
D_0\le \max(c_L,c_R)\min(D_1,D_2).
```

Indeed, the difference between the enlarged permanent and a lifted left replacement with seed profile $q$ equals the corresponding seed comparison at weights $(D_0t_0,D_1t_1,D_2t_2)$. The same holds on the right with $s$ in place of $t$. If neither enlarged shore has a strict replacement, neither seed has a strict replacement at its respective effective weights. Hence

```math
s_0\lt s_1+s_2,\qquad t_0\lt t_1+t_2,
\qquad
D_0t_0\ge c_L(D_1t_1+D_2t_2),\qquad
D_0s_0\ge c_R(D_1s_1+D_2s_2).
```

The lower bound for $D_0t_0$ and $t_0\lt t_1+t_2$ imply $D_0>c_L\min(D_1,D_2)$. The other two inequalities give $D_0>c_R\min(D_1,D_2)$. This contradicts the multiplier condition. In particular, any number of splices at the marked port with $x\le y$ is allowed. The condition also allows splices at unmarked ports and splices with $x>y$ when the other multipliers compensate for them. General Conjecture 24 remains open. [Minc's Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

With the actual source profiles in hand, strict descent follows whenever any of the four displayed failure inequalities fails. This uses only the existence of a lifted option for each seed replacement. Additional enlarged replacements may give descent in other cases. [Independent review](REFEREE.md).

## Exact examples

Take both seed shores from $K_{3,3}$, so $s=t=(2,2,2)$. The cap-deleted cube is a binary replacement with $q=(3,3,3)$. Its permanent minus the expanded permanent at weights $w$ is $w_0-w_1-w_2$, giving the seed certificate directly with $c_L=c_R=1$. Splicing another $K_{3,3}$ at each marked port gives $(D_0,D_1,D_2)=(4,16,16)$ and decreases the permanent from 272 to 216 at order 12. With $j$ such splices on each shore, the order is $6+6j$ and the difference is $4\cdot 16^j-2\cdot 4^j>0$.

An order-nine graph with row masks `11 261 321 146 146 100 292 152 104` has $x=36$ and $y=34$ at edge $(0,3)$, with vertices indexed from zero. Splice this graph on the left at port zero and splice $K_{3,3}$ on the right at port zero. The multipliers are $(72,136,136)$. The permanent falls from 2,464 to 2,064 at order 18. The checker constructs the full matrices and counts permanents with exact integers. It also lifts a binary seed replacement with coincident near endpoints and confirms its tie, checks labeled sequences with splices at unmarked ports, and compares the order-six permanent with the defining sum over permutations. [Exact checker](check_splices.py) · [Replay](splices.log).
