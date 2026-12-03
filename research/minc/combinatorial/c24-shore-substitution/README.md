# Cubic permanent descent under vertex substitution

Let a simple 3-edge-connected cubic bipartite graph have a nontrivial three-edge cut. Subdivide one cut edge with a new row and column joined by a double edge. A binary replacement absorbs the new pair into one shore, keeps the other shore and its port endpoints fixed, and may reassign the three labeled ports on the replacement shore. The statements below extend this descent test to unbounded orders. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Previous two-shore test](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7388809274).

## Boundary matching counts

In either shore, the difference between the sums of internal vertex degrees in its two color classes is zero. With three edges leaving the shore, the color classes therefore differ in size by one and all three ports lie on the larger side. Each perfect matching crosses at exactly one port. A vertex that met two ports could be moved across the cut and leave a cut of size at most two, since both shores are nontrivial. Hence the port endpoints on each shore are distinct. Capping a shore by one vertex gives a simple cubic bipartite graph. Every cut of its cap graph lifts to the original graph by putting the other shore on the side containing the cap, so the cap graph is 3-edge-connected.

Orient one shore so its rows form the larger class. Write $s_i$ for the number of matchings of its capped graph using cap edge $i$. Equivalently, $s_i$ counts the perfect matchings after deleting the cap and the incident row of port $i$. If $w_i$ is the corresponding cofactor on the other side, and port zero is marked, then the expanded count is $(s_0,2s_1,2s_2)\cdot w$. When a matching crosses at zero it uses the two outer edges of the subdivided path. At the other ports it chooses one of the two copies of the middle edge. A binary replacement of profile $q$ has count $q\cdot w$. All exterior weights in the results below can be arbitrary positive reals.

## Balanced substitutions

To substitute for a shore vertex, delete a vertex on the opposite color side of a simple cubic bipartite graph of order $d+1$ per class. Join the three old incidences to the three distinct port vertices of the resulting fragment. Each class of the resulting shore grows by $d$. This description also applies when one of the old incidences is an original cut port. Let $g_0,g_1,g_2$ be the fragment's three cofactor counts, indexed by the assigned incidences.

A perfect matching of the new capped graph uses exactly one of the three join edges, by the color imbalance of the fragment. It projects to a perfect matching of the old capped graph. An old matching using incidence $j$ of the deleted vertex has exactly $g_j$ lifts. The projection records the original cap edge even if that edge is reattached to a fragment terminal. Thus the substitution multiplies every port cofactor by $g$ when all three $g_j$ equal $g$.

For a balanced substitution on the source shore, take any binary replacement of the original shore and substitute the same balanced fragment at any vertex on its shore, with orientation chosen by its color. The replacement may place several ports at one vertex. These may be regarded as separately labeled cap edges in the matching argument, and the far endpoints in the actual fixed exterior are distinct. The new edges attach to distinct fragment vertices, and the whole replacement is still binary. It grows by exactly $d$ in each class and multiplies all its cofactors by $g$. Therefore a strict or weak comparison at any positive exterior weights persists. If the enlarged shore has no strict improvement at $w$, neither does the original shore at $w$. Iteration multiplies all the relevant counts by the product of the balanced factors.

In particular, if a seed shore can fail to have strict descent only when $s_0<s_1+s_2$ and $w_0\ge w_1+w_2$, the same implication holds after any sequence of balanced substitutions. If both original shores are enlargements of such seeds, applying the implication to both sides would give $s_0<s_1+s_2$ and $s_0\ge s_1+s_2$. Strict descent therefore holds on at least one side, even when both enlarged shores have arbitrarily many columns. The previously certified seed sizes are two through ten.

For the graph hypothesis, joining two simple 3-edge-connected cubic cap graphs at their deleted vertices preserves 3-edge connectivity. A putative cut of size at most two that splits only one fragment lifts to a cut of that fragment's capped graph. If it splits both, let $a$ be the number of a fragment's three ports on one side and put its cap on the side of the majority. This adds at most one edge to the fragment's internal boundary. That boundary must therefore have size at least two in each split fragment. If neither fragment is split, separating them cuts all three joins. This also shows that substitutions can be iterated within the asserted source class.

## Substitutions that force strict descent

Suppose a seed shore admits a weakly improving binary replacement at every positive exterior weight. In each source substitution, suppose every $g_j$ is at least the cofactor $h$ of some balanced simple fragment of the same size. Substitute that balanced fragment on the replacement side. The counting projection gives a coordinatewise lower bound $h$ times the old source profile. If some $g_j>h$, at least one source coordinate increases strictly relative to this lower bound. Indeed, cubic bipartite graphs decompose into three perfect matchings, so every old incidence occurs in a perfect matching. That matching belongs to one of the original cap-edge classes and has more than $h$ lifts. Further substitutions with positive lower factors preserve the strictness in that coordinate. The factors $1,2,2$ from subdivision preserve it too. Hence, if at least one source substitution has a strict cofactor inequality, the inflated binary replacement strictly improves the permanent at every positive $w$.

For example, use the cap-deleted $K_{3,3}$ as the seed, with profile $(2,2,2)$. A binary replacement with three internal columns has near endpoints $(0,3,3)$ and row neighborhoods `{0,1}`, `{0,1,2}`, `{0,1,2}`, and `{2}`. Its profile is $(2,4,4)$, equal to the expanded seed profile. The order-five cap graphs below use zero-based column indices. Each row mask has a one for every incident column, and column zero is the cap.

| Row masks | Port cofactors on the three incident rows |
| --- | --- |
| `11 13 21 22 26` | $(4,5,4)$ |
| `11 21 21 14 26` | $(4,4,4)$ |

Both caps are simple and 3-edge-connected. The first fragment can be inserted at any vertex of the source shore, with any assignment of incidences to its ports. The second supplies its balanced replacement. Using the first fragment repeatedly gives strict fixed-exterior descent at orders growing by four. With an uninflated cap-deleted $K_{3,3}$ exterior, the first step at order 10 decreases the permanent from $88$ to $80$. After seven steps the order-34 comparison is $623{,}680$ to $327{,}680$.

The exact checker tests all 18 one-step incidence assignments, each pair of removed edges in both order-five caps and the resulting single-substitution caps, and seven full expanded and binary boards. It checks the two fragment profiles by direct permutation summation too. Run `python3 check_substitution.py`. [Checker](check_substitution.py) · [Exact results](substitution.log).

## Extending the seed range through twelve columns

Exact counting verifies the two implications for all seed shores with eleven or twelve internal columns. Thus the balanced-substitution theorem applies with seed sizes two through twelve on each side. The computation includes every source cap at each size, including those with no displayed decomposition into smaller caps.

For three distinct near port rows, cap the replacement to obtain a simple square cubic bipartite graph. If all three ports share a row, delete that row. The surviving square cubic graph has permanent $D$ and gives the profile $(D,D,D)$. If exactly two ports share a row, remove that row and add a marked edge from the singleton port row to the removed row's unique internal neighbor. Its square graph is simple or has exactly one double at the mark. If $x$ matchings use the marked copy and $y$ avoid it, the replacement profile is $(x,y,y)$, with the singleton placed first. Suppressing a marked double with this operation gives a smaller square graph that is simple or has the same type of marked double. In the reverse direction, inserting a new pair and marking one member of its double changes $(x,y)$ to $(y,x+y)$. These cases give all replacement profiles at eleven internal seed columns. [Port partition proof and previous exact checks](https://github.com/rpinho/solved-conjectures/tree/b9f8c28dd2b9ea704b9fe9c814f6d5ee6832d12b/research/minc/combinatorial/c24-either-shore).

At twelve internal seed columns it suffices to use a subset of binary replacements for the test. At each added size $d\ge 2$, a balanced simple fragment with $d$ internal columns has cofactor $2^{d/2}$ for even $d$ and $3\cdot 2^{(d-3)/2}$ for odd $d$. Start with a vertex-deleted $K_{3,3}$ or cube, and substitute a vertex-deleted $K_{3,3}$ for an internal vertex to add two columns and multiply the cofactor by two. Multiplying the smaller replacement profiles by these factors realizes every member of the subset used by the checker. If strict descent fails over all replacements, it also fails over this subset.

| Seed columns | Ordered expanded source profiles | Binary profiles searched | Non-tie profiles with a positive region | Tie profiles with a positive region |
| --- | ---: | ---: | ---: | ---: |
| 10 | 14,323 | 81,669, complete | 72 | 3 |
| 11 | 58,644 | 330,095, complete | 68 | 4 |
| 12 | 245,705 | 226, inflated subset | 7,772 | 4 |

Here a tie profile is equal to an available replacement throughout its region. A non-tie profile may still meet a replacement on the boundary. The eleven-column classification also gives the sharp necessary condition $w_0\ge 2(w_1+w_2)$ in a positive region without strict improvement. The last row describes the inflated subset. Classifying obstructions against all twelve-column binary replacements remains open.

For a source profile $u$, the weights with no strict improvement satisfy $(q-u)\cdot w\ge 0$ for each available replacement profile $q$. Coordinatewise dominated replacement profiles are redundant. The checker clips the nonnegative weight simplex against these inequalities. It uses integer rays, scaling both endpoints before each intersection so that the resulting ray is integral. A feasible region has some positive point exactly when the sum of its generating rays has three positive coordinates. For every such region, it checks $2u_0\lt u_1+u_2$ and checks that $w_0-w_1-w_2$ is nonnegative on every ray.

The square-cap generator is nauty 2.9.3's `genbg`. It enumerates bicolored simple graphs with both classes of the specified size and all degrees three. An isomorphism respecting colors preserves the full list of column cap profiles, so one representative per color-preserving class suffices. The counter visits every cap column of each representative, counts matchings on the original square graph by its row assignments, and accumulates per-edge counts. It flags a source profile when some representative for it is 3-edge-connected. It tests that by deleting each edge and checking that the remaining graph is connected and has no bridge. At square orders 12 and 13 it processed 56,349 and 481,309 graphs, respectively, matching the corresponding entries of OEIS A000512. [McKay and Piperno, *Practical Graph Isomorphism, II*](https://doi.org/10.1016/j.jsc.2013.09.003) · [Generator](https://pallini.di.uniroma1.it/) · [OEIS A000512](https://oeis.org/A000512).

To replay the enumeration and tests, build `genbg` from nauty 2.9.3 and use its absolute path.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror cap_profiles.cpp -o cap_profiles
for n in 3 4 5 6 7 8 9 10 11 12 13; do
    bash enumerate.sh /path/to/genbg "$n" 12
done
shasum -a 256 -c profile-hashes.sha256
python3 check_regions.py 11
python3 check_regions.py 12 --inflated-from 11
python3 check_halfspaces.py
```

[Graph totals](graph-counts.log) · [Exact classification through eleven columns](full-regions.log) · [Inflated subset replay through twelve columns](inflated-regions.log) · [Rational replay](halfspaces.log) · [Independent review](REFEREE.md) · [Prior art](PRIOR_ART.md)
