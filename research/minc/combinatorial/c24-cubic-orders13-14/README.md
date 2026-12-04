# Exact nonbinary cubic permanent minima at orders 13 and 14

For nonnegative integer square matrices with every row and column sum three, the minimum over nonbinary matrices is **187 at order 13** and **253 at order 14**. Every nonbinary minimizer at either order has exactly one double entry, obtained by expanding a marked edge of a binary matrix of the preceding order. The overall minimum is 153 at order 13. A binary matrix of permanent 212 suffices to show strict separation at order 14. This settles these two finite cases of Minc's Conjecture 24. [Conjecture statement](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Lavi's binary comparisons for Problem 11](https://yair-lavi.com/mincs-list/problem-11/index.html).

## Reduction

The matrix is the biadjacency matrix of a cubic bipartite multigraph, with distinct copies of parallel edges counted separately. Let $P(G)$ count perfect matchings and let $x(G,e)$ count those using a specified edge copy $e$. Voorhoeve's Lemma 2 gives $v(m)\ge\lceil4v(m-1)/3\rceil$, where $v(m)$ is the minimum of $P(G)-x(G,e)$ over all cubic bipartite multigraphs with $m$ vertices in each class and all specified copies. His matrix classes allow entries 2 and 3 and impose no connectivity restriction. The single pair of vertices gives $v(1)=2$. Repeated integer ceilings give $v(12)\ge64$ and $v(13)\ge86$. [Voorhoeve, §§2–3](https://ir.cwi.nl/pub/6832/6832D.pdf).

A triple entry is an isolated component. At order 13 its permanent is at least $3\cdot113=339$. At order 14 it is at least $3\cdot153=459$. The preceding-order total minima come from the binary census and the known order-12 nonbinary minimum 137, followed by the order-13 result below. [Independent order-12 nonbinary census](https://github.com/rpinho/solved-conjectures/tree/436421a92e87db959dad6eda1e15a38cebfa8ce3/research/minc/combinatorial/c24-order-nine-twelve).

Otherwise choose a double edge, delete both its endpoints, and join the two remaining neighbors by a new marked edge copy $e$. The reduced graph $G$ is cubic and may have parallel edges. A reduced matching using $e$ has one lift, through the two outer edges at the deleted pair. One avoiding $e$ has two lifts, one for each copy of the double. The expanded permanent is $2P(G)-x(G,e)$. The inverse expansion is valid for any specified copy. If $G$ is nonbinary, the expression is at least $137+64=201$ for an order-12 core, then $187+86=273$ for an order-13 core.

If $G$ is binary, the exact census gives the following values. The counts include disconnected graphs, and the calculation visits all $3m$ marked edges of every representative.

| Core order | Binary representatives | Binary minimum | Minimum of $2P-x$ |
| ---: | ---: | ---: | ---: |
| 12 | 56,349 | 113 | 187 |
| 13 | 481,309 | 153 | 253 |

In each row the marked minimum lies below the isolated-triple and nonbinary-core bounds. Expanding an attaining mark proves equality and shows why each nonbinary minimizer comes from a binary core.

The expanded graph uniquely determines its marked core by suppressing its sole double. The equality cases therefore have four orbits at order 13 and one at order 14 under independent row and column permutations. The order-12 core has six attaining marks on one binary representative. The orbit check fixes the two marked endpoints and tries all ways to extend that assignment to adjacent vertices. Each completed map is a color-preserving isomorphism. The order-13 core has just one attaining mark.

## Exact replay

Nauty's `genbg` 2.9.3 enumerates the simple bipartite graphs with the colors fixed, each color class of size $m$, and all degrees three. Permuting rows and columns independently preserves the permanent and carries marked edges to marked edges. The graph counts agree with A000512. The DFS counts matchings by row assignments, tallying each edge on every completed matching. The separate subset DP counts through an edge by multiplying the number of compatible prefix and suffix matchings at each used-column set. They agree on every shard's complete set of sorted column cofactor triples. For a triple $(a,b,c)$ sorted in nondecreasing order, its best mark has $x=c$ and gives $2(a+b)+c$. Claude Sonnet 5.5 wrote a separate adaptive-row enumeration from the problem statement and reproduced both minima on every shard. A Ryser calculation checks each attaining reduced and expanded witness and the order-14 binary comparison. [Nauty](https://pallini.di.uniroma1.it/) · [A000512](https://oeis.org/A000512) · [Results](exact.log).

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror cap_dfs.cpp -o cap_dfs
c++ -std=c++17 -O3 -Wall -Wextra -Werror cap_subset.cpp -o cap_subset
c++ -std=c++17 -O3 -Wall -Wextra -Werror cap_sonnet.cpp -o cap_sonnet
mkdir -p graphs profiles
bash generate.sh /path/to/genbg 12 4
bash generate.sh /path/to/genbg 13 6
bash compare.sh ./cap_dfs 12 4
bash compare.sh ./cap_dfs 13 6
python3 check.py
```

The analytic reduction was independently rebuilt by Claude Opus 5.5. Its main objection was the completeness of the marked census. The full color-preserving class counts, every-edge loops, separate counting algorithms and explicit Ryser witnesses address that objection. The replays share the same graph generator. The order-14 binary minimum and Conjecture 24 in general remain open here. [Referee summary](REFEREE.md).
