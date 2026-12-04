# Two doubled paths in a cubic permanent minimizer

Let a nonnegative integer matrix with every margin three minimize the permanent at its order. Represent each unit by a labeled edge. Suppose two doubled paths can be suppressed independently, each replacing its two internal vertices by a marked edge. In the resulting cubic multigraph, the number of perfect matchings containing both marks is at least twice the number avoiding both. In a cubic core formed by suppressing all such paths independently, any two marks belong to a common perfect matching. In particular, each three-edge cut of the core contains at most one mark.

## Same-order comparison

Let $H$ be the graph after suppressing just the selected two paths, and write $D,B_1,B_2,A$ for the counts of matchings using neither mark, just the first, just the second, or both. Other doubles may remain in $H$. The original permanent is
```math
4D+2B_1+2B_2+A.
```
An unused marked edge gives two choices of middle copy when the corresponding path is restored. A used mark forces both outer edges. Every matching of the expanded graph makes one of these choices on each path, independently.

Replace a row vertex of $H$ by three new rows. Add two new columns adjacent to all three new rows, and send the old row's three labeled edge occurrences out from separate new rows. This keeps all margins three and adds two to the order, recovering the order of the original graph. In a matching of the replacement, exactly two new rows must cover the new columns. The third uses one of the three legs. Contracting to the old row gives a matching of $H$. Each matching of $H$ lifts in exactly two ways, one for each assignment of the two remaining rows to the two new columns. The argument still applies when legs reach the same old column.

The replacement therefore has permanent $2(D+B_1+B_2+A)$. Subtracting it from the original permanent gives $2D-A$, so minimality implies $A\geq2D$. A cubic bipartite multigraph decomposes into three perfect matchings by iterating Hall's theorem. One of the three avoids both marked labels, hence $D>0$. The two marks consequently have a common perfect matching. If other paths are still expanded, contraction of those paths preserves the two selected labels and projects the matching to the fully suppressed core. The argument works for each pair of independently suppressible paths.

## Three-edge cuts

In any cubic bipartite multigraph, two disjoint edges $ax$ and $by$ fail to extend to a perfect matching exactly when they lie in a common three-edge cut. One direction follows by counting degrees on a shore. The signed number of crossing edges is three times the difference between the shore's row and column counts. With three crossing edges, they must all go in the same direction and the shore has one more vertex in one class. Every perfect matching therefore uses exactly one crossing edge.

For the converse, suppose the graph with rows $a,b$ and columns $x,y$ removed has no perfect matching. By Hall's theorem, some nonempty set $S$ of surviving rows has fewer than $|S|$ surviving neighbors. Cubic regularity gives $|N(S)|\geq|S|$ in the original graph. Equality would use all the edges incident to $N(S)$, so neither $x$ nor $y$ could lie in $N(S)$ because their marked edges meet rows outside $S$. That would contradict the deficiency. At most two neighbors were removed, so $|N(S)|=|S|+1$ and $x,y$ both belong to $N(S)$. All edges leaving $S$ stay in $N(S)$, and exactly three edges enter $N(S)$ from rows outside $S$ by counting degrees. This is the required cut and contains both $ax$ and $by$.

Combined with the matching comparison, this restricts the placement of two doubles whenever the previously established suppression conditions apply, including orders 63 and 64. The inequality by itself leaves pairs with $A\geq2D$ admissible and gives no conclusion about binary attainment at those orders.

## Exact replay and sources

Run `python3 check.py`. It compares literal labeled matching profiles with exact subset recursions for both the original and replacement graphs. The cut check compares neighbor-set cuts with direct permutation sums for all labeled simple cubic graphs of orders three through five. For a concrete order-five core with row supports `012, 012, 034, 134, 234` and marked edges $(2,0),(3,1)$, the joint-use and joint-avoidance counts are zero and four. The doubled expansion has permanent 32 and its same-order replacement has permanent 24.

The two ingredients, expansion by marked labels and the cubic row replacement, already appear in the [previous suppression and cut update](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7425971096). The [earlier two-double switch](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7424273473) restricts shared endpoints and four-cycles. The Hall argument is the degree-three instance of the tight-cut obstruction in matching theory. The new comparison applies the row replacement to the entire partially suppressed graph and constrains the matching counts of the two marks. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Nice vertices in cubic graphs, Lemma 2.8](https://arxiv.org/abs/2508.21471) · [Order 63 and 64 witnesses](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7425173786).
