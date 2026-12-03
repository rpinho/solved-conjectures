# Matching descent at attached stars of repeated entries

Let $A$ be a nonnegative integer $n$-square matrix of common margin $n-1$. A line is active if it contains an entry above one. A zero is an active zero if both its lines are active. Use a weighted bipartite graph on the active lines with one negative edge of excess $e=A_{ij}-1$ for each repeated entry. A separate set of edges represents the active zeros. These are the negative and positive edges of the signed complement $J-A$ on the active lines. A matching count $m_j(A)$ counts distinct edge copies in the bipartite multigraph of $A$.

Two types of negative components admit a switch that removes one excess unit and strictly lowers all $m_j$ for $2\le j\le n$, subject to the stated exception. Outside entries may be arbitrary.

1. A component consisting of a single repeated entry with excess $e$ qualifies if each endpoint has at most $e$ active zeros.
2. A negative star with at least two edges centered at row $i$ qualifies if its other vertices have no active zeros and the center has at most the total star excess $E$ active zeros. The transpose also qualifies. The only possible tie is the order-five permanent of a detached star with two doubles, where the permanent is 48.

In the following classes, iteration reaches a binary board that has strictly smaller counts in every degree from two through the permanent. An intermediate order-five step in the second class may tie at the permanent.

- The negative edges form a matching, and each active line meets at most one active zero. Cycles are allowed among the negative and positive edges together.
- Each negative component is a star. Contract these stars and draw one edge for each active zero. The resulting multigraph is a forest admitting a root in each tree such that the edge from each nonsingleton child star to its parent touches the child's center. An active zero can meet either endpoint of a single-edge child. In particular, the root condition is automatic for a negative matching with a contracted forest.

## The switch and its exact gap

A line of excess $f$ has $f+1$ zeros. A zero on an inactive line is its sole zero, and all its other entries are one. Switch at a selected repeat $(i,j)$ of excess $e$ using a zero $(a_0,j)$ on an inactive row and a zero $(i,c)$ on an inactive column. The old and new rectangles are
```math
\begin{pmatrix}1+e&0\\0&1\end{pmatrix}
\quad\longrightarrow\quad
\begin{pmatrix}e&1\\1&0\end{pmatrix}.
```
Delete these two rows and columns to obtain $D$. For degree $s+2$, let $S_s=m_s(D)$ and $C_{ab}=m_{s-1}(D(a\mid b))$, taking $C_{ab}=0$ for $s=0$. With $u_b=A_{ib}-A_{a_0b}$ and $v_a=A_{aj}-A_{ac}$, the old count minus the new count is
```math
e S_s+\sum_{a,b}v_a u_b C_{ab}.
```
Two rectangle edges give the first term. For a single rectangle edge, contributions cancel unless both unoccupied rectangle lines are matched to the exterior of the rectangle. The four alternating terms then give the product of differences. Zero rectangle edges contribute no difference. This is the same exact identity as in the [detached-star proof](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7382927653).

## Single repeated entry with attachments on both sides

Write $\alpha,\beta$ for the numbers of active zeros at row $i$ and column $j$, respectively. Each is at most $e$, so the selected inactive endpoints exist. Now $u,v$ have only nonpositive coordinates. It suffices to show that $D$ has a perfect matching. Before deletion, take the local rows to be $i$ and the inactive zeros of $j$, and the local columns to be $j$ and the inactive zeros of $i$. In $D$ the local block is all ones, with $e-\beta$ rows and $e-\alpha$ columns, and both cross blocks are all ones. If the outside rectangle $X$ has $t$ rows and $w$ columns, its row sums are $w-1$ or $w$, and its column sums are $t-1$ or $t$. The higher sums occur on exactly the $\beta$ outside rows or $\alpha$ outside columns that had an active zero at the deleted endpoints.

When $t<w$, the sum at each row is at least $t$ while the sum at each column is at most $t$. For $t>0$ weighted neighbor counting gives a matching saturating the rows, and for $t=0$ the empty matching does this. Pair the extra outside columns with local rows and complete within the all-one local block. The case $w<t$ follows by transposition. When $t=w\ge2$, every proper nonempty set of $b$ outside rows has at least $b$ neighbors since $(t-1)b>t(b-1)$. All outside columns are nonempty, so Hall also holds for the full row set. For $t=w=1$ the exterior entry equals one unless $\alpha=\beta=0$. In the latter case both local sides have size $e\ge1$, so two cross edges match the outside pair and one local pair. The square case $t=w=0$ is entirely local. Thus $S_s>0$ throughout and the gap is strict.

## A star with attachments only at its center

Let the repeated columns be $b$, with excesses $e_b\ge1$, let $r$ be their count and $E=\sum_b e_b$. Take $r\ge2$ because the single-edge case already applies. There are $E+1-\ell$ inactive zero columns at the center, where $\ell\le E$ is its active zero count. Each repeated column $b$ has exactly $e_b+1$ inactive zero rows. These sets of rows are disjoint. Take all these rows and the center as local rows, and all repeated columns and inactive zero columns of the center as local columns. Switch at a largest excess $e_j$.

In $D$, the local dimensions are $L=E+r-1$ and $L-\ell$; the outside dimensions are $t$ and $t+\ell$. Every cross entry is one. Each local row misses at most one local column. A residual repeated column $b\ne j$ has $E+r-2-e_b>0$ local ones. Every other local column is full. For any set of at least two local columns every local row has a neighbor, and singletons have a neighbor by nonemptiness. Hall therefore saturates the local columns. Each outside row has sum $t+\ell-1$ in $X$; the outside column sums are at most $t$. For $\ell>0$, an exterior active zero at the center belongs to a column that must have a repeat in an outside row, so $t\ge1$. Weighted neighbor counting saturates all outside rows when $\ell>0$. The surplus rows and columns are then matched across the blocks. If $\ell=0$, $X$ has common margin $t-1$. For $t\ge2$ it has a perfect matching by Hall, for $t=0$ no matching is needed, and for $t=1$ one local matched pair supplies the two cross edges that cover the outside pair. This proves $S_s>0$.

The vector $v$ is $-1$ on the $e_j$ remaining zero rows of $j$, all of which are full rows of $D$. The vector $u$ is $e_b$ on each other repeated column $b$ and $-1$ on the other zero columns of the center, including any outside ones. For a negative product involving $a,b$, start with a matching in $D(a\mid b)$ and choose any local row $x$ seeing $b$. Append $ab$ if $x=a$; otherwise append $xb$ and, if $x$ previously used column $y$, move its edge to $ay$. Local rows in $D$ are binary including their edges to the outside. The output identifies $x$ in column $b$, and the use of $a$ identifies and allows restoration of any moved edge. Thus $(E+r-2-e_b)C_{ab}\le S_s$. The total negative contribution is at most
```math
e_j S_s\sum_{b\ne j}\frac{e_b}{E+r-2-e_b}
\le e_j S_s\frac{E-e_j}{E-e_j+r-2}.
```
This is strictly below $e_jS_s$ for $r\ge3$. For $r=2$ the sum is the other excess divided by $e_j$, which is strictly below one unless the excesses agree.

In the equal case $e_j=e_b=e$, choose $a$ from the remaining zero rows of $j$ and $b'$ from the other zero columns of $i$. There are $2e$ choices for $b'$, and $v_a u_{b'}=1$. To make this positive cofactor contribute at every positive $s$, find a perfect matching of $D(a\mid b')$.

- If $b'$ is local, the local block now has $2e$ rows and $2e-\ell$ columns. Its only potentially nonfull column is the remaining repeated column, with $e-1$ ones. When $e\ge2$, saturate the local columns and use the same outside and cross completion as above. When $e=1$ and $t>0$, use $t-1$ edges of an outside matching and send the free outside row to the empty repeated column. Saturate the remaining local columns and match the spare local rows to the spare outside columns. Here the outside matching of size $t-1$ exists by the preceding argument, including $t=1,\ell=0$.
- If $b'$ is outside, $\ell>0$ and $t\ge1$. Deleting $b'$ from $X$ leaves a matching of size at least $t-1$, so use $t-1$ of its edges. Match the one free outside row to the remaining repeated column. The other local columns are full, and after matching them, $\ell$ local rows and $\ell$ outside columns remain for the cross edges.

The only exception is $t=0,e=1$ with two repeats, which forces $\ell=0$ and $n=5$. The positive cofactor has a size-one matching there, so degrees three and four decrease. Degree two decreases by the leading term. In degree five the residual three-square board has one full row and two rows missing the same column; the leading term is 2, the sole negative term is $-2$ and the positive terms vanish. The switch produces the single-double board and ties at permanent 48.

## Iteration

A switch can only remove a negative edge from the active graph or reduce its excess. The only added zero is at $(a_0,c)$, whose two lines stay inactive. Therefore the active zeros can only disappear. In the first class, an endpoint that still has a repeat has at most one active zero, so all repeats remain eligible. In the forest class, process stars from the leaves toward the designated roots. A nonroot eligible leaf has at most one remaining bridge, incident to its center for a nonsingleton star. While all excess at that star is removed, its negative edges still form a star and the bridge can only disappear. Roots have no remaining active zeros. The strictly decreasing excess terminates at a binary board. The final switch has a single remaining repeat globally and is strict, so every nonbinary board in either class strictly exceeds the derangement permanent and the binary matching counts in all degrees from two. The general integrality conjecture remains open.

The classes include boards whose zeros have no transversal. For example, take three repeated entries of excess two on distinct rows and columns, with a directed three-cycle of active zeros after contraction. Each repeated column then has two inactive rows that share its zero as their only zero. The order-nine example has permanent 161,088, which falls to 153,880 after one switch. More generally the entry weights in a cycle or rooted forest need no upper bound independent of the order.

The local results also restrict a nonbinary permanent minimizer at this margin. For each negative component consisting of one repeat, at least one endpoint must have all its zeros on active lines. For a negative star with at least two edges, either a noncenter vertex has an active zero or all zeros at the center are active. An eligible switch would lower the permanent. The detached order-five tie can be followed by a strict single-repeat switch.

In each class the iteration also shows that the single-double orbit has the smallest nonbinary matching count in every degree from two. It is unique in the first class. In the forest class the only additional minimizing orbits occur for the order-five permanent, where the shared-row and shared-column double pairs also attain 48. Indeed every switch strictly lowers the degree in question until the single-double board is reached, except for the identified tie immediately before that board. Its permanent is $D_n+D_{n-2}+2D_{n-3}$, as in the [detached-star calculation](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7382927653), where $D_m$ is the number of derangements of $m$ labels.

Run the [integer checker](verify.py) with Python 3 to reproduce the [exact replay](exact.log). It counts matchings by column subsets, checks the switch identity and samples the local cases and the two iterated classes. It also evaluates small permanents directly from the permutation definition.
