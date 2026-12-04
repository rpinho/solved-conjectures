# A stronger cubic integrality criterion from two completions

Let $u(n)$ be the minimum permanent over nonnegative integer matrices of order $n$ with all margins three, and $v(n)$ the minimum when one marked row and one marked column have margin two and all others have margin three. For $n\geq3$, if a cubic witness of order $n$ has permanent at most $729v(n-2)/200$, every cubic minimizer at that order is binary. This strengthens the earlier $18v(n-2)/5$ criterion. The new ingredient is to complete a four-terminal graph in both possible ways. The two lower bounds on the resulting cubic permanents rule out the most unbalanced cofactor profiles. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Previous criterion](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7417322799) · [Voorhoeve, Lemmas 1–2](https://ir.cwi.nl/pub/6832/6832D.pdf).

## Reduction and the two completions

Count parallel copies separately in the bipartite multigraph of the matrix. Set $M=v(n-2)>0$. Voorhoeve gives $v(n-1)\geq4M/3$ and $u(n-1)\geq2M$. A triple edge forms an isolated component and costs at least $3u(n-1)\geq6M$. Suppress a double edge by removing its two ends and adding a labeled edge $xy$ between their other neighbors. Let $P$ and $C$ be the counts through and avoiding $xy$. Then the old permanent is $P+2C$, and $C\geq v(n-1)$. If the core contains a triple or double edge, its permanent is at least $5M/2$, by isolating the triple or applying suppression again and using $u(n-2)+v(n-2)\geq5M/2$. Hence the old permanent is at least $23M/6$, above the cutoff.

In the simple core, delete $x,y$ to obtain $H$. The terminals $a_1,a_2$ are the two remaining neighbors of $y$ and $b_1,b_2$ the two remaining neighbors of $x$. Let $c_{ij}$ count matchings of $H$ with $a_i,b_j$ removed, and let $T$ count matchings with all four terminals removed. Expanding shows $P=\mathrm{per}(H)$ and $C=\sum_{i,j}c_{ij}$. Also $P>0$, since the core decomposes into three perfect matchings. Replace the interior on $x,y$ and the two suppressed vertices by a $K_{2,2}$, attaching one exterior leg to each vertex on its original side. The competitor is binary. Using zero, one or two legs on each side gives permanent $2P+C+T$. Overlay a perfect matching of $H$ with one missing all four terminals in a second color. Swapping the colors of the alternating path from $a_1$ injects into the ordered pairs counted by $c_{11}c_{22}+c_{12}c_{21}$. The overlay and its path from $a_1$ recover the input. Thus $PT\leq c_{11}c_{22}+c_{12}c_{21}$. [Previous switch proof and replay](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7417322799).

Adding a single new copy of $a_i b_j$ gives a deficient board of order $n-2$, so $P+c_{ij}\geq M$. Adding two copies at the two distinct positions in either terminal pairing gives a cubic board of order $n-2$. The two resulting bounds are
```math
P+c_{11}+c_{22}+T\geq3M/2,\qquad
P+c_{12}+c_{21}+T\geq3M/2.
```
These expansions count matchings using zero, one or both added copies. They apply when a terminal edge was already present, since the definitions of $u$ and $v$ allow integer entries.

## The cutoff

Normalize $x=P/M$, $y=C/M$, $t=T/M$ and $z=\min(c_{11}+c_{22},c_{12}+c_{21})/M$. Set $K=729/200$. Then $x>0$, $y\geq4/3$, $x+y\geq2$, and we assume $x+2y\leq K$. We show $t<y-x$, so the binary replacement strictly lowers the permanent. The cofactor products and the cubic completions give
```math
0\leq z\leq y/2,\qquad
t\leq f(z):=\frac{(y-z)^2+z^2}{4x},\qquad
x+z+t\geq3/2 .
```

For $x\leq14/15$, set $m=1-x>0$. Subtract $m$ from each normalized cofactor. Their nonnegative residuals sum to $y-4m$, and the sum of opposite residual products is at most $(y-4m)^2/4$. It follows that $xt\leq y^2/4-my+2m^2$. The gap between $x(y-x)$ and that upper bound is
```math
\frac13-\frac{(y-2)^2}{4}-3\left(x-\frac23\right)^2 .
```
If $2/3\leq x\leq14/15$, this is at least $2/225$ since $4/3\leq y\leq K-2\leq2$. If $x\leq2/3$, then $0\leq2/3-x\leq y-4/3$ by $x+y\geq2$. The resulting lower bound is concave in $y$, and its values at $4/3$ and $K-2$ are $2/9$ and $1667/160000$, both positive.

For $x\geq14/15$ put $z_0=1/6$. Now $4/3\leq y\leq(K-14/15)/2$ and $x>y/2$. The function $f$ is decreasing on $[0,y/2]$, while $z+f(z)$ is increasing there. We claim
```math
x+z_0+f(z_0)<3/2,\qquad f(z_0)< y-x.
```
For each inequality, multiply the gap by $4x$. The resulting quadratics are concave in $x$ for fixed $y$, so it suffices to take $x=14/15$ and $x=K-2y$. After either substitution they are concave in $y$. Both can therefore be checked at the three vertices of the triangle. The exact gaps multiplied by $4x$ are as follows.

| $x$ | $y$ | Completion gap | Descent gap |
| ---: | ---: | ---: | ---: |
| $14/15$ | $4/3$ | $47/450$ | $47/450$ |
| $587/600$ | $4/3$ | $31/90000$ | $31/90000$ |
| $14/15$ | $1627/1200$ | $74071/1440000$ | $195031/1440000$ |

If $z\leq z_0$, monotonicity gives $x+z+t\leq x+z_0+f(z_0)<3/2$, contradicting the cubic completion bound. Thus $z>z_0$ and $t\leq f(z)\leq f(z_0)<y-x$. This proves strict descent at the cutoff. A witness meeting the cutoff bounds the minimum, so every minimizer is binary.

The inequalities above allow a limiting point with $y=4/3$, $z=1/6$, $t=y-x$, and $x=2/3+\sqrt{7/72}$. At this point both bounds on $t$ are equalities. Its total $x+2y=10/3+\sqrt{7/72}$ is about 3.645138. This shows how little room remains to improve the cutoff using only these inequalities. The point specifies real parameters in the inequalities and carries no graph existence claim.

## Independent review

Claude Opus rebuilt the switch, the alternating-path inequality, and the terminal-completion argument, and verified a first cutoff of $29/8$ by a polygon decomposition. Claude Sonnet independently checked the normalized inequalities at $729/200$ by a different polygon decomposition. Exact rational evaluation checks both the proof's triangle vertices and the independent polygon calculation. The witness counts agree across the included column-set dynamic program and a recursive matching count that branches on either shore.

## Exact replay

| Order | Binary witness permanent | Certified cutoff |
| ---: | ---: | ---: |
| 45 | 2,300,822 | 2,330,212 |
| 46 | 3,095,210 | 3,106,950 |

The seed $v(20)\geq854$ and the exact ceiling recurrence give the cutoffs used by the checker. Each witness lists the order, permanent and row masks, with bit zero labeling column zero. The verifier checks each margin and counts perfect matchings by exact column-set dynamic programming. The result establishes integrality at the certified orders without determining their minimum values. [Deficient seed and its certificate](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990).

```sh
python3 check_cutoff.py
```
