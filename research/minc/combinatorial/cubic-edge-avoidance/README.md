# Cubic integrality from edge avoidance in a terminal completion

Let $u(n)$ be the minimum permanent of a nonnegative integer matrix of order $n$ with every margin three. Let $v(n)$ be the corresponding minimum with one row and one column of margin two and all other margins three. If a cubic matrix of order $n\geq3$ has permanent at most $122v(n-2)/33$, some integer minimizer at that order is binary. If the witness is strictly below that cutoff, every integer minimizer is binary. This strengthens the previous $729v(n-2)/200$ criterion. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Previous criterion](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7418338492) · [Voorhoeve, Lemmas 1–2](https://ir.cwi.nl/pub/6832/6832D.pdf).

## Matchings in the terminal completion

Set $M=v(n-2)$ and count parallel copies separately. Voorhoeve gives $v(n-1)\geq4M/3$ and $u(n-1)\geq2M$. A triple edge is an isolated component and costs at least $3u(n-1)\geq6M$. Suppressing a double edge removes its endpoints and joins their remaining neighbors by a labeled edge. The permanent before suppression is the permanent of the resulting cubic core plus the permanent after deleting that labeled edge. If the core has a triple edge, its permanent is at least $3u(n-2)$. If it has a double and no triple, suppressing again gives a permanent of at least $u(n-2)+v(n-2)$. Either way a nonbinary core contributes at least $5M/2$, so the original contributes at least $5M/2+4M/3=23M/6$. Both bounds exceed the cutoff. In the remaining case, suppress a double edge to obtain a simple cubic graph containing the inserted edge $xy$. Delete $x,y$ to get $H$. Write $a_1,a_2$ and $b_1,b_2$ for its terminal pairs on opposite shores.

Write $P$ for the number of matchings of $H$ covering all vertices, $c_{ij}$ for the number when $a_i,b_j$ are removed, $C$ for the sum of the four $c_{ij}$, and $T$ for the number when all four terminals are removed. The old permanent is $P+2C$. Replacing the four interior vertices by a $K_{2,2}$, with one terminal leg per interior vertex on the appropriate side, gives a binary competitor of permanent $2P+C+T$. The previous argument gives $P>0$, $C\geq4M/3$, $P+C\geq2M$, $P+c_{ij}\geq M$, and $PT\leq c_{11}c_{22}+c_{12}c_{21}$. In particular, the product bound follows by overlaying the two matchings counted by $PT$ and exchanging the colors on the alternating path from $a_1$. [Full suppression and switch argument](https://github.com/rpinho/solved-conjectures/tree/6d4ba098662e831c520d497dc5ba6d3f319d6aaa/research/minc/combinatorial/cubic-two-completions).

Complete $H$ by adding two edges in either terminal pairing, and let $U$ count the resulting cubic matchings. For one of the two added edges, let $E$ count matchings using that particular copy. At either endpoint of the added edge, deleting either of the two other incident edge copies leaves a deficient graph of order $n-2$. Each deletion therefore leaves at least $M$ matchings. Summing the two counts gives $U+E$, since a matching through the added edge survives both deletions and every other matching survives exactly one. Thus $U+E\geq2M$. This remains true when the added edge is parallel to an existing edge.

Choose the pairing whose two cofactors sum to the smaller value. Normalize $x=P/M$, $y=C/M$, $t=T/M$ and let $z$ be that smaller sum divided by $M$. In the completion, $U/M=x+z+t$. The two counts through the added copies sum to $M(z+2t)$. Averaging the two edge-avoidance inequalities and bounding the cofactor products inside each pairing gives
```math
x+\frac32z+2t\geq2,\qquad
0\leq z\leq y/2,\qquad
t\leq f(z):=\frac{(y-z)^2+z^2}{4x}.
```

## Strict descent below the cutoff

Set $K=122/33$ and assume $x+2y\leq K$. The goal is $t\leq y-x$, with strict inequality when $x+2y<K$. We have $4/3\leq y\leq K-2<2$. For $x\leq14/15$, each normalized cofactor is at least $m=1-x$. Their nonnegative residuals sum to $y-4m$. Hence $x\geq1-y/4\geq2/5$. Bounding the sum of opposite residual products by $(y-4m)^2/4$ gives $xt\leq y^2/4-my+2m^2$. The gap from $x(y-x)$ is bounded below by
```math
\frac13-\frac{(y-2)^2}{4}-3\left(x-\frac23\right)^2
\geq \frac13-\frac19-\frac{16}{75}=\frac{2}{225}>0.
```

For $x\geq14/15$, the possible $(x,y)$ lie in the triangle with vertices in the table below. Set $z_0=2(2+x-2y)/3$, so $x+3z_0/2+2(y-x)=2$. The affine inequalities $0\leq z_0\leq y/2$ and $y<3x/2$ hold at all three vertices and thus throughout the triangle. Consequently $f$ decreases and $x+3z/2+2f(z)$ increases on $[0,y/2]$, by differentiating the two polynomials in $z$.

It suffices to show $f(z_0)\leq y-x$. If $z<z_0$, strict monotonicity of $x+3z/2+2f(z)$ contradicts $x+3z/2+2t\geq2$. Thus $z\geq z_0$ and $t\leq f(z)\leq f(z_0)\leq y-x$. When $f(z_0)<y-x$, the last inequality is strict.

After multiplying by $4x$, the gap is $D=4x(y-x)-(y-z_0)^2-z_0^2$. Its quadratic part is $(-44x^2+80xy-65y^2)/9$. This is negative definite since $44\cdot65>40^2$, so $D$ is concave and bounded below by its least vertex value.

| $x$ | $y$ | $z_0$ | $D$ |
| ---: | ---: | ---: | ---: |
| $14/15$ | $4/3$ | $8/45$ | $256/2025$ |
| $34/33$ | $4/3$ | $8/33$ | $0$ |
| $14/15$ | $76/55$ | $56/495$ | $12736/245025$ |

Concavity gives $D\geq0$. The only vertex with zero gap satisfies $x+2y=K$, so $D>0$ when $x+2y<K$. The binary competitor therefore has at most the old permanent, with strict descent below the cutoff. Applying this to a minimizer proves both claims.

The scalar inequalities permit equality at $x=34/33$, $y=4/3$, $z=8/33$, $t=10/33$, with normalized cofactors $4/33,4/33$ in the smaller pairing and $18/33,18/33$ in the other. This is an equality case for the inequalities and establishes no graph realization.

## Independent review

Claude Sonnet independently derived the selected-deletion inequality and checked the scalar cutoff by comparing its upper and lower bounds for $t$ as functions of $z$. Claude Opus checked the same variable split at a preliminary cutoff. The rational replay below certifies the stated endpoint and its equality case. The graph reduction is the same suppress-and-replace argument reviewed for the prior criterion.

## Exact replay

| Order | Binary witness permanent | Largest integer strictly below the certified cutoff |
| ---: | ---: | ---: |
| 47 | 4,142,420 | 4,201,665 |
| 48 | 5,582,412 | 5,602,221 |

The seed $v(20)\geq854$ and the recurrence $v(m+1)\geq\lceil 4v(m)/3\rceil$ give the witness cutoffs. The witness verifier checks every margin and counts perfect matchings by exact column-set dynamic programming. A separate recursive matching counter, branching on a vertex of minimum remaining degree on either shore, reproduces the counts. [Deficient seed and certificate](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990).

```sh
python3 check_cutoff.py
c++ -std=c++20 -O3 count_matchings.cpp -o /tmp/minc-count-matchings
/tmp/minc-count-matchings order*-binary.txt
```
