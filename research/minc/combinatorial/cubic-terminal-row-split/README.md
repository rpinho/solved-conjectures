# Cubic integrality from splitting a terminal completion

Let $`u(n)`$ denote the minimum permanent among nonnegative integer matrices of order $`n`$ with all margins three, and $`v(n)`$ the minimum with one margin two on each shore and all others three. For $`n\geq3`$, if a cubic witness has permanent below $`\kappa v(n-2)`$, where $`\kappa=4(23+\sqrt7)/27`$, **every integer minimizer is binary**. The rational cutoff $`3799v(n-2)/1000`$ is included. This raises the previous cutoff $`122v(n-2)/33`$ and proves integrality at orders 51 through 54. The exact minima and the all-order conjecture remain open. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Previous cutoff](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7419364047) · [Voorhoeve, Section 2](https://ir.cwi.nl/pub/6832/6832D.pdf).

## Two competitors of the original order

Count parallel copies as separate edges. Write $`M=v(n-2)`$. Voorhoeve gives $`v(j+1)\geq4v(j)/3`$ and $`u(j)\geq3v(j)/2`$. An isolated triple costs at least $`3u(n-1)\geq6M`$. Suppressing a double removes its two vertices and joins their exterior neighbors by a new labeled edge. Matchings of the core through that label lift once and matchings avoiding it lift twice. Thus the original count is the core permanent plus the count avoiding the label, the latter at least $`4M/3`$. If the core contains a triple, its permanent is at least $`3u(n-2)`$. If it contains a double, a second suppression gives at least $`u(n-2)+v(n-2)`$. In either case the original permanent is at least $`23M/6`$, above the cutoff.

In the remaining case the core is simple. Delete the two endpoints of the inserted edge, leaving a graph $`H`$ of order $`n-2`$ with two distinct degree-two terminals on each shore. Let $`P`$ count perfect matchings of $`H`$, $`c_{ij}`$ those after deleting row terminal $`i`$ and column terminal $`j`$, $`C=\sum c_{ij}`$, and $`T`$ those after deleting all four terminals. The original permanent is $`P+2C`$. Replacing the four removed vertices by a $`K_{2,2}`$ with one leg at each vertex gives a binary competitor. With zero, two, or four legs used, its count is $`2P+C+T`$.

Complete $`H`$ by adding the two edges of either pairing between row and column terminals. The cubic completion has permanent $`P+Z+T`$, where $`Z`$ is the sum of the two cofactors in that pairing. Parallel copies in the completion are allowed. Replace any row vertex by three fresh rows. Give each fresh row one of the original row's three labeled edges and join it to both of two fresh columns. In every perfect matching exactly one of the three rows uses an old edge. Its label recovers the old matching, and the other two rows can match the new columns in exactly two ways. This gives a cubic competitor of the original order and permanent $`2(P+Z+T)`$.

Normalize $`x=P/M`$, $`y=C/M`$, $`t=T/M`$, and let $`z`$ be the smaller paired sum divided by $`M`$. If the original is a minimizer, both competitors give

```math
t\geq y-x,\qquad t\geq y-z-x/2.
```

The second inequality uses only that the row split is a cubic integer competitor. It can retain a parallel edge from the completion.

## The inequalities conflict below the cutoff

The inserted core edge belongs to a perfect matching by regular bipartite matching decomposition, so $`x>0`$. Deleting that edge gives $`y\geq4/3`$, and the core gives $`x+y\geq2`$. Adding just one edge to $`H`$ gives $`c_{ij}/M\geq1-x`$ for every $`i,j`$. Also, overlay a matching counted by $`P`$ with one counted by $`T`$, using two colors. Every terminal is incident to an edge of the first color. The alternating path starting from the first row terminal ends at a column terminal, by parity. Swap its colors. The two resulting matchings miss complementary terminal pairs. The path from the first row terminal is recovered from their overlay, so this is an injection. It gives $`PT\leq c_{11}c_{22}+c_{12}c_{21}`$. Bounding each product at its fixed sum yields

```math
0\leq z\leq y/2,\qquad 4xt\leq (y-z)^2+z^2.
```

Assume $`x+2y\leq3799/1000`$. Then $`4/3\leq y<2`$, since $`x+y\geq2`$. If $`x\leq14/15`$, subtract $`b=1-x`$ from all four normalized cofactors. Their nonnegative residuals sum to $`y-4b`$, so $`x\geq1-y/4\geq2/5`$. The two diagonal residual products together are at most $`(y-4b)^2/4`$, and therefore $`xt\leq y^2/4-by+2b^2`$. The gap to $`x(y-x)`$ is

```math
\frac13-\frac{(y-2)^2}{4}-3\left(x-\frac23\right)^2
\geq \frac13-\frac19-\frac{16}{75}=\frac{2}{225}.
```

This contradicts $`t\geq y-x`$.

If $`x\geq14/15`$, put $`r=x/y`$. The cutoff gives $`7/15\leq r\leq3397/4000<1`$. For $`0\leq z\leq x/2`$, the gap $`4x(y-z-x/2)-(y-z)^2-z^2`$ is concave in $`z`$. Its endpoint values divided by $`y^2`$ are $`4r-2r^2-1`$ and $`5r-9r^2/2-1`$. Both are concave in $`r`$ and strictly positive at $`7/15`$ and $`3397/4000`$. Hence the gap is positive and $`t<y-z-x/2`$. For $`x/2\leq z\leq y/2`$, the upper bound $`(y-z)^2+z^2`$ decreases, and its value at $`x/2`$ is already strictly below $`4x(y-x)`$ by the second endpoint calculation. Thus $`t<y-x`$. This proves strict descent up to and including the rational cutoff. For the exact constant $`\kappa`$, the same proof applies with $`r<(5+\sqrt7)/9`$. This upper endpoint is the larger root of $`5r-9r^2/2-1`$, while its smaller root is below $`7/15`$. The other endpoint polynomial $`4r-2r^2-1`$ stays positive on $`[7/15,1]`$. The small-$`x`$ case still uses only $`\kappa<4`$, and the nonbinary-core bound still exceeds $`\kappa`$.

## Exact witnesses

The certified bound $`v(20)\geq854`$ and the integer recurrence $`L_{j+1}=\lceil4L_j/3\rceil`$, seeded at $`L_{20}=854`$, give the comparisons below. [Seed certificate](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990).

| Order | Binary witness permanent | Lower bound for $`v(n-2)`$ | Largest integer strictly below $`3799L_{n-2}/1000`$ |
| ---: | ---: | ---: | ---: |
| 51 | 13,340,418 | 3,591,955 | 13,645,837 |
| 52 | 17,906,348 | 4,789,274 | 18,194,451 |
| 53 | 24,061,936 | 6,385,699 | 24,259,270 |
| 54 | 32,322,234 | 8,514,266 | 32,345,696 |

The first three witnesses appeared in previous partial results. The order-54 witness improves the previous bound of 32,363,234. It is a one-row, one-column cubic lift of the order-53 witness at edges (14, 29) and (42, 47), using zero-based indices. The files give the order, permanent, and decimal row masks with column zero at the least-significant bit. The C++ programs check all margins and independently count perfect matchings by residual branching and by joining complementary matching counts. Both use exact integers. The Bregman bound $`6^{54/3}<2^{64}`$ also bounds the matching counts on all square residual boards. The Python replay checks the inequalities with exact rationals and directly counts both competitors on small cubic graphs, including parallel completions. [Orders 51–52](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7422464553) · [Previous witnesses at orders 53–54](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7423437723).

```sh
python3 check.py
c++ -std=c++20 -O3 count_matchings.cpp -o /tmp/minc-count-completed-splits
/tmp/minc-count-completed-splits order*-binary.txt
c++ -std=c++20 -O3 count_halves.cpp -o /tmp/minc-count-completed-halves
/tmp/minc-count-completed-halves order*-binary.txt
```
