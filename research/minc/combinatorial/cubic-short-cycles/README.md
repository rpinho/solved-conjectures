# Short cycles through a suppressed double in a cubic permanent minimizer

Let $`v(j)`$ be the minimum permanent of order-$`j`$ nonnegative integer matrices with one row and one column of sum two and all other margins three. Let $`L_j`$ be a certified integer lower bound for $`v(j)`$. Suppose an order-$`n`$ cubic permanent minimizer has a double whose suppression leaves a simple core. If the inserted core edge lies on a cycle of length at most $`2r`$, its permanent is at least

```math
\min\bigl(4L_{n-2},\; (2+\rho)B(n-1,r)\bigr),
\qquad \rho=\frac{5+\sqrt7}{9},
```

where $`B(j,r)`$ is defined below. With the witnesses in this directory, such an edge avoids cycles of lengths four, six and eight at order 55, and avoids four-cycles at orders 56 through 58. The criterion gives a necessary condition on a nonbinary minimizer. The exact minima and binary attainment at these orders remain open in this application. [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

## Propagating the distance between two deficient vertices

Let $`u(j)`$ denote the unrestricted cubic minimum at order $`j`$. Voorhoeve proves $`u(j)\geq 3v(j)/2`$ and $`v(j)\geq 4v(j-1)/3`$ for the respective nonnegative integer classes. Define

```math
\begin{aligned}
B(j,1)&=\left\lceil 3L_{j-1}/2\right\rceil,
\\ B(j,r)&=\min\left(\left\lceil 3L_{j-1}/2\right\rceil,\ L_{j-1}+\left\lceil B(j-1,r-1)/3\right\rceil\right)\qquad(r\ge2).
\end{aligned}
```

An order-$`j`$ deficient board whose terminals have distance at most $`2r-1`$ has permanent at least $`B(j,r)`$, provided the lower bounds are available down to $`j-r`$. Use a shortest path from the deficient row to the deficient column. If the row has a double, its expansion gives twice the permanent of a cubic or deficient board of order $`j-1`$, at least $`2L_{j-1}`$. Otherwise, delete the deficient row and merge its two neighbor columns. Expansion along the row proves that this preserves the permanent. If the terminals are adjacent, the merged column has degree three, giving the lower bound from $`u(j-1)`$.

For nonadjacent terminals the merged column has degree four. Construct four children by deleting each of its four labeled edges in turn. Each child has one row and one column of degree two. In the sum of their permanents each matching of the merged board occurs three times. In the child that deletes the label of the second edge on the chosen path, the next row becomes deficient and the original column terminal remains deficient. The remaining part of the path uses neither merged column: its next column cannot be the other neighbor of the original deficient row, since then the original path was not shortest. The remainder therefore gives a path shorter by two edges in that child. The other three children each have permanent at least $`L_{j-1}`$. Dividing by three and rounding proves the recurrence. [Voorhoeve, Section 2](https://ir.cwi.nl/pub/6832/6832D.pdf).

## Applying the bound to the inserted edge

Let $`C`$ count perfect matchings of the core after deleting the inserted edge and let $`P`$ count those using it. The original permanent is $`P+2C`$. If the inserted edge lies on a cycle of length at most $`2r`$, its endpoints in the deficient board are at distance at most $`2r-1`$. Thus $`C\geq B(n-1,r)`$.

The terminal completion proof gives the stronger scalar consequence

```math
P+2C\geq\min\bigl(4v(n-2),\;(2+\rho)C\bigr).
```

For this consequence, use the previous normalized variables $`x=P/v(n-2)`$, $`y=C/v(n-2)`$, $`t=T/v(n-2)`$, and $`z`$ the smaller normalized paired cofactor sum. Suppose $`x+2y<4`$. The core and the deleted-edge bound give $`x+y\geq2`$ and $`y\geq4/3`$, hence $`y<2`$. If $`x\leq14/15`$, the shifted-cofactor calculation from the terminal completion proof applies verbatim using just $`4/3\leq y<2`$. It gives $`xt<x(y-x)`$, contradicting the four-leg competitor. Otherwise $`x/y>7/15`$. Assuming $`x/y<\rho`$, the two endpoint gaps $`4s-2s^2-1`$ and $`5s-9s^2/2-1`$, with $`s=x/y`$, are positive. The same split of the $`z`$ interval at $`x/2`$ forces either $`t<y-z-x/2`$ or $`t<y-x`$. Both contradict minimality by the terminal completion and four-leg competitors, respectively. Therefore $`x/y\geq\rho`$ whenever $`x+2y<4`$, as required. [Terminal completion and endpoint calculations](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7430322224).

## Exact applications

Seed the recurrence $`L_{j+1}=\lceil 4L_j/3\rceil`$ with $`L_{20}=854`$. Use the rational lower bound $`2+\rho>2849/1000`$. The last column rounds down the resulting rational lower bound for a hypothetical minimizer with the stated cycle. The strict comparisons establish the exclusions.

| Order | Binary witness permanent | Cycles excluded through length | Lower bound, rounded down |
| ---: | ---: | ---: | ---: |
| 55 | 43,179,106 | 8 | 43,208,039 |
| 56 | 58,303,849 | 4 | 59,295,245 |
| 57 | 78,223,420 | 4 | 79,060,328 |
| 58 | 105,028,106 | 4 | 105,413,772 |

The decimal row masks have column zero at the least significant bit. The order-55 witness was found by degree-preserving switches of a lift of the previous order-54 witness. The other three are earlier witnesses. The previously proved simultaneous-suppression criterion shows all minimizers at these four orders have at most one double and that a nonbinary minimizer has a simple 3-edge-connected suppressed core. [Seed certificate](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990) · [Order 55 structural criterion](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7423437723) · [Orders 56–58 witnesses and structure](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7425971096).

The first check tests the deficient-row expansion and the marked child against direct permanent counts. The two compiled counters independently verify the witness permanents by minimum-residual-degree branching and complementary matching dynamic programming, respectively.

```sh
python3 check.py
c++ -std=c++20 -O3 count_matchings.cpp -o /tmp/minc-cycle-branching
/tmp/minc-cycle-branching order*-binary.txt
c++ -std=c++20 -O3 count_halves.cpp -o /tmp/minc-cycle-complementary
/tmp/minc-cycle-complementary order*-binary.txt
```
