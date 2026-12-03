# The lowest permanent values at margin $n-1$

Let $A$ have order $n$, nonnegative integer entries, and all row and column sums $n-1$. Write $C(A)=\sum_{ij}\binom{a_{ij}}2$ and let $D_j$ count derangements, with $D_0=1$. For every fixed integer $H\ge1$, all matrices with $C(A)\le H$ have strictly smaller permanent than every matrix with $C(A)>H$ for sufficiently large $n$ depending on $H$. The values below this separation have a finite description using signed blocks of order at most $3H$. The formulas from those blocks can be ordered lexicographically by their coefficients of $D_n,D_{n-1},\ldots,D_{n-3H}$ once $n$ is sufficiently large.

For $H=2$, the separation holds at every $n\ge199$. The first six distinct permanent values, in increasing order, are the values in the table below. This gives a partial theorem on [Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

## Finite block description

Set $B=J-A$. Its entries are integers bounded above by one and each line sums to one. Call a row or column active if it contains a negative entry of $B$. Let $r$ and $c$ be the numbers of active rows and columns, let $E$ be the sum of the absolute values of the negative entries, and let $q$ be the number of positive entries in the active rectangle. Then $r,c\le E\le C(A)$. The active rows have $r+E$ positive entries in total, so $r+E-q$ inactive columns meet an active row. Similarly $c+E-q$ inactive rows meet an active column. Every inactive line has exactly one positive entry, of weight one. Hence $B$ consists, after separate permutations on the two sides, of a block of size $r+c+E-q\le3C(A)$ and isolated identity pairs. If there are no negatives, all pairs are isolated.

For fixed $H$, enumerate the finitely many active rectangles with entries at most one, a negative entry in each line, and $\sum_{b<0}\binom{1-b}2\le H$. Each row and column must have sum at most one. Attach exactly as many leaves on each line as needed to reach sum one. This produces a square block by the two leaf counts above. For $n\ge3H$ each block can be padded with isolated pairs to order $n$ and gives an admissible $A=J-B$. It suffices to pad all blocks to a common size $s=3H$ first.

For a common padded block, let $r_i$ be the signed sum over its size-$`i`$ matchings, with the weight of a matching the product of its entries. Expanding $`\mathop{\mathrm{per}}(J-B)`$ over the entries chosen from $B$ gives a linear combination of derangement numbers.

```math
\mathop{\mathrm{per}} A=\sum_{j=0}^s v_jD_{n-j},\qquad
v_j=\sum_{i=0}^j(-1)^i r_i\binom{s-i}{j-i}.
```

Indeed, after choosing $i$ matched pairs in the block, inclusion–exclusion on the $n-s$ outside identity pairs counts completions avoiding these pairs. Label the remaining rows and columns so the outside pairs are diagonal. Classifying the permutations by which of the $s-i$ unrestricted labels are fixed gives the formula. The first three entries of the vector are $1,0,C(A)$. To verify this, $r_0=1$, $r_1=s$, and
```math
2r_2=s^2-2s+\sum_{ij}B_{ij}^2=s^2-s+2C(A).
```
The first expression excludes collisions in rows and columns, and the second uses $\sum(B_{ij}^2-B_{ij})=2C(A)$. For each fixed $s$, $D_{m-1}/D_m\to0$ as $m\to\infty$, so the first differing coefficient decides the ordering eventually. Equal vectors give the same permanent for every order in which their blocks fit. There are finitely many vectors, which permits a common eventual order.

## Separation for every fixed collision bound

Put $k=n-1$, $d_n=n!/n^n$, $X=A/k-J/n$, $Y=(J-I)/k-J/n$, and $`F(Z)=\mathop{\mathrm{per}}(J/n+Z)/d_n`$. The binary board has permanent $D_n$. Let $T$ be the largest permanent of the matrices with $C(A)\le H$. The finite block formula gives
```math
k^2\left(\frac{T}{k^n d_n}-F(Y)\right)=H+o(1).
```
In fact one can realize $C=H$ by taking $H$ disjoint one-double blocks. The expansion holds uniformly over the finite list because $D_{n-2}/(n-2)!\to e^{-1}$, $(n/k)^n\to e$, and the remaining, fixed-index terms start at order $n^{-3}$ after normalization by $k^n d_n$.

On the sublevel $`\mathop{\mathrm{per}}A\le T`$, use $F(Y)\le1+0.51/k$ and the selected-column capacity bound with $m=32$ to get
```math
\|X\|_F^2\le \frac{2n}{m}\log F(X)+\frac{n(m-1)}{2(n-m)(n-m+1)}.
```
The right side has upper limit at most $1.02/32<1/16$. The local absolute comparison $`F(X)\ge1+\|X\|_F^2/4`$ now gives a uniform squared radius $R^2=O(1/n)$ on the sublevel. Enlarge it if needed to include $`\beta^2=\|Y\|_F^2=1/k`$.

The earlier centered comparison gives $F(X)-F(Y)\ge(n/k-g-4L(R))C(A)/k^2$. Here $g=O(1/n)$ and $L(R)$ is the nonnegative sum of the degree-$`j`$ terms $\binom j2 M_j(2\beta^{j-2}+R^{j-2})/3$ for $j\ge4$. The uniform bound $\sum_{j\ge4}\binom j2 M_j(1/12)^{j-2}<0.034$ applies from order 600. Since $\beta\le R\le1/12$ eventually and $j-2\ge2$, it gives $L(R)\le0.034(12R)^2=O(1/n)$. Therefore $C(A)>H$ would require $k^2(F(X)-F(Y))\ge(1-o(1))(H+1)>H+o(1)$ for large $n$. This contradicts the cutoff. The centered comparison and coefficient bounds are from the [derangement-line proof](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7374865983). The capacity, local and homogeneous estimates use [Lavi's preprint](https://yair-lavi.com/publications/zero-diagonal-permanent-minimum/paper.pdf).

## The six values for two collisions

A positive cross is an entry of $B$ equal to one in an off-diagonal position of the active two-by-two block with the doubles at opposite corners. With two doubles sharing a row or column, both entries of the active rectangle are already negative. With disjoint doubles, the number of positive crosses is zero, one, or two. One-cross choices are equivalent by a simultaneous swap of the active rows and columns. The leaves are forced in every case. Thus each row of the table specifies one row-and-column permutation orbit except the shared-line row, where the shared-row and shared-column cases are two transpose orbits with the same permanent.

Write $D^{(j)}=D_{n-j}$ in the table. Every signed polynomial uses the block padded to six pairs.

| Configuration | Signed rook polynomial | Permanent minus $D_n$ |
| --- | --- | --- |
| Binary | $(1+t)^6$ | $0$ |
| One double | $1+6t+16t^2+22t^3+15t^4+4t^5$ | $D^{(2)}+2D^{(3)}$ |
| Two doubles sharing a line | $1+6t+17t^2+24t^3+12t^4$ | $2D^{(2)}+4D^{(3)}-3D^{(4)}-4D^{(5)}$ |
| Disjoint doubles, one cross | $1+6t+17t^2+24t^3+16t^4+4t^5$ | $2D^{(2)}+4D^{(3)}+D^{(4)}$ |
| Disjoint doubles, no crosses | $1+6t+17t^2+24t^3+16t^4$ | $2D^{(2)}+4D^{(3)}+D^{(4)}+4D^{(5)}+4D^{(6)}$ |
| Disjoint doubles, two crosses | $1+6t+17t^2+24t^3+17t^4+6t^5+t^6$ | $2D^{(2)}+4D^{(3)}+2D^{(4)}$ |

The table follows by enumerating matchings in the forced block and applying the formula for $v_j$. The [exact checker](verify_levels.py) computes each vector and compares the permanent formula against direct permutation summation at orders six through nine. The displayed order is strict for $n\ge10$. For the shared-line gap over one double, put $m=n-2$. Then $D_m\ge(m-1)(m-2)D_{m-2}$ and $D_{m-3}\le D_{m-2}$, so $D_m$ alone dominates the two negative terms. For the final gap, put $m=n-4\ge6$. The recurrence $D_m=(m-1)(D_{m-1}+D_{m-2})$ gives
```math
\frac{4D_{m-1}+4D_{m-2}}{D_m}=\frac4{m-1}<1.
```
The other gaps are immediate from the table and the positivity of the derangement counts involved.

### Explicit localization for $H=2$

Use the final value in the table as $T$. For $n\ge600$, the alternating series for derangements gives $D_j\le3j!/8$ for $j\ge4$, and $(n/k)^n\le e^{n/k}<3$. It follows that
```math
k^2\left(\frac{T}{k^n d_n}-F(Y)\right)
\le \frac98 \left(2+\frac4{n-2}+\frac2{(n-2)(n-3)}\right)
<\frac{23}{10}.
```
The bound for $F(Y)$ then gives $F(X)\le1+(257/500)/k$ on the sublevel. Substitution in the selected-column bound with $m=32$ gives a squared radius below $1/16$. Both terms after replacing $\log F(X)$ by $(257/500)/k$ decrease for $n\ge600$. The local comparison gives $`\|X\|_F^2\le4(257/500)/k<1/144`$. At radius $1/12$, the earlier centered comparison has $n/k-g-4L(R)>83/100$. Therefore $C(A)\ge3$ would exceed the cutoff because $3(83/100)>23/10$.

For $199\le n\le599$, the [exact rational certificate](verify_levels.py) uses the selected-column bound with one zero omitted per column, followed by the centered estimates on the real zero-margin space. The starting radius uses an exact integer-grid bisection with a fourth-degree lower Taylor polynomial for the exponential. At a radius $R$, the Taylor comparison gives a collision cap from the known cutoff gap when $n/k-g-4L(R)>0$. Independently, the absolute expansion and cubic floor $-2n/(3k^3)$ give
```math
\|X\|_F^2\le \frac{T/(k^n d_n)-1+2n/(3k^3)}{n/(2k)-\sum_{j\ge4}M_jR^{j-2}}
```
when the denominator is positive. Intersect these bounds and round the resulting upper bound on $C(A)$ down before updating the squared radius $1/k+2C(A)/k^2$. The checker certifies all 401 orders in at most three evaluations with upward-rounded coefficients and square roots. The explicit six-level claim starts at order 199. [Exact replay](exact.log).
