# Sharp collision threshold on the derangement line

Let $A$ range over nonnegative integer matrices of order $n$ with every row and column sum equal to $k=n-1$. Define $C(A)=\sum_{ij}\binom{A_{ij}}2$. For an integer $H\ge0$, let $L_n(H)$ be the largest permanent among matrices with at most $H$ collisions, and $U_n(H)$ the smallest permanent among those with more than $H$ collisions. Put $d_n=n!/n^n$. For every fixed $M>0$, uniformly for $0\le H\le Mn^{2/3}$ as $n$ grows,

```math
\frac{k^2}{k^n d_n}\bigl(U_n(H)-L_n(H)\bigr)
=1-\frac{4\sqrt{2}}{3}\frac{H^{3/2}}{n}+O_M((H+1)/n).
```

Every extremizer defining $L_n(H)$ has $H$ collisions, and every extremizer defining $U_n(H)$ has $H+1$ collisions, for all sufficiently large $n$ depending on $M$. In particular, the first cutoff $H$ with $U_n(H)\le L_n(H)$ is $(9/32)^{1/3}n^{2/3}+O(n^{1/3})$. This extends the fixed collision bound and identifies where the collision count ceases to order permanent values at margin $n-1$. [Fixed collision bound](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7381390598) · [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

## The signed cubic term

Write $J$ for the all-ones matrix, $I$ for the identity, $B=J-A$, $X=A/k-J/n$, and $Y=(J-I)/k-J/n$. All lines of $B$ sum to one. Write the negative entries of $B$ as $-x$ with multiplicity. Then $C=\sum_x x(x+1)/2$, the number of positive entries of $B$ is $n+\sum_x x$, and

```math
\sum_{ij}(B_{ij}^2-I_{ij}^2)=2C,\qquad
\sum_{ij}(B_{ij}^3-I_{ij}^3)=-\sum_x(x^3-x).
```

Use the normalized polynomial $F(Z)=\mathop{\mathrm{per}}(J/n+Z)/d_n$ on the real space of matrices with all margins zero. The linear term vanishes, the quadratic term is $`n\|Z\|_F^2/(2k)`$, and the cubic term is $\alpha_n\sum Z_{ij}^3$ with $\alpha_n=2n^2/(3(n-1)(n-2))$. Let $G$ be the remainder starting at degree four. The uniform homogeneous coefficient estimates give $`\|D^2G\|\le K R^2`$ on balls $R\le1/12$, for an absolute $K$ and all sufficiently large $n$. Indeed, at radius $1/12$ the degree-$`j`$ homogeneous majorants $M_j$ satisfy a uniform bound on $\sum_{j\ge4}\binom j2 M_j(1/12)^{j-2}$. Polarization bounds each Hessian by $j(j-1)M_j R^{j-2}$. Each term then gains at least the factor $(12R)^2$ at smaller radius. [Lavi, §3, (4.6), and §5.2](https://yair-lavi.com/publications/zero-diagonal-permanent-minimum/paper.pdf) · [Earlier uniform majorant calculation](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7374865983).

To bound the change in $G$, permute columns so that the trace $s$ of $A$ is at most $C$. Take a maximum matching in the zero graph. If it misses $h$ rows, the alternating search from those rows reaches sets $S$ of rows and $T$ of columns with $T=N(S)$ and $|S|-|T|=h$. The degrees in this graph equal one plus the excess above one on the respective line. Comparing edges from $S$ into $T$ shows that $h$ plus the total excess on $S$ is at most the total excess on $T$, which is at most $C$. Completing the unmatched pairs costs at most one plus the row excess on each unmatched row. The completed permutation therefore costs at most $C$.

The trace controls the distance from $Y$ through the exact identities

```math
\|Y\|_F^2=1/k,\quad \|X\|_F^2=1/k+2C/k^2,\quad
\|X-Y\|_F^2=2(C+s)/k^2,\quad \langle Y,X-Y\rangle=-s/k^2.
```

The gradient of $G$ at $Y$ within the zero-margin space is a multiple of $Y$. Simultaneous row and column permutations fix $Y$ and preserve $G$, so its gradient has constant diagonal and constant off-diagonal and has zero margins. Since $DG(0)=0$, integrating the Hessian along $[0,Y]$ bounds the scalar multiple by $`O(\|Y\|_F^2)=O(1/n)`$. Whenever $`\|X\|_F^2=O(1/n)`$, Taylor's formula on $[Y,X]$ now gives $k^2|G(X)-G(Y)|=O(C/n)$, including the linear term at $Y$.

Define $\Delta(A)=k^2(F(X)-F(Y))$. Using $X=(J/n-B)/k$, the exact quadratic and cubic differences give

```math
\Delta(A)=\frac nk C+\frac{\alpha_n}k\left(\frac{6C}n+\sum_x(x^3-x)\right)+O(C/n)
= C+\frac{2}{3n}\sum_x(x^3-x)+O(C/n).
```

The last equality uses $C=O(n)$ from the norm formula and $0\le\sum_x(x^3-x)\le (2C)^{3/2}$. The upper bound follows from $\sum x^3\le (\sum x^2)^{3/2}$ and $\sum x^2\le2C$. In particular, the cubic correction is nonnegative.

## Extremizing on both sides of the cutoff

An isolated block of $B$ on $x+2$ row and column pairs has center entry $-x$ and ones from the center to each of the $x+1$ leaves in each direction. Its other entries vanish. It has line sums one and gives precisely $x(x+1)/2$ collisions in $A=J-B$. Disjoint blocks can be padded with identity pairs. A spread board uses $H+1$ blocks with $x=1$ and fits because $3(H+1)\le n$ eventually. Its normalized difference is $H+1+O((H+1)/n)$.

Any minimizer defining $U_n(H)$ has $F(X)$ bounded above by this spread competitor. The derangement alternating series gives $F(Y)=(n/k)^n D_n/n!=1+1/(2n)+O(n^{-2})$. Hence the competitor satisfies $n\log F(X)\le 1/2+o(1)$ uniformly over the specified range of $H$. The same upper bound holds at the minimizer. To localize it, select the $m=32$ columns of $A/k$ of largest squared distance from uniform. The sum of their squared distances is at least $`(m/n)\|X\|_F^2`$. In Lemma 2.1 of Lavi, expand each selected column's logarithmic factor using (2.6). The quadratic gives half the column's squared distance and higher terms are nonnegative after subtracting their uniform values. Writing $g(j)=d_j/d_{j-1}=(1-1/j)^{j-1}$ gives

```math
\log F(X)\ge \frac{m}{2n}\|X\|_F^2+\log\frac{d_{n-m}g(n)^m}{d_n}.
```

The last logarithm is $O_m(n^{-2})$, since $| (\log g)'(u)|\le 1/(2u(u-1))$ for $u>1$ by the logarithmic series. Thus $`\|X\|_F^2\le 1/32+o(1)<1/16`$. Lavi's Theorem 1.2(1) applies on this ball to every doubly stochastic matrix and gives $`F(X)\ge1+\|X\|_F^2/4`$. The spread upper bound then implies $`\|X\|_F^2=O(1/n)`$. [Lavi, Lemma 2.1 and Theorem 1.2(1)](https://yair-lavi.com/publications/zero-diagonal-permanent-minimum/paper.pdf).

At the minimizer the cubic term is nonnegative, so $\Delta(A)\ge(1-O(1/n))C$. If $C\ge H+2$, the lower bound exceeds the spread competitor for large $n$, since $(H+2)/n$ tends to zero. This proves that the minimizer has $H+1$ collisions and its normalized difference from the derangement board is $H+1+O((H+1)/n)$.

For $C\le H$, the norm formula already gives $`\|X\|_F^2=O(1/n)`$. Thus $\Delta(A)\le C+(2/(3n))(2C)^{3/2}+O(C/n)$. To approach this upper bound at $H$, choose the largest $x$ with $x(x+1)/2\le H$, then fill the remaining $r=H-x(x+1)/2\le x$ collisions with $r$ disjoint one-double blocks. The case $H=0$ uses the identity board for $B$. The construction uses $O(1+\sqrt H)$ row and column pairs. Since $0\le\sqrt{2H}-x\le 3$ for $H\ge1$, its sum of $x^3-x$ contributions differs from $(2H)^{3/2}$ by $O(H)$. The normalized maximum is therefore $H+(2/(3n))(2H)^{3/2}+O(H/n)$. For $H\ge1$, the main upper bound at $C\le H-1$ loses at least one against this board, and the errors are $o(1)$. This proves that every maximizer has exactly $H$ collisions.

Subtracting the two normalized values gives the claimed formula. Its leading part vanishes at $`H_*=(9/32)^{1/3}n^{2/3}`$. In a fixed fractional neighborhood of $`H_*`$ its derivative in $H$ has magnitude bounded above and below by positive constants times $n^{-2/3}$. The uniform remainder is $O(n^{-1/3})$ there. Consequently the gap is positive for every cutoff below $`H_*-Kn^{1/3}`$ and negative at a cutoff above $`H_*+Kn^{1/3}`$ for a sufficiently large absolute $K$. This gives the claimed location of the first failure of strict separation.

## Exact comparisons

For an isolated block of excess $x$, the signed matching polynomial in $B$ is $1+(x+2)t+(x+1)^2t^2$. The linear coefficient sums the center and the two sets of leaves. Each matching of size two uses one edge from each set of leaves, and no matching has size three. For a block of size $s$, substitute $t=-z/(1+z)$ and multiply by $(1+z)^s$ to get its polynomial of coefficients in the derangement basis. After choosing $i$ signed matches from $B$, the remaining labels inside the block can be assigned fixed points and the outside identity pairs must be avoided. This gives the coefficient $\sum_{i=0}^j(-1)^i r_i\binom{s-i}{j-i}$ multiplying $D_{n-j}$. The transformed polynomials multiply over blocks. A block of excess $x$ contributes $(1+z)^x(1-xz+x(x+1)z^2)$.

Run `python3 -I check_gap.py` to check this formula by direct permutation sums and compare the concentrated and spread boards. The latter comparison uses exact integers through order $13{,}824$. It finds strict inversions at order 64 with 16 and 17 collisions, and at larger orders including cutoffs near $(4/5)n^{2/3}$. The finite checks compare specific boards. The proof gives the asymptotics of the unrestricted extrema. [Checker](check_gap.py) · [Exact output](exact.log).
