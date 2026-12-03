# The first nonbinary permanent at margin $n-1$

Let $A$ be an $n\times n$ nonnegative integer matrix with all line sums $n-1$. Write $D_j$ for the derangement number, with $D_0=1$. The minimum permanent among nonbinary $A$ is

```math
T_n=D_n+D_{n-2}+2D_{n-3}
```

for every $n\ge197$. It is attained precisely by the matrices with one double entry and all other entries binary. They form one orbit under independent row and column permutations. If every line has at most two zeros, the same unique orbit minimizes every size-$`j`$ matching count among nonbinary matrices, for every $n\ge12$ and $2\le j\le n$. The conclusion also holds at zero cap three for $n\ge31$. A matching counts parallel copies separately. These results give a sharp gap above the binary minimum on part of one margin of Conjecture 24. [Conjecture statement](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

## The final switch

In the signed complement $J-A$, the number of positive entries on a line is one plus its total excess above one. For a matrix with one double, the only rows or columns with two positive entries are the two endpoints of the double. The other positive entries touching those endpoints connect to four degree-one vertices. All remaining positive entries form isolated pairs. The signed complement is therefore a direct sum of an identity matrix and the block

```math
B_1=\begin{pmatrix}-1&1&1\\1&0&0\\1&0&0\end{pmatrix}.
```

For a signed block $B$, let $R_B(t)$ be its matching polynomial using the product of the weights on each matching. Here $R_{B_1}=1+3t+4t^2$. Comparing with $R_{I_3}=(1+t)^3$ gives $t^2-t^3$. If the change in the signed polynomial of an $s$-pair block is $c_i t^i$, its contribution to the permanent change is $(-1)^i c_i$ times the number of permutations on $n-i$ labels that avoid the $n-s$ fixed points from the untouched identity block. To see this, expand the permanent as a signed sum over chosen entries of $J-A$. After fixing the entries inside the block, sum over the remaining forbidden diagonal positions by inclusion–exclusion. The number of permitted permutations is $\sum_{h=0}^{s-i}\binom{s-i}{h}D_{n-i-h}$, by classifying which of the $s-i$ unrestricted labels are fixed. The one-double gap is consequently $D_{n-2}+2D_{n-3}$.

At margin $n-1$ the previously verified switch takes a rectangle of the form $`\left(\begin{smallmatrix}m&0\\0&\ell\end{smallmatrix}\right)`$ to $`\left(\begin{smallmatrix}m-1&1\\1&\ell-1\end{smallmatrix}\right)`$ with $m\ge2$ and $\ell\ge1$. For zero cap two it preserves the cap and strictly decreases each matching count of size two or more at $n\ge12$. The same conclusion holds at zero cap three and $n\ge31$. The switch decreases total excess by one or two. Iterate until a binary matrix is reached. If the final switch removes one excess unit, its input is the one-double matrix. [Earlier switch theorem](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7373660167).

If the final switch removes two excess units, its input has exactly two doubles at opposite corners and zeros at the other two corners. Each of these four endpoints has one additional zero, and those four additional zeros meet distinct leaves on their respective sides. The remainder consists of isolated zero pairs, so the signed complement has one block

```math
B_2=\begin{pmatrix}-1&1&1&0\\1&-1&0&1\\1&0&0&0\\0&1&0&0\end{pmatrix}.
```

The coefficients of $R_{B_2}$ in degrees zero through four are $(1,4,8,4,1)$. For example, with both leaf rows unmatched, the contribution is the polynomial of the first two rows, $1+2t+3t^2$. With exactly one leaf row matched the contribution is $2t(1+2t+t^2)$. With both leaf rows matched the contribution is $t^2(1+t)^2$. Their sum gives the listed coefficients. Relative to $B_1$ padded with a single forbidden pair, the difference is $t^2+t^4$. The two-double board therefore exceeds the one-double board by $D_{n-2}+2D_{n-3}+2D_{n-4}>0$. The same argument for a matching count of size $j$ replaces each permutation completion by a size-$`(j-i)`$ matching on the residual board, where only the untouched diagonal pairs are forbidden. Each occurring coefficient has positive sign and the term at $i=2$ is positive for all $j\ge2$, since that board admits a perfect matching. This proves the sharp result at zero cap two for $n\ge12$ and at zero cap three for $n\ge31$.

## An unrestricted permanent sublevel

Put $k=n-1$, $d_n=n!/n^n$, $X=A/k-J/n$, and $`F(X)=\mathop{\mathrm{per}}(J/n+X)/d_n`$. For the binary board $Y=(J-I)/k-J/n$, let $`\beta^2=\|Y\|_F^2=1/k`$. Write $`r^2=\|X\|_F^2`$ and $C=\sum_{ij}\binom{A_{ij}}2$. Then $r^2=\beta^2+2C/k^2$. A board with permanent at most $T_n$ has

```math
F(X)-F(Y)\le \Delta_n=\frac{D_{n-2}+2D_{n-3}}{k^n d_n}.
```

We show $C\le2$ throughout this sublevel when $n\ge197$. This bounds the zeros on any line by three. Strict descent then applies at cap three, and every intermediate board stays in the same sublevel. The two possible final switches give the sharp minimum as above.

### Orders 197 through 599

The earlier centered comparison at the binary board gives

```math
F(X)-F(Y)\ge (n/k-g-4L(R))C/k^2\qquad(r^2\le R^2).
```

Here $`g=\max\{0,\gamma-n/k+2n/k^2\}`$, with $\gamma=(D_{n-2}/(n-2)!)(n/k)^k$, and $L(R)=\sum_{j\ge4}\binom j2 M_j(2\beta^{j-2}+R^{j-2})/3$ for the homogeneous coefficient bounds $M_j$. The comparison follows by aligning a permutation of cost at most $C$, keeping the nonnegative cubic difference, and bounding the Hessian remainder along the segment. The earlier verifier's selected-column outer radius works for any permanent cutoff, so use $T_n/k^n$, with rational outward rounding. If the lower coefficient $h=n/k-g-4L(R)$ is positive, the same bound gives $C\le \Delta_n k^2/h$. Independently, if $M=n/(2k)-\sum_{j\ge4}M_jR^{j-2}>0$, the centered quadratic bound and the binary cubic value give

```math
r^2\le (T_n/(k^n d_n)-1+2n/(3k^3))/M.
```

Take the tightest bound, convert it to $C$, round down, and update the squared radius with $1/k+2C/k^2$. The exact certificate reaches $C\le2$ at every order in the stated range. [Earlier radius and derivative bounds](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7374865983) · [Exact certificate](verify_gap.py) · [Replay](gap-exact.log).

### From order 600

The alternating series for derangements gives $D_j\le 3j!/8$ for $j\ge4$. Also $(n/k)^n\le e^{n/k}<3$, since $n/k\le600/599<17/16$ and $e^{17/16}<(11/4)(16/15)$. Thus

```math
k^2\Delta_n\le\frac98\frac{k}{n-2}<\frac{113}{100}.
```

The previous centered estimate gives $F(Y)\le 1+(51/100)/k$, so $F(X)\le1+(64/125)/k$. Apply the selected-column capacity bound with the 32 largest column variances and the uniform vector of length $n$. As in the earlier dense estimate, the logarithmic contribution is at least $32r^2/(2n)$ and the factorial normalization costs at most $32\cdot31/[4(n-32)(n-31)]$. Therefore

```math
r^2\le\frac{2n}{32}\frac{64}{125k}+\frac{n\cdot31}{2(n-32)(n-31)}<\frac1{16}.
```

The local bound $F(X)\ge1+r^2/4$ now yields $r^2\le (256/125)/k<1/144$. In this radius the centered expansion beyond degree three has absolute value bounded by $(102/125)r^4$. The cubic difference from the binary board is nonnegative, since $a^3-a\ge3(a^2-a)$ for nonnegative integer entries. The quadratic difference is $nC/k^3$. Comparing the expansions on the sublevel gives

```math
C\le \frac{113}{100}+\frac{102}{125}\left(1+(r^2/\beta^2)^2\right).
```

First substitute $r^2/\beta^2\le256/125$ to get $C<11/2$. The exact norm identity then gives $r^2/\beta^2<1+11/k<51/50$. The second substitution gives $C<873427/312500<3$. The cubic, local and remainder inputs apply to the full doubly stochastic polytope. [Lavi's preprint](https://yair-lavi.com/publications/zero-diagonal-permanent-minimum/paper.pdf) · [Uniform coefficient certificate](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7374865983) · [Collision comparison for the binary cutoff](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7375827619).
