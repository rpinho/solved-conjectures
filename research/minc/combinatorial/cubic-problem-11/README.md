# Minc Problem 11 at line sum three

For every order $n$ at which a binary matrix with line sums three exists, such a matrix beats every cubic circulant in permanent exactly when $n$ is 5, 9, 10, 11, or at least 13. Here “beats” means strictly smaller permanent. The statement is the complete cubic line of Problem 11. The other line sums lie outside this result. [Minc Problem 11](https://yair-lavi.com/mincs-list/problem-11/index.html).

Cheon and Wanless give the unrestricted minima through order 11. Lavi records the order-12 minimum 113 and the positive cases at orders 13 and 14. Earlier exact certificates in the research thread extend through order 35. Lavi also records eventual existence for each fixed line sum of at least three. The contribution here supplies a finite certificate and a uniform tail that together cover every remaining cubic order. The December 4 literature and repository search found no previous all-order cubic classification. [Cheon–Wanless, Table 1](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf#page=7) · [Lavi’s catalogue](https://yair-lavi.com/mincs-list/problem-11/index.html) · [Previous coverage through order 35](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7403134892).

## A cubic splice

Take two disjoint binary cubic bipartite graphs of biorders $p$ and $q$. Delete one left vertex of the first and one right vertex of the second. Join the three exposed vertices on the right of the first graph bijectively to the three exposed vertices on the left of the second graph. Every exposed vertex regains degree three, and the cross edges are between disjoint vertex sets, so the result is binary and cubic of biorder $p+q-1$.

Every perfect matching of the result uses exactly one cross edge by the imbalance of the two shores in either vertex-deleted graph. For each port $i$, let $x_i$ count the parent matchings that used the corresponding edge incident to the deleted vertex of the first parent. Define $y_i$ for the second parent in the same way. For a port pairing $\pi$, the exact permanent is $\sum_i x_i y_{\pi(i)}$. Deleting the chosen parent edge leaves precisely the local matching needed at its port, and restoring the two parent edges inverts this operation. The sums of the three counts are the respective parent permanents $P$ and $Q$, so the average over the six bijections is $PQ/3$. Some pairing therefore gives a permanent at most $\lfloor PQ/3\rfloor$. The argument uses total vertex counts on each shore and applies to disconnected parents as well.

The checker counts every binary cubic block in [the input](blocks.txt) by exact matching recursion. It builds upper bounds from these blocks and the splice inequality, keeping the best bound found for each order and a list of block sizes that certifies it. The bound can be realized by successively trying the six pairings and taking the least permanent at each step.

## A lower bound for every cubic circulant

Translate one shift to zero by permuting the columns, and write the circulant as $I+P^a+P^b$, where $P$ is the cyclic shift. For unit complex numbers $y,z$, the determinant of $I+yP^a+zP^b$ has modulus at most the permanent of the binary circulant by the triangle inequality in the determinant expansion. The Fourier basis factors the determinant into $n$ terms $1+y\omega^{aj}+z\omega^{bj}$ for $0\le j<n$, where $\omega$ is a primitive $`n`$th root of unity. Integrate the logarithm of the modulus over the two phases with normalized Haar measure. Each factor contributes $m(1+x+y)$ by phase translation. The logarithms are integrable because the two torus zeros of $1+x+y$ have invertible real Jacobian, making the local singularities logarithmic. This gives

```math
\mathop{\mathrm{per}}(I+P^a+P^b)\ge \exp(nm(1+x+y))\gt(13813/10000)^n.
```

Smyth’s evaluation is $m(1+x+y)=(3\sqrt3/(4\pi))L(2,\chi_{-3})$. Each term of the paired series for $L(2,\chi_{-3})$ is positive. The checker uses its first 30 pairs, the lower bound $17320508/10^7$ for $\sqrt3$, and the upper bound $355/113$ for $\pi$. Summing the exponential series up to degree five at the resulting positive rational proves the strict rational bound. This argument applies even when the circulant is disconnected. [Smyth, Example 5](https://doi.org/10.1017/S0004972700006894).

## Exact comparison through order 82

Every three-shift support can be translated to $`\{0,a,b\}`$. Translation and simultaneous multiplication of row and column labels by a unit preserve the permanent. The checker takes one normalized support in each orbit under these operations. It only multiplies by units, so the enumeration includes connected supports having no unit among the pairwise shift differences. For $d=\gcd(n,a,b)>1$, the matrix decomposes by residue class modulo $d$ into $d$ copies of the reduced circulant.

For the connected supports, the absolute determinant coefficient of $y^i z^j$ in $\det(I+yP^a+zP^b)$ is the associated permanent coefficient by De Poi et al., Theorem 2.3. The first checker computes these coefficients using the formal identity for the logarithm of the determinant. The trace of $(yP^a+zP^b)^k$ has coefficient $n\binom{k}{i}$ at $y^i z^{k-i}$ when $n$ divides $ai+b(k-i)$ and zero otherwise. Taking the formal degree derivative of the identity gives the integer recurrence in [circulants.py](circulants.py). [De Poi et al., Theorems 2.3–2.4](https://arxiv.org/abs/1808.08387).

The second checker uses modular elimination on eight signed versions of the actual $n\times n$ matrix. For a permanent term with $i+j>0$, let $w=(ai+bj)/n$. De Poi et al.’s cycle description gives determinant sign $(-1)^{i+j-\gcd(i,j,w)}$. A shift crossing column $n-1$ contributes one wrap, so $w$ counts wraps. Signing the two shifts and the wraps independently gives eight determinants $D_s$. Their mean keeps terms with $i,j,w$ all even, which have positive sign. Negating both nonzero shifts and leaving wraps alone gives the determinant $D_3$, with the coefficient sign positive when $i,j,w$ are all even and negative otherwise. The identity term is positive throughout. Thus the permanent is $\sum_s D_s/4-D_3$. The checker compares residues modulo three distinct primes. The product of the primes exceeds the Brégman upper bound $6^{82/3}$, so equality of residues certifies equality of the integers.

For orders 3–12, equality between the published unrestricted minimum and the computed circulant minimum excludes a strict improvement. For orders 13–82 every verified unrestricted upper bound is strictly below the corresponding circulant minimum. The replay lists both numbers at each order.

## Extending to all larger orders

For each order from 83 through 116, the checked splice bound is strictly below $(13813/10000)^n$. Splicing with the order-35 block of permanent 117031 raises the order by 34 and multiplies the upper bound by at most $117031/3<(13813/10000)^{34}$. Therefore the strict comparison persists, and the 34 consecutive starting orders cover every order from 83 onwards.

## Replay

Run from this directory with Python 3.10 or later and a C++17 compiler.

```sh
work=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Werror twisted.cpp -o "$work/twisted"
python3 check.py "$work/twisted" > "$work/replay.txt"
diff -u replay.txt "$work/replay.txt"
```

[Recorded replay](replay.txt) · [Independent review](REFEREE.md).
