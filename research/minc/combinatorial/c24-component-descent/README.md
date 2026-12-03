# Strict matching descent for components with one active line

Let $A$ be a nonnegative integer matrix of order $n$ whose row and column sums are $n-1$. Matchings count parallel copies separately. Form the bipartite graph of the nonzero entries of the signed complement $B=J-A$, and call a line active if it meets a negative entry. Each component has the same number of rows and columns because the sum of its entries equals both vertex counts.

In any component with exactly one active row, a two-by-two switch inside the component removes one unit of excess $\sum_{ij}(A_{ij}-1)_+$. It strictly lowers every matching count of size $2$ through $n$, except when $n=5$ and the component contains two doubles in the active row. That case gives a tie at the permanent, with value 48, and strict descent in the smaller degrees. Transposing gives the same result for a component with one active column. The other components can be arbitrary.

Consequently, if every component containing a negative has exactly one active row or exactly one active column, the binary matrices strictly minimize every matching count of size at least two within this class. Among the nonbinary matrices in the class, the single-double orbit uniquely attains the minimum at each size, with two additional orbits attaining the order-five permanent minimum. Orbits use independent row and column permutations. In particular, the nonbinary permanent minimum is $D_n+D_{n-2}+2D_{n-3}$, where $D_j$ is the derangement number. This covers one family at margin $n-1$ of [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

## The component and the switch

Let $i$ be the sole active row. The $r$ repeated columns have entries $1+e_b$ in row $i$, with total excess $E=\sum_b e_b$. Every other row in the component has one positive entry in $B$. Every repeated column $b$ has $e_b+1$ such leaf rows at its positive entries, and every other column in the component is a leaf joined to $i$ by a positive entry. The order of the component is $q=1+r+E$. Its $E+1$ leaf columns are the zero columns of $i$ in $A$. All entries of $A$ across distinct components are one.

Take a column $j$ maximizing $e_j$. Choose a row $a_0$ with its sole zero in column $j$ and a column $c$ with its sole zero in row $i$. On rows $i,a_0$ and columns $j,c$, make the change

```math
\begin{pmatrix}1+e_j&0\\0&1\end{pmatrix}
\quad\longmapsto\quad
\begin{pmatrix}e_j&1\\1&0\end{pmatrix}.
```

It preserves all margins, removes one excess unit, and changes no entries outside the component. Write $D$ for the board after deleting those two rows and columns, $S_s$ for its size-$`s`$ matching count, and $C_{ab}$ for the size-$`(s-1)`$ matching count of $D$ after deleting residual row $a$ and column $b$. Set $C_{ab}=0$ when $s=0$. Write $u_b=A_{ib}-A_{a_0 b}$ and $v_a=A_{aj}-A_{ac}$. The decrease in degree $s+2$ is

```math
e_j S_s+\sum_{a,b}v_a u_b C_{ab}.
```

Matchings using two rectangle edges contribute $e_j S_s$. In the single-edge terms the row and column changes sum to zero. A term survives only when the remaining rectangle row and column are both matched outside, giving the product $v_a u_b$. The vector $v$ is $-1$ on the other $e_j$ zero rows of column $j$ and zero elsewhere. The vector $u$ is $e_b$ on the other repeated columns, $-1$ on the other $E$ leaf columns, and zero elsewhere. Thus negative terms use an $a$ where $v_a=-1$ and a repeated column $b\ne j$.

## Bounding the negative terms

Fix such an $a,b$. Row $a$ is all ones in $D$. Among the $q-2$ remaining rows of its original component, exactly $e_b+1$ have a zero in column $b$. Starting with a matching counted by $C_{ab}$, append the edge $ab$. For each of the $q-3-e_b$ choices of a local row $x$ with $D_{xb}=1$, including $a$, produce an output as follows. The choice $x=a$ leaves $ab$ in place. If $x\ne a$ is unmatched, move $ab$ to $xb$. If $x$ is matched to $y$, replace $ab,xy$ by $xb,ay$. Every edge restored at $x$ has at most one copy because the remaining rows inside the component are binary. The output identifies $x$ as the row using $b$. The incidence of $a$ determines whether to restore $xy$. This gives an injection into matchings of size $s$, irrespective of multiplicities elsewhere, so

```math
(q-3-e_b) C_{ab}\le S_s.
```

When $r\ge2$, the denominator can be written as $E+r-2-e_b\ge E-e_j+r-2>0$. The entire negative contribution has magnitude at most

```math
e_j S_s\sum_{b\ne j}\frac{e_b}{E+r-2-e_b}
\le e_j S_s\frac{E-e_j}{E-e_j+r-2}\le e_j S_s.
```

The last inequality is strict when $r\ge3$, and for $r=2$ the sum equals $e_b/e_j$, so it is strict unless the two excesses are equal. When $r=1$ there are no negative terms.

## Strictness and the order-five tie

The part of $D$ inside the component has a perfect matching. If $r=1$ it is all ones. Otherwise it has $E+r-1$ rows, each missing at most one column, and each repeated column misses $e_b+1\le E$ rows. Every column is nonempty. For such a square board, any proper nonempty row subset has at least as many neighbors as rows, since each row meets all but at most one column. All columns have a neighbor, so Hall's condition also holds for the full row set.

The outside part, of order $t=n-q$, has all margins $t-1$ because $A$ has ones across the component boundary. For $t\ge2$ these positive regular margins give a perfect matching by Hall's theorem, counted with copies. If $t=1$, the outside entry is zero. Free one edge of a local perfect matching and use both cross edges to include the outside pair. Together with the $t=0$ case, this proves $S_s>0$ in every relevant degree. It proves a strict decrease whenever the negative sum has factor less than one, including degree two where the cofactor sum vanishes.

In the remaining case there are two repeats of the same excess $e$. Choose a row $a$ among the other zero rows of $j$ and a leaf column $b'$ different from $c$. Their product $v_a u_{b'}$ is positive. After these deletions the inside residual board has order $2e$ and each row misses at most one column. The second repeated column misses $e+1$ rows. For $e\ge2$ the same Hall argument gives a perfect matching. It extends to the outside part as above. For $e=1$ the local order-two board has one full column and one zero column. It has a matching of size one. If there is an outside pair, match the unused local row and column across the component boundary. When $t=1$ this uses the lone outside row and column. When $t\ge2$ free one edge of an outside perfect matching to supply those endpoints. Thus $C_{ab'}$ is positive in every size except potentially the permanent when $t=0$ and $e=1$, which is order five.

At that exception the three-by-three residual $D$ has one row of ones and two rows with their only zero in the other repeated column. At the permanent $S_s=2$, the sole negative cofactor is 2, and the positive cofactors vanish. The switch ties and its output has just one double. For degree two the leading term is already strict. In degrees three and four the positive cofactor is nonzero.

If a component is transposed to use the column version, transpose back after the switch. No new negative entries appear. Each resulting component containing a negative still has a single active row or column, since all its negatives still meet the original active vertex. Each switch removes one excess unit, so the eligible class reaches a binary matrix. A path starting with at least one excess has a strict final step in every degree. A path starting with at least two excess units also strictly exceeds the one-double board unless its only step before that board is the exceptional order-five permanent switch. The exceptional shapes are uniquely specified by the two equal repeats and their leaves. They give a shared-row orbit and a distinct shared-column orbit.

The one-double complement has signed block $(-1,1,1;\ 1,0,0;\ 1,0,0)$ and arbitrary identity padding. Its signed rook polynomial differs from $(1+t)^3$ by $t^2-t^3$. On expansion of $\mathop{\mathrm{per}}(J-B)$, the signed terms give $D_{n-2}+D_{n-3}$ and $D_{n-3}$, respectively. This gives the specified permanent and the value $D_5+D_3+2D_2=48$. [Earlier one-double computation](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7379819744).

The class includes matrices with no zero transversal. A repeated column in a row-oriented component is the unique zero position of at least two rows, and the transposed case has the analogous obstruction. The proof also applies to unbounded repeat weights, for example the one-repeat component of order $q$ with entry $q-1$.

## Exact replay

The repeat excesses determine a component up to permutations of its rows and columns. The transpose gives a distinct type when there is more than one repeat. Matrices in the class are therefore enumerated by multisets of components, including isolated positive pairs. The checker covers all 542 orbits in orders three through twelve, 777 switches in those orbits, and 120 switches with separately generated outside boards. It computes matching counts by integer subset dynamic programming and checks 39 of the permanents directly from the permutation definition. [Exact checker](verify.py) · [Exact replay](exact.log) · [Prior art](PRIOR_ART.md).
