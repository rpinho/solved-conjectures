# A joint switch for two double edges

Let a nonnegative integer matrix with all margins three minimize the permanent at its order. View the matrix as a cubic bipartite multigraph, with a separate labeled edge for each unit of an entry. Suppose suppressing two double edges gives a simple cubic graph $H$ and records the two distinct inserted edges $e,f$. Equivalently, the original graph is obtained by replacing each of $e,f$ with a path of length three whose middle edge is doubled. Then $e,f$ are vertex-disjoint, and neither lies on a four-cycle of $H$.

The switch below proves the vertex-disjoint claim and excludes the case where $e,f$ are opposite edges of a four-cycle. It replaces the two double edges simultaneously by a binary competitor of the same order. The [earlier single-double switch](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7343906937) covers any four-cycle through one inserted edge that avoids the other. Indeed, restoring the other double edge preserves such a cycle in the graph with only the selected double suppressed. Since $e,f$ are disjoint, any four-cycle containing both would have them opposite.

## Matching comparison

Write $e=ax$ and $f=by$, with $a,b$ on the row shore. Delete $e,f$ from $H$ and adjoin a fresh $K_{2,2}$ with rows $r,s$ and columns $u,v$. Add the legs $au,bv,rx,sy$. Even when marked edges share an endpoint, the legs go to distinct fresh vertices there. Every margin is three and the new graph is simple.

Let $D,B,C,A$ count matchings of $H$ using neither marked edge, only $e$, only $f$, or both, respectively. The original double-expanded graph has permanent $4D+2B+2C+A$. On each expanded path a matching contracts to the marked edge in one way when it uses both outer edges, or avoids the marked edge in two ways when it uses a middle copy.

If $a=b$, a matching in the new graph uses zero or one leg in each direction. With zero legs, it has two internal gadget choices and contributes $2D$. With one leg in each direction, its incoming leg selects $x$ or $y$, while either outgoing leg can be used. The remaining gadget vertices have a unique internal matching. These cases contribute $2B+2C$. Hence the new permanent is smaller by $2D$. The third edge at the shared row lies in a perfect matching of $H$, so $D$ is positive. The shared-column case follows by transposing. Every edge of a regular bipartite graph belongs to a perfect matching by decomposition into perfect matchings.

For disjoint marked edges, set $`Q=H-\{e,f\}`$, and let $E,F$ count matchings of $Q$ with $a,y$ removed or $b,x$ removed, respectively. The new permanent is $2D+B+C+E+F+A$. The zero-leg contribution is again $2D$. Using one leg in each direction leaves a single gadget edge and one of the four row-column minors. Using both legs in each direction leaves exactly the same minor as using both marked edges of $H$.

If $e,f$ are opposite on a four-cycle, both $ay$ and $bx$ are edges of $Q$. Adding them identifies $E,F$ with the perfect matchings of $H$ through those edges, since such matchings avoid both marks. Write $N_g$ for the count through any edge $g$ of $H$, and $N$ for the total. The gap $2D+B+C-E-F$ equals
```math
(N-N_{ax}-N_{ay})+(N-N_{by}-N_{bx}).
```
The two terms count matchings through the third edges at $a,b$. Each is positive by the matching decomposition. This gives strict descent.

Claude Opus independently rebuilt the matching counts and derived the third-edge formula used here. The finite replay checks both that formula and the shared-endpoint formula.

## Exact applications

The [previous cut criterion](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7423437723) states that at order $n\geq39$, a cubic witness below $9S_n/4$, where $S_n=854(4/3)^{n-20}$, forces every minimizer to be connected and to have a simple 3-edge-connected core after suppressing at most two doubles. It already applies at order 56 and the following witnesses extend it to orders 57 and 58.

| Order | Exact binary witness | Floor of $9S_n/4$ |
| ---: | ---: | ---: |
| 57 | 78,223,420 | 80,607,164 |
| 58 | 105,028,106 | 107,476,219 |

At these orders, if two doubles occur in a minimizer, their inserted core edges are vertex-disjoint and neither lies on a four-cycle. The exact minima and the existence of nonbinary minimizers at these orders remain open.

Run `python3 check_switch.py` for 900 exact strict comparisons spanning every labeled simple cubic core through order four and all edge pairs of the stated types. Witness files contain the order, permanent and row masks in decimal, with column zero in the least-significant bit. The cut comparisons can be replayed using `4 * permanent * 3**(n-20) < 9 * 854 * 4**(n-20)`. The [column-set dynamic program](https://github.com/rpinho/solved-conjectures/blob/f3265864d0a466ba702c8055d612169609180e3e/research/minc/combinatorial/cubic-edge-avoidance/verify_witness.py) and [independent recursive matching counter](https://github.com/rpinho/solved-conjectures/blob/f3265864d0a466ba702c8055d612169609180e3e/research/minc/combinatorial/cubic-edge-avoidance/count_matchings.cpp) check the witness margins and counts.

[Minc Conjecture 24 and its references](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Voorhoeve's lower bounds used in the cut criterion](https://ir.cwi.nl/pub/6832/6832D.pdf).
