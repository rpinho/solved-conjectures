# Cubic integrality at order 50

Every minimum-permanent nonnegative integer matrix of order 50 with all row and column sums three is binary. This is a finite case of [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

Let $v(m)$ be the minimum permanent with one row and one column of sum two and all other margins three. Starting at $v(20)\geq854$, Voorhoeve's integer recurrence gives $v(48)\geq2{,}693{,}966$. The [terminal edge-avoidance criterion](../cubic-edge-avoidance/README.md) guarantees every minimizer is binary when a cubic witness lies strictly below $122v(48)/33$. The order-50 witness has permanent $9{,}936{,}798$, and

```math
33\cdot9{,}936{,}798=327{,}914{,}334\lt328{,}663{,}852=122\cdot2{,}693{,}966.
```

The exact minimum at order 50 remains open. [Deficient seed certificate](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990) · [Voorhoeve, Lemma 2](https://ir.cwi.nl/pub/6832/6832D.pdf).

## Witnesses and replay

The order-48 seed is [House of Graphs graph 37377](https://houseofgraphs.org/graphs/37377). To increase the order by one, remove two edges with disjoint endpoints. Join the new row to the two vacated columns and the new column, and join the new column to the two vacated rows. All margins stay three and the entries stay binary. The edge coordinates below start at zero.

| Order | Permanent | Edges removed from preceding board |
| ---: | ---: | --- |
| 48 | 5,498,052 | Catalogued graph |
| 49 | 7,401,962 | `(0, 0)`, `(3, 13)` |
| 50 | 9,936,798 | `(23, 10)`, `(44, 2)` |

The witnesses lower the previous upper bounds of 5,582,412 at order 48 and 7,458,221 at order 49. Each witness file gives the order, the permanent, and the row masks, with bit zero in column zero. The Python verifier checks both margins, the two lifts, the exact permanents using column-set dynamic programming, and the integer cutoff. A separate counter branches on the vertex of minimum available degree on either shore.

```sh
python3 verify_order50.py
c++ -std=c++20 -O3 ../cubic-edge-avoidance/count_matchings.cpp -o /tmp/minc-order50-count
/tmp/minc-order50-count order*-binary.txt
```
