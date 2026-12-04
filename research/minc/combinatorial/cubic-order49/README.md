# Cubic integrality at order 49

Every minimum-permanent nonnegative integer matrix of order 49 with all row and column sums three is binary. This is a finite case of [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

The witness has permanent **7,458,221**. Let $v(m)$ be the minimum permanent with one row and one column of sum two and all other margins three. Starting from $v(20)\geq854$, the integer recurrence $v(m+1)\geq\lceil4v(m)/3\rceil$ gives $v(47)\geq2{,}020{,}474$. The [terminal edge-avoidance theorem](../cubic-edge-avoidance/README.md) gives every minimizer binary if there is a cubic matrix with permanent strictly below $122v(47)/33$. The exact integers satisfy

```math
33\cdot7{,}458{,}221 = 246{,}121{,}293 \lt 246{,}497{,}828 = 122\cdot2{,}020{,}474.
```

The cutoff comparison gives an upper bound on the minimum. Its exact value remains open. [Deficient seed certificate](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7415192990) · [Voorhoeve, Lemma 2](https://ir.cwi.nl/pub/6832/6832D.pdf).

## Exact replay

The first two integers in [the witness](order49-binary.txt) give the order and the permanent. Each remaining integer encodes one row as a bit mask, with the least significant bit in column zero. The Python verifier checks both margins and counts matchings by column-set dynamic programming. The C++ checker counts by branching on a vertex of minimum residual degree on either shore.

```sh
python3 verify_order49.py
c++ -std=c++20 -O3 ../cubic-edge-avoidance/count_matchings.cpp -o /tmp/minc-order49-count
/tmp/minc-order49-count order49-binary.txt
```
