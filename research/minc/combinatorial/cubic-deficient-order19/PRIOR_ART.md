# Scope and prior art

[Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) asks whether the permanent minimum among the nonnegative integer matrices of order `n` with all margins `k` is attained by a binary matrix. The margin-three case is an open line of that conjecture. Here `v(n)` is the minimum over integer matrices with one row and one column of sum two and every other line of sum three, equivalently over cubic bipartite multigraphs with one edge copy removed.

[Voorhoeve (1979), pp. 2–3](https://ir.cwi.nl/pub/6832/6832D.pdf) gives the one-row deletion and merge bounds. Those bounds do not specify `v(19)`. [Schrijver (1998)](https://homepages.cwi.nl/~lex/files/countpms2.pdf) gives the sharp universal exponential base. The computation addresses an exact finite threshold, which can also serve as a starting value for the one-step recurrence.

The previous [MINC certificate](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7409627116) proved `v(18) = 467`, `u(18) = 704`, and 626 ≤ v(19) ≤ 628. It retained `V(18)` only through permanent 468. A new exact `V(18)` census through 470 is sufficient to exclude both 626 and 627, since the four single-copy deletions from the merged column of a `V(19)` candidate preserve each matching three times. Any candidate below 628 thus gives a seed of permanent at most 470.

The catalogue, its references, an arXiv and web search for exact cubic deficient minima, the current upstream branches, the existing research issue, and the canonical MINC ledger yielded no previous exact result for `v(19)`.
