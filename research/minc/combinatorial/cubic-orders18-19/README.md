# Cubic permanent minima at orders 18, 19 and 35

For nonnegative integer matrices of order 18 with all margins three, the exact minimum permanent is **704**. A binary matrix attains it. For matrices with one row and one column of margin two and all other margins three, the minimum at order 18 is **467** and the minimum at order 19 lies between **626 and 628**.

At order 35 with all margins three, **every minimizer is binary**. Each nonbinary matrix has permanent at least 117,370. The binary witness has permanent 117,031. This is a finite case of [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

Two implementations agree on the nine enumeration stages through the order-18 cutoff of 468. The final stage has 2,200 normalized records, which may include multiple representatives of an orbit. Exact computations checked the completion at the deficient intersection and all 37,400 regular-column augmentations. The latter have minimum 628. Splitting the attaining augmented column gives the order-19 witness. [Packed records](packed-468.log) · [Grouped replay](grouped-468.log) · [Cofactor replay](cofactors-forward.log) · [Order-19 witness](order19-witness.txt) · [Order-35 witness](order35.txt).

The packed and grouped replays took 48m52s and 50m37s on the Mac. Claude Opus 5.5 independently rebuilt the coverage argument, the two terminal cutoffs, and the comparison at order 35. [Method and replay commands](METHOD.md) · [Referee findings](REFEREE.md) · [Earlier cutoff-467 result](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7408673547).
