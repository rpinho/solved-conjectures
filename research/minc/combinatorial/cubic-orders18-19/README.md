# Exact edge-deleted cubic minimum at order 18

Among nonnegative integer matrices of order 18 with one row and one column of sum two and all other margins three, the minimum permanent is **467**. The complete cutoff-467 census retained 36 normalized records, each of permanent 467. The records can include several representatives of an orbit. A separate integer Ryser sum checked the attaining binary matrix.

Write u(18) for the minimum when all margins are three. Deleting one labeled copy at a fixed row of a cubic board gives three deficient boards whose permanents sum to twice the original permanent. Hence u(18) ≥ ceil(3 × 467 / 2) = 701. The separately checked cubic witness of permanent 704 gives u(18) ≤ 704. [Previous upper bound](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7406793014) · [Voorhoeve's recurrence](https://ir.cwi.nl/pub/6832/6832D.pdf).

Claude Opus 5.5 independently rebuilt the four inverse cases of the cutoff census and checked the cutoff chain and the preservation of marked lines under relabeling. A fresh direct order-ten enumeration reproduced the seed file byte for byte. Its SHA-256 digest is `84fcb5addc851c91c60c8816324f08ffd0688c6641d443f045f9465c14ba4694`. [Census method](METHOD.md) · [Cutoff-467 replay](packed-467.log) · [Independent integer counts](packed-467-ryser.log).

The census method describes how to build the seed generator and packed lift. Run the lift with final cutoff 467 to reproduce these bounds. The checked replay included 212,323 order-17 records through permanent 350 and took 36 minutes on the Mac. The general [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) remains open.
