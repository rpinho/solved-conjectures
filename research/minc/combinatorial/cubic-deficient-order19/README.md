# Exact order-19 deficient cubic permanent minimum

The minimum permanent of a nonnegative integer matrix of order 19 with one row and one column of sum two and all other margins three is **628**. A binary matrix attains it. This gives a sharper starting value for the margin-three line of [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

An exhaustive lift through permanent 470 retained 13,616 normalized order-18 records. The forward matching checker verified all their permanents and found a minimum of 628 across 231,472 regular-column augmentations. The merge-and-delete argument covers every order-19 candidate through permanent 627. Direct integer Ryser evaluation verifies the attaining order-19 witness.

[Proof and replay commands](METHOD.md) · [Prior work](PRIOR_ART.md) · [Independent review](REFEREE.md) · [Stage counts](stage-summary.log) · [Terminal results](terminal-470.log) · [Witness](order19-witness.txt).

The one-step recurrence gives a lower bound of 942 for the unrestricted cubic minimum at order 19. At order 36, the permanent of every cubic matrix with a repeated entry is at least 157,008. To see this, iteration gives a deficient lower bound of 62,803 and a cubic lower bound of 94,205 at order 35. For a double entry, remove its row and column and join their two remaining neighbors with a labeled edge. Matchings of the suppressed core using the new edge lift once, while matchings avoiding it lift twice. The original permanent is the sum of the core permanent and its edge-deleted permanent. A triple entry is an isolated order-one component and contributes a factor of three. [Recurrence values](recurrence.log).
