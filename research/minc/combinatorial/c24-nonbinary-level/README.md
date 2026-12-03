# First nonbinary permanent on the derangement line

At common integer margin $n-1$ and order $n\ge197$, the smallest nonbinary permanent is $D_n+D_{n-2}+2D_{n-3}$, with one minimizing orbit. The same orbit minimizes the size-$`j`$ matching counts among nonbinary matrices in the two-zero-per-line class for $n\ge12$ and $2\le j\le n$. At zero cap three this holds for $n\ge31$. The unrestricted comparison uses exact rational certificates from order 197 through 599 and a uniform proof above that range. At order nine and margin eight, exhaustive exact enumeration gives a binary minimum of 133,496 and a nonbinary minimum of 135,880.

- [Proof](NONBINARY_LEVEL.md)
- [Order-nine proof and replay](ORDER_NINE.md)
- [Prior art and scope](PRIOR_ART.md)
- [Independent review](REVIEW.md)
- [Exact arithmetic](verify_gap.py) and [replay output](gap-exact.log)

Run `python3 verify_gap.py` from this directory. The verifier imports the shared radius routines from [the earlier derangement minimum calculation](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7374865983). The numerical inputs depend on [Lavi's capacity and centered coefficient bounds](https://yair-lavi.com/publications/zero-diagonal-permanent-minimum/paper.pdf). This is partial work on [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

The [extension to bounded collision counts](COLLISION_LEVELS.md) gives a formula for the lowest permanent values for any fixed collision bound at sufficiently large order, and identifies the first six values from order 199. Run `python3 verify_levels.py` to reproduce the [exact certificates](levels-exact.log).
