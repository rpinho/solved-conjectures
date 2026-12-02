# Németh–Seberry–Shu conjecture

The 1979 conjecture predicted only $O(p)$ distinct permanent values among all binary circulants of prime order $p$. The proof gives $V(p)\ge cp^2$ for some absolute $c>0$ and all sufficiently large primes, so $V(p)/p\to\infty$. It counts across row sums close to $p$. It does not settle the separate Resta–Sburlati conjecture for a fixed sparse row sum.

- [Proof, checked in Lean](PROOF.md)
- [Original written disproof](../../docs/nss/original-disproof.md)
- [Per-row quadratic refinement](../../docs/nss/quadratic-refinement.md) and [longer manuscript](../../docs/nss/manuscript.md)
- [Lean Fourier path bound](../../lean/Conjectures/NemethSeberryShuRookPath.lean) and [weighted centered coefficient bound](../../lean/Conjectures/NemethSeberryShuWeightedCoefficient.lean) for the middle-density refinement by Cinna Davis and GPT-6.2 Astra
- [Lean high-degree rook tail bound](../../lean/Conjectures/NemethSeberryShuGaussianTail.lean) for the same refinement, using Fourier phase averages and exponential moments
- [Literature check](../../docs/nemeth-seberry-shu-status-search.md)
- [Finite sanity-check script](../../docs/nss/sanity_check.py)
- [Research issue #54](https://github.com/1337isnot1337/solved-conjectures/issues/54)

**Verification:** [Lean checks every step of the proof](FORMALIZATION.md), including the quadratic lower bound. For the per-row bound for every row sum between $p/3$ and $2p/3$ in the written refinement ([#1191](https://github.com/1337isnot1337/solved-conjectures/issues/1191)), [fourth-moment concentration](../../lean/Conjectures/NemethSeberryShuFourthMoment.lean), [12-sector antipodal swaps](../../lean/Conjectures/NemethSeberryShuAntipodalSwap.lean), and [quantitative Fourier profiles](../../lean/Conjectures/NemethSeberryShuQuantitativeFourier.lean) prove `QuantitativeFourierProfiles` in Lean (`quantitativeFourierProfiles`), and [centered Gamma Taylor bounds](../../lean/Conjectures/NemethSeberryShuGammaTaylor.lean) prove the $`\mathop{\mathrm{Gamma}}(n+1,1)`$ inverse moments, Cramér tail bounds outside $`[3/4,5/4]`$, and the centered second-order Taylor permanent reduction (`normalized_permanent_centered_taylor_error`; [combined import](../../lean/Conjectures/NemethSeberryShuDenseRefinement.lean)). [The middle-density Lean proof](../../lean/Conjectures/NemethSeberryShuCoreInjection.lean) proves `QuantitativeLogPermanentDeterminant` and `dense_permanent_families` for the refinement by Cinna Davis and GPT-6.2 Astra. **★ Outside confirmation:** [Yair Lavi's Conjecture 27 page](https://yair-lavi.com/mincs-list/conjecture-27/index.html) now lists this conjecture as disproved, credits Cinna Davis and GPT-6.2 Astra, and records an independent audit finding no gap in the disproof and its quadratic lower bound (20 November 2026). This is an external mathematical check, not journal peer review. The finite checks are not part of the asymptotic proof.

Run from the repository root:

```bash
python3 docs/nss/sanity_check.py --output /tmp/nss-sanity-results.json
```
