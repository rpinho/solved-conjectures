# Németh–Seberry–Shu conjecture

The 1979 conjecture predicted only $O(p)$ distinct permanent values among all binary circulants of prime order $p$. The proof gives $V(p)\ge cp^2$ for some absolute $c>0$ and all sufficiently large primes, so $V(p)/p\to\infty$. It counts across row sums close to $p$. It does not settle the separate Resta–Sburlati conjecture for a fixed sparse row sum.

- [Proof, checked in Lean](PROOF.md)
- [Original written disproof](../../docs/nss/original-disproof.md)
- [Lean bound on weighted counts of numbered cores](../../lean/Conjectures/NemethSeberryShuCoreCountBounds.lean) for the middle-density refinement by Cinna Davis and GPT-6.2 Astra. It converts a count of numbered encodings into the weighted majorant.
- [Lean cardinality of numbered core encodings](../../lean/Conjectures/NemethSeberryShuCoreEncoding.lean) retains the vertex factorial in the middle-density refinement by Cinna Davis and GPT-6.2 Astra.
- [Per-row quadratic refinement](../../docs/nss/quadratic-refinement.md) and [longer manuscript](../../docs/nss/manuscript.md)
- [Lean core summation bound](../../lean/Conjectures/NemethSeberryShuCoreSum.lean) for the low-degree graph count in the middle-density refinement of Cinna Davis and GPT-6.2 Astra
- [Lean Fourier path bound](../../lean/Conjectures/NemethSeberryShuRookPath.lean) and [weighted centered coefficient bound](../../lean/Conjectures/NemethSeberryShuWeightedCoefficient.lean) for the middle-density refinement by Cinna Davis and GPT-6.2 Astra
- [Lean high-degree rook tail bound](../../lean/Conjectures/NemethSeberryShuGaussianTail.lean) for the same refinement, using Fourier phase averages and exponential moments
- [Lean rook coefficient decomposition](../../lean/Conjectures/NemethSeberryShuCoreDecomposition.lean) for the middle-density refinement by Cinna Davis and GPT-6.2 Astra. It separates the pairing contribution from components that meet a vertex of degree at least three.
- [Lean partition into degree-two paths](../../lean/Conjectures/NemethSeberryShuCorePaths.lean) identifies the paths of each rook core in the middle-density refinement by Cinna Davis and GPT-6.2 Astra.
- [Lean reconstruction of numbered cycle orders](../../lean/Conjectures/NemethSeberryShuCoreCycleWords.lean) for the rook count in the middle-density refinement by Cinna Davis and GPT-6.2 Astra
- [Literature check](../../docs/nemeth-seberry-shu-status-search.md)
- [Finite sanity-check script](../../docs/nss/sanity_check.py)
- [Research issue #54](https://github.com/1337isnot1337/solved-conjectures/issues/54)
- [Lean reduction to the low-degree core sum](../../lean/Conjectures/NemethSeberryShuCoreComparison.lean) combines the inverse-order tail bounds and the low-degree comparison for the middle-density refinement by Cinna Davis and GPT-6.2 Astra.
- [Lean bounds on the circulant pairing series](../../lean/Conjectures/NemethSeberryShuMiddlePairing.lean) for the middle-density refinement of Cinna Davis and GPT-6.2 Astra

**Verification:** [Lean checks every step of the proof](FORMALIZATION.md), including the quadratic lower bound. For the per-row bound for every row sum between $p/3$ and $2p/3$ in the written refinement ([#1191](https://github.com/1337isnot1337/solved-conjectures/issues/1191)), [fourth-moment concentration](../../lean/Conjectures/NemethSeberryShuFourthMoment.lean), [12-sector antipodal swaps](../../lean/Conjectures/NemethSeberryShuAntipodalSwap.lean), and [quantitative Fourier profiles](../../lean/Conjectures/NemethSeberryShuQuantitativeFourier.lean) prove `QuantitativeFourierProfiles` in Lean (`quantitativeFourierProfiles`), and [centered Gamma Taylor bounds](../../lean/Conjectures/NemethSeberryShuGammaTaylor.lean) prove the $`\mathop{\mathrm{Gamma}}(n+1,1)`$ inverse moments, Cramér tail bounds outside $`[3/4,5/4]`$, and the centered second-order Taylor permanent reduction (`normalized_permanent_centered_taylor_error`; [combined import](../../lean/Conjectures/NemethSeberryShuDenseRefinement.lean)). [Lean proves the middle-density refinement by Cinna Davis and GPT-6.2 Astra](../../lean/Conjectures/NemethSeberryShuCoreInjection.lean) through `quantitativeLogPermanentDeterminant`, `uniformLogPermanentDeterminant`, and the per-row count `dense_permanent_families`. **★ Outside confirmation:** [Yair Lavi's Conjecture 27 page](https://yair-lavi.com/mincs-list/conjecture-27/index.html) now lists this conjecture as disproved, credits Cinna Davis and GPT-6.2 Astra, and records an independent audit finding no gap in the disproof and its quadratic lower bound (20 November 2026). This is an external mathematical check, not journal peer review. The finite checks are not part of the asymptotic proof.

The [Lean bound on factorial rook weights](../../lean/Conjectures/NemethSeberryShuMiddleWeights.lean) controls the low-degree weights in the middle-density refinement. [Combined verification and remaining steps](FORMALIZATION.md#middle-density-rook-bounds).

Run from the repository root:

```bash
python3 docs/nss/sanity_check.py --output /tmp/nss-sanity-results.json
```
