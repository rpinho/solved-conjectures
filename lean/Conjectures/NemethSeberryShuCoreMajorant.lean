import Conjectures.NemethSeberryShuCoreCountBounds
import Conjectures.NemethSeberryShuCorePathContraction
import Conjectures.NemethSeberryShuCoreComparison

/-! Grouping the weighted contraction bounds by core size. -/

open Finset

namespace NemethSeberryShu

noncomputable section

/-- Cores on `k` labels with `e` paths and `v` high vertices. -/
def coresWithShape (k e v : ℕ) : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :=
  (CoreDerangementPairs k).filter fun (σ, τ) =>
    corePathCount σ τ = e ∧ highCycleCount σ + highCycleCount τ = v

private def coreShape {k : ℕ} (c : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) : Σ _ : ℕ, ℕ :=
  ⟨corePathCount c.1 c.2, highCycleCount c.1 + highCycleCount c.2⟩

private def coreShapeWeight (p : ℝ) (k e v : ℕ) : ℝ :=
  p ^ v / p ^ e * 8 ^ e * (1 / 2) ^ k

private theorem coreRookBound_le_sum_shapes {p : ℕ} [NeZero p]
    {S : Finset (ZMod p)} (hS : S.Nonempty) (hdense : (p : ℝ) ≤ 3 * S.card)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) {k L : ℕ} (hk : k ∈ Icc 1 L) :
    coreRookBound (centeredCirculant S) k ≤
      ∑ e ∈ Icc 1 L, ∑ v ∈ range (2 * e / 3 + 1),
        ((coresWithShape k e v).card : ℝ) / k.factorial * coreShapeWeight p k e v := by
  classical
  let shapes := (Icc 1 L).sigma fun e => range (2 * e / 3 + 1)
  have hmaps (c) (hc : c ∈ CoreDerangementPairs k) : coreShape c ∈ shapes := by
    have he := corePathCount_pos (mem_Icc.mp hk).1 hc
    have hK := (corePathCount_le hc).trans (mem_Icc.mp hk).2
    have hv := three_mul_highCycleCount_add_le hc
    change (⟨corePathCount c.1 c.2, highCycleCount c.1 + highCycleCount c.2⟩ : Σ _ : ℕ, ℕ) ∈ shapes
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨he, hK⟩, mem_range.mpr ?_⟩
    change highCycleCount c.1 + highCycleCount c.2 < 2 * corePathCount c.1 c.2 / 3 + 1
    omega
  unfold coreRookBound
  calc
    _ ≤ (∑ c ∈ CoreDerangementPairs k, coreShapeWeight p k (coreShape c).1 (coreShape c).2) /
        (k.factorial : ℝ) := by
      exact div_le_div_of_nonneg_right (sum_le_sum fun c hc =>
        abs_core_rookContraction_le S hS hdense hgap hc) (by positivity)
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hmaps]
      change (∑ a ∈ shapes, ∑ c ∈ (CoreDerangementPairs k).filter (fun c => coreShape c = a),
          coreShapeWeight p k (coreShape c).1 (coreShape c).2) / (k.factorial : ℝ) = _
      dsimp [shapes]
      rw [sum_sigma, sum_div]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_div]
      refine sum_congr rfl fun v _ => ?_
      have hfilter : (CoreDerangementPairs k).filter (fun c => coreShape c = ⟨e, v⟩) =
          coresWithShape k e v := by
        ext c
        simp [coreShape, coresWithShape]
      have hterm : (∑ c ∈ (CoreDerangementPairs k).filter (fun c => coreShape c = ⟨e, v⟩),
          coreShapeWeight p k (coreShape c).1 (coreShape c).2) =
          ((coresWithShape k e v).card : ℝ) * coreShapeWeight p k e v := by
        calc
          _ = ∑ _c ∈ (CoreDerangementPairs k).filter (fun c => coreShape c = ⟨e, v⟩),
              coreShapeWeight p k e v := by
            refine sum_congr rfl fun c hc => ?_
            rw [(mem_filter.mp hc).2]
          _ = _ := by rw [hfilter, sum_const, nsmul_eq_mul]
      rw [hterm]
      ring

/-- The cardinal inequality needed for the numbered encodings at cutoff `L`. -/
def NumberedCoreCardinalityBound (L : ℕ) : Prop :=
  ∀ e ∈ Icc 1 L, ∀ v ∈ range (2 * e / 3 + 1), ∀ k ∈ Icc 1 L,
    (coresWithShape k e v).card * v.factorial ≤
      Fintype.card (Composition (2 * e)) * 2 ^ v *
        Fintype.card (RookPairing (Fin (2 * e))) *
        (univ.filter fun f : Fin e → Fin L => (∑ i, ((f i : ℕ) + 1)) = k).card * k.factorial

/-- The numbered-core injections, once constructed, bound the sum of core contractions. -/
theorem sum_coreRookBound_le_majorant_of_card {p : ℕ} [NeZero p]
    {S : Finset (ZMod p)} (hS : S.Nonempty) (hdense : (p : ℝ) ≤ 3 * S.card)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) (L : ℕ)
    (hcard : NumberedCoreCardinalityBound L) :
    (∑ k ∈ Icc 1 L, coreRookBound (centeredCirculant S) k) ≤
      ∑ e ∈ Icc 1 L, ∑ v ∈ range (2 * e / 3 + 1), 128 ^ e * ((e : ℝ) / p) ^ (e - v) := by
  refine (sum_le_sum fun k hk => coreRookBound_le_sum_shapes hS hdense hgap hk).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  rw [sum_comm]
  refine sum_le_sum fun v hv => ?_
  have hve : v ≤ e := by have := mem_range.mp hv; omega
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  exact sum_numbered_core_count_le hp hve (fun k => (coresWithShape k e v).card) (hcard e he v hv)

/-- The middle-density permanent estimate follows from the purely finite numbered-core count. -/
theorem quantitativeLogPermanentDeterminant_of_numbered_core_count
    (hcount : ∀ L, NumberedCoreCardinalityBound L) : QuantitativeLogPermanentDeterminant := by
  refine quantitativeLogPermanentDeterminant_of_core_majorant (D := 128) (by norm_num) ⟨0, ?_⟩
  intro q _ S hS hdense hgap
  let _ : NeZero q.val := ⟨q.property.ne_zero⟩
  exact sum_coreRookBound_le_majorant_of_card hS hdense hgap _ (hcount _)

end

end NemethSeberryShu
