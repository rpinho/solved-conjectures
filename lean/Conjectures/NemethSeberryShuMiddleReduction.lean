import Conjectures.NemethSeberryShuAsymptoticReduction
import Conjectures.NemethSeberryShuMiddleTailRate
import Conjectures.NemethSeberryShuMiddleWeights
import Conjectures.NemethSeberryShuPairingGeometricSeries

/-! Reduction of the middle-density permanent estimate to the low-degree rook comparison. -/

open Finset

namespace NemethSeberryShu

private noncomputable def middleCutoff (p : ℕ) : ℕ := ⌈30 * Real.sqrt p⌉₊

private theorem le_middleCutoff (p : ℕ) : 30 * Real.sqrt p ≤ (middleCutoff p : ℝ) :=
  Nat.le_ceil _

private theorem middleCutoff_bounds {p m : ℕ} (hp : 4096 ≤ p) (hm : m ≤ middleCutoff p) :
    2 * m ≤ p ∧ (m : ℝ)^2 / p ≤ 31^2 := by
  have hp' : (4096 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : 64 ≤ Real.sqrt p := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by
    norm_num
    exact hp)
  have hsq : Real.sqrt (p : ℝ)^2 = p := Real.sq_sqrt (by positivity)
  have hcut : (middleCutoff p : ℝ) < 30 * Real.sqrt p + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hm' : (m : ℝ) ≤ middleCutoff p := by exact_mod_cast hm
  have hmS : (m : ℝ) ≤ 31 * Real.sqrt p := by linarith
  constructor
  · have h : (2 : ℝ) * m ≤ p := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (p : ℝ))
        (show 0 ≤ Real.sqrt p - 62 by linarith)]
    exact_mod_cast h
  · refine (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr hmS)
      (show 0 ≤ 31 * Real.sqrt p + m by positivity)]

private theorem middle_low_weighted_comparison {p : ℕ} [Fact p.Prime] (hp : 4096 ≤ p)
    {S : Finset (ZMod p)} (hS : S.Nonempty) (hdense : (p : ℝ) ≤ 3 * S.card)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) {C : ℝ}
    (hlow : (∑ m ∈ range (middleCutoff p + 1),
      |rookCoefficient (centeredCirculant S) m -
        pairingRookCoefficient (centeredCirculant S) m|) ≤ C / p) :
    (∑ m ∈ range (middleCutoff p + 1),
      |rookNormalization p m * rookCoefficient (centeredCirculant S) m -
        pairingRookCoefficient (centeredCirculant S) m|) ≤
      (Real.exp (31^2) * (C + 16 * Real.exp (27 / 4))) / p := by
  let r := rookCoefficient (centeredCirculant S)
  let b := pairingRookCoefficient (centeredCirculant S)
  let w := rookNormalization p
  let T := range (middleCutoff p + 1)
  let A : ℝ := Real.exp (31^2)
  have hp0 : 0 < p := by omega
  have hp2 : 2 < p := by omega
  have hb : ∀ m, 0 ≤ b m := pairingRookCoefficient_nonneg hp2 hS
  change (∑ m ∈ T, |w m * r m - b m|) ≤ A * (C + 16 * Real.exp (27 / 4)) / p
  calc
    _ ≤ ∑ m ∈ T, (A * |r m - b m| + (A / p) * ((m : ℝ)^2 * b m)) := by
      apply sum_le_sum
      intro m hm
      have hm' : m ≤ middleCutoff p := Nat.lt_succ_iff.mp (mem_range.mp hm)
      obtain ⟨hm2, hmA⟩ := middleCutoff_bounds hp hm'
      obtain ⟨h1, h2⟩ := rookNormalization_exp_bounds hp0 hm2
      have hw : w m ≤ A := h2.trans (Real.exp_le_exp.mpr hmA)
      have hsub : w m - 1 ≤ A * ((m : ℝ)^2 / p) :=
        rookNormalization_sub_one_le hp0 hm2 hmA
      calc
        _ = |w m * (r m - b m) + (w m - 1) * b m| := by congr 1; ring
        _ ≤ w m * |r m - b m| + (w m - 1) * b m := by
          apply (abs_add_le _ _).trans_eq
          rw [abs_mul, abs_mul, abs_of_nonneg (rookNormalization_nonneg p m),
            abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (hb m)]
        _ ≤ A * |r m - b m| + (A * ((m : ℝ)^2 / p)) * b m :=
          add_le_add (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hsub (hb m))
        _ = _ := by ring
    _ = A * (∑ m ∈ T, |r m - b m|) + (A / p) * ∑ m ∈ T, (m : ℝ)^2 * b m := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ A * (C / p) + (A / p) * (16 * Real.exp (27 / 4)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hlow (by dsimp [A]; positivity))
        (mul_le_mul_of_nonneg_left (sum_sq_mul_pairingRookCoefficient_le hp2 hS hdense hgap T)
          (by dsimp [A]; positivity))
    _ = _ := by ring

private theorem middle_permanent_sub_pairing_tsum {p : ℕ} [Fact p.Prime] (hp : 4096 ≤ p)
    {S : Finset (ZMod p)} (hS : S.Nonempty) (hdense : (p : ℝ) ≤ 3 * S.card)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) {C : ℝ}
    (hlow : (∑ m ∈ range (middleCutoff p + 1),
      |rookCoefficient (centeredCirculant S) m -
        pairingRookCoefficient (centeredCirculant S) m|) ≤ C / p) :
    |(p : ℝ)^p * (normalizedCirculant S).permanent / (p.factorial : ℝ) -
      Real.exp (logDeterminantCorrection S)| ≤
      (Real.exp (31^2) * (C + 16 * Real.exp (27 / 4)) + 48 + 24 * Real.exp (27 / 4)) / p := by
  let L := middleCutoff p
  let a (m : ℕ) := rookNormalization p m * rookCoefficient (centeredCirculant S) m
  let b := pairingRookCoefficient (centeredCirculant S)
  have hL : L ≤ p := by
    have := (middleCutoff_bounds hp (m := L) le_rfl).1
    omega
  have hp0 : 0 < Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have hrexp : (p : ℝ)^p * (normalizedCirculant S).permanent / (p.factorial : ℝ) =
      ∑ m ∈ range (p + 1), a m := by
    simpa only [ZMod.card, centeredCirculant, sub_add_cancel, a, rookNormalization] using
      normalized_permanent_eq_sum_rookCoefficient (centeredCirculant S) hp0
  have hsum : HasSum b (Real.exp (logDeterminantCorrection S)) :=
    hasSum_pairingRookCoefficient (by omega) hS (fun l => (hgap l).trans_lt (by norm_num))
  have hsplit : (∑ m ∈ range (L + 1), a m) + (∑ m ∈ Ioc L p, a m) =
      ∑ m ∈ range (p + 1), a m := by
    have e : Ioc L p = Ico (L + 1) (p + 1) := by
      ext m
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [e, sum_range_add_sum_Ico _ (Nat.succ_le_succ hL)]
  have ha : |∑ m ∈ Ioc L p, a m| ≤ 48 / (p : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [a, abs_mul, abs_of_nonneg (rookNormalization_nonneg _ _)]
    exact normalized_rook_gaussian_tail_inv_order S hS hdense hgap (le_middleCutoff p)
  have hb := abs_tsum_pairingRookCoefficient_tail_inv_order
    (by omega : 2 < p) hS hdense hgap (le_middleCutoff p)
  rw [hrexp, ← hsplit, ← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add (L + 1)]
  calc
    _ = |(∑ m ∈ range (L + 1), (a m - b m)) + (∑ m ∈ Ioc L p, a m) -
        ∑' m : ℕ, b (m + (L + 1))| := by
      rw [sum_sub_distrib]
      congr 1
      ring
    _ ≤ |∑ m ∈ range (L + 1), (a m - b m)| + |∑ m ∈ Ioc L p, a m| +
        |∑' m : ℕ, b (m + (L + 1))| := by
      have h := abs_sub_le
        ((∑ m ∈ range (L + 1), (a m - b m)) + (∑ m ∈ Ioc L p, a m))
        0 (∑' m : ℕ, b (m + (L + 1)))
      rw [sub_zero, zero_sub, abs_neg] at h
      exact h.trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (Real.exp (31^2) * (C + 16 * Real.exp (27 / 4))) / p + 48 / (p : ℝ) +
        (24 * Real.exp (27 / 4)) / (p : ℝ) := by
      exact add_le_add (add_le_add ((abs_sum_le_sum_abs _ _).trans
        (middle_low_weighted_comparison hp hS hdense hgap hlow)) ha) hb
    _ = _ := by ring

private theorem abs_log_sub_le_two {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) :
    |Real.log x - Real.log y| ≤ 2 * |x - y| := by
  have upper {u v : ℝ} (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v) :
      Real.log u - Real.log v ≤ 2 * |u - v| := by
    have hu' : 0 < u := by linarith
    have hv' : 0 < v := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hu' hv')
    rw [Real.log_div hu'.ne' hv'.ne', div_sub_one hv'.ne'] at h
    refine h.trans ((div_le_iff₀ hv').mpr ?_)
    have h' := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * |u - v| by positivity)
    nlinarith [le_abs_self (u - v)]
  have h := upper hy hx
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith, upper hx hy⟩

/-- The uniform finite low-degree comparison suffices for the exact
quantitative permanent-to-determinant target used by the dense-row refinement. -/
theorem quantitativeLogPermanentDeterminant_of_low_rook_comparison
    (hlow : ∃ C ≥ (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      ∀ (S : Finset (ZMod q.val)), S.Nonempty → (q.val : ℝ) ≤ 3 * S.card →
        (∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) →
        (∑ m ∈ range (⌈30 * Real.sqrt q.val⌉₊ + 1),
          |rookCoefficient (centeredCirculant S) m -
            pairingRookCoefficient (centeredCirculant S) m|) ≤ C / q.val) :
    QuantitativeLogPermanentDeterminant := by
  obtain ⟨C, hC, N, hN⟩ := hlow
  let D := Real.exp (31^2) * (C + 16 * Real.exp (27 / 4)) + 48 + 24 * Real.exp (27 / 4)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨P, hP⟩ := exists_nat_ge (2 * D)
  refine ⟨2 * D, by positivity, max (max N 4096) P, fun q hq k S hcard hgap => ?_⟩
  have : Fact q.val.Prime := ⟨q.property⟩
  have hqR : 0 < (q.val : ℝ) := by exact_mod_cast q.property.pos
  have hdense : (q.val : ℝ) ≤ 3 * S.card := by
    have := (le_div_iff₀ hqR).mp (density_mem_denseRowInterval q.property.pos k.property).1
    rw [hcard]
    linarith
  have hS : S.Nonempty := card_pos.mp (by
    have : (0 : ℝ) < S.card := by linarith
    exact_mod_cast this)
  let x := (q.val : ℝ)^q.val * (normalizedCirculant S).permanent / (q.val.factorial : ℝ)
  let y := Real.exp (logDeterminantCorrection S)
  have hxy : |x - y| ≤ D / (q.val : ℝ) :=
    middle_permanent_sub_pairing_tsum (by omega) hS hdense hgap (hN q (by omega) S hS hdense hgap)
  have hy : 1 ≤ y := by
    have hp : 2 < q.val := by omega
    have hsum := hasSum_pairingRookCoefficient hp hS (fun l => (hgap l).trans_lt (by norm_num))
    have hzero : pairingRookCoefficient (centeredCirculant S) 0 = 1 := by
      let : Unique (RookPairing (Fin 0)) :=
        ⟨⟨1, fun i => i.elim0, fun i => i.elim0⟩,
          fun σ => Subtype.ext (Equiv.ext fun i => i.elim0)⟩
      simp [pairingRookCoefficient, rookContraction]
    change 1 ≤ Real.exp (logDeterminantCorrection S)
    rw [← hsum.tsum_eq, ← hzero]
    simpa using hsum.summable.sum_le_tsum ({0} : Finset ℕ)
      (fun m _ => pairingRookCoefficient_nonneg hp hS m)
  have hsmall : D / (q.val : ℝ) ≤ 1 / 2 := by
    have hPq : (P : ℝ) ≤ q.val := by exact_mod_cast (show P ≤ q.val by omega)
    exact (div_le_iff₀ hqR).mpr (by linarith)
  have hx : 1 / 2 ≤ x := by linarith [(abs_le.mp hxy).1]
  rw [normalizedLogPermanent_eq_matrix hcard, ← Real.log_exp (logDeterminantCorrection S)]
  calc
    |Real.log x - Real.log y| ≤ 2 * |x - y| := abs_log_sub_le_two hx (by linarith)
    _ ≤ (2 * D) / (q.val : ℝ) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hxy (by positivity)

/-- The inverse-order bound implies the uniform estimate used in the original reduction. -/
theorem uniformLogPermanentDeterminant_of_quantitative
    (h : QuantitativeLogPermanentDeterminant) : UniformLogPermanentDeterminant := by
  obtain ⟨C, _hC, N, hN⟩ := h
  intro η hη
  obtain ⟨M, hM⟩ := exists_nat_ge (C / η)
  refine ⟨max N M, fun q hq k S hcard hgap => ?_⟩
  have hq₀ : (0 : ℝ) < q.val := by exact_mod_cast q.property.pos
  have hMq : (M : ℝ) ≤ q.val := by exact_mod_cast le_of_max_le_right hq
  refine (hN q (le_of_max_le_left hq) k S hcard hgap).trans ((div_le_iff₀ hq₀).mpr ?_)
  simpa only [mul_comm] using (div_le_iff₀ hη).mp (hM.trans hMq)

end NemethSeberryShu
