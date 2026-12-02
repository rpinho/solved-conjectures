import Conjectures.NemethSeberryShuCoreDecomposition
import Conjectures.NemethSeberryShuCoreSum
import Conjectures.NemethSeberryShuMiddleReduction
import Conjectures.NemethSeberryShuNearFull

/-! Reduction of the middle-density estimate to the weighted count of numbered cores. -/

open Finset

namespace NemethSeberryShu

private theorem sum_convolution_le_product {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (L : ℕ) :
    (∑ m ∈ range (L + 1), ∑ k ∈ Icc 1 m, a k * b (m - k)) ≤
      (∑ k ∈ Icc 1 L, a k) * ∑ j ∈ range (L + 1), b j := by
  rw [sum_sigma', sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product']
  let encode (mk : Σ _ : ℕ, ℕ) : ℕ × ℕ := (mk.2, mk.1 - mk.2)
  apply sum_le_sum_of_injOn encode
  · intro i hi j hj heq
    have hi₂ := (mem_Icc.mp (mem_sigma.mp hi).2).2
    have hj₂ := (mem_Icc.mp (mem_sigma.mp hj).2).2
    have hfirst : i.2 = j.2 := congrArg Prod.fst heq
    have hsecond : i.1 - i.2 = j.1 - j.2 := congrArg Prod.snd heq
    exact congrArg₂ (fun x y : ℕ => (⟨x, y⟩ : Σ _ : ℕ, ℕ)) (by omega) hfirst
  · intro mk hm
    obtain ⟨mk, hmk, rfl⟩ := mem_image.mp hm
    obtain ⟨hm, hk⟩ := mem_sigma.mp hmk
    have hmL := mem_range.mp hm
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hk₁, by dsimp [encode]; omega⟩,
      mem_range.mpr (by dsimp [encode]; omega)⟩
  · exact fun _ _ => le_rfl
  · intro j _ _
    exact mul_nonneg (ha j.1) (hb j.2)

/-- Convolution bound separating the pure degree-two pairing term from core contractions. -/
private theorem abs_rookCoefficient_sub_pairing_le_convolution
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) {S : Finset (ZMod p)} (hS : S.Nonempty) (m : ℕ) :
    |rookCoefficient (centeredCirculant S) m -
        pairingRookCoefficient (centeredCirculant S) m| ≤
      ∑ k ∈ Icc 1 m,
        coreRookBound (centeredCirculant S) k *
          pairingRookCoefficient (centeredCirculant S) (m - k) := by
  obtain ⟨hr0, hc0⟩ := centeredCirculant_sum_eq_zero S hS
  exact abs_rookCoefficient_sub_pairing_le_convolution_of_nonneg (centeredCirculant S) m hr0 hc0
    (pairingRookCoefficient_nonneg hp hS)

/-- The low-degree core sum controls the total low-degree rook error. -/
theorem sum_abs_rookCoefficient_sub_pairing_le {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) {S : Finset (ZMod p)} (hS : S.Nonempty) (hdense : (p : ℝ) ≤ 3 * S.card)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) (L : ℕ) :
    (∑ m ∈ range (L + 1), |rookCoefficient (centeredCirculant S) m -
      pairingRookCoefficient (centeredCirculant S) m|) ≤
      (∑ k ∈ Icc 1 L, coreRookBound (centeredCirculant S) k) * Real.exp (27 / 4) := by
  refine (sum_le_sum fun m _ => abs_rookCoefficient_sub_pairing_le_convolution hp hS m).trans ?_
  refine (sum_convolution_le_product (coreRookBound_nonneg (centeredCirculant S))
    (pairingRookCoefficient_nonneg hp hS) L).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_pairingRookCoefficient_le hp hS hdense hgap _)
    (sum_nonneg fun k _ => coreRookBound_nonneg _ k)

/-- At the square-root cutoff it suffices to bound the normalized core sum by the
majorant obtained by counting paths and high vertices. -/
theorem quantitativeLogPermanentDeterminant_of_core_majorant {D : ℝ} (hD : 1 ≤ D)
    (hcore : ∃ N₀ : ℕ, ∀ q : Nat.Primes, N₀ ≤ q.val → ∀ (S : Finset (ZMod q.val)),
      S.Nonempty → (q.val : ℝ) ≤ 3 * S.card → (∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) →
      let L := ⌈30 * Real.sqrt q.val⌉₊
      (∑ k ∈ Icc 1 L, coreRookBound (centeredCirculant S) k) ≤
        ∑ e ∈ Icc 1 L, ∑ v ∈ range (2 * e / 3 + 1), D ^ e * ((e : ℝ) / q.val) ^ (e - v)) :
    QuantitativeLogPermanentDeterminant := by
  obtain ⟨N₀, hcore⟩ := hcore
  have hD₀ : 0 ≤ D := by linarith
  let A := (2 * D) ^ 3
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((31 * A) ^ 2)
  apply quantitativeLogPermanentDeterminant_of_low_rook_comparison
  refine ⟨6 * A * Real.exp (27 / 4), by dsimp [A]; positivity,
    max (max N₀ N₁) 3, fun q hq S hS hdense hgap => ?_⟩
  have : Fact q.val.Prime := ⟨q.property⟩
  have hq₃ : 2 < q.val := by omega
  have hqR : (0 : ℝ) < q.val := by exact_mod_cast q.property.pos
  let L := ⌈30 * Real.sqrt q.val⌉₊
  have hthreshold : (31 * A) ^ 2 ≤ (q.val : ℝ) := hN₁.trans (by
    exact_mod_cast (show N₁ ≤ q.val by omega))
  have hlarge : 31 * A ≤ Real.sqrt q.val :=
    (Real.le_sqrt (by dsimp [A]; positivity) hqR.le).mpr hthreshold
  have hsqrt : 1 ≤ Real.sqrt q.val :=
    (Real.le_sqrt (by norm_num) hqR.le).mpr (by norm_num; exact_mod_cast q.property.one_lt.le)
  have hL : (L : ℝ) ≤ 31 * Real.sqrt q.val := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 30 * Real.sqrt q.val)
    change (L : ℝ) < 30 * Real.sqrt q.val + 1 at this
    linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsmall : A * L ≤ (q.val : ℝ) := calc
    A * L ≤ A * (31 * Real.sqrt q.val) := mul_le_mul_of_nonneg_left hL hA
    _ = (31 * A) * Real.sqrt q.val := by ring
    _ ≤ Real.sqrt q.val * Real.sqrt q.val :=
      mul_le_mul_of_nonneg_right hlarge (Real.sqrt_nonneg _)
    _ = q.val := Real.mul_self_sqrt hqR.le
  calc
    _ ≤ (∑ k ∈ Icc 1 L, coreRookBound (centeredCirculant S) k) * Real.exp (27 / 4) :=
      sum_abs_rookCoefficient_sub_pairing_le hq₃ hS hdense hgap L
    _ ≤ (6 * A / (q.val : ℝ)) * Real.exp (27 / 4) := by
      exact mul_le_mul_of_nonneg_right
        ((hcore q (by omega) S hS hdense hgap).trans (sum_core_majorant_le hD hqR hsmall))
        (Real.exp_nonneg _)
    _ = _ := by ring

end NemethSeberryShu
