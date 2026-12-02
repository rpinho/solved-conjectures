import Conjectures.NemethSeberryShuGaussianTail
import Conjectures.NemethSeberryShuMiddlePairing

/-! Inverse-order bounds for the two tails at a square-root degree cutoff. -/

open Finset

namespace NemethSeberryShu

private theorem two_thirds_pow_cutoff_le {p L : ℕ} (hL : 30 * Real.sqrt p ≤ (L : ℝ)) :
    (2 / 3 : ℝ) ^ (L + 1) ≤ Real.exp (-10 * Real.sqrt p) := by
  have hlog : Real.log (2 / 3 : ℝ) ≤ -(1 / 3 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
    linarith
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2 / 3), ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  calc
    _ ≤ ((L : ℝ) + 1) * -(1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ _ := by linarith

private theorem exp_neg_sqrt_le {p : ℕ} (hp : 0 < p) :
    Real.exp (-Real.sqrt p) ≤ 24 / (p : ℝ)^2 := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have h := Real.pow_div_factorial_le_exp (Real.sqrt p) (Real.sqrt_nonneg (p : ℝ)) 4
  have hsq : Real.sqrt (p : ℝ) ^ 4 = (p : ℝ)^2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hp'.le]
  rw [hsq] at h
  norm_num [Nat.factorial] at h
  rw [Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos _) (by positivity)).mpr (by
    rw [inv_div]
    exact h)

/-- At a cutoff of at least thirty times the square root of the order,
the remaining factorially weighted rook coefficients sum to at most `48 / p`. -/
theorem normalized_rook_gaussian_tail_inv_order {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hdense : (p : ℝ) ≤ 3 * S.card)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) {L : ℕ}
    (hL : 30 * Real.sqrt p ≤ (L : ℝ)) :
    (∑ m ∈ Ioc L p, rookNormalization p m * |rookCoefficient (centeredCirculant S) m|) ≤
      48 / (p : ℝ) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hpos : 0 < (p : ℝ) := by linarith
  calc
    _ ≤ (p + 1 : ℝ) * (2 / 3 : ℝ) ^ (L + 1) * Real.exp (9 * Real.sqrt p) :=
      normalized_rook_gaussian_tail_le S hS hdense hgap L
    _ ≤ (p + 1 : ℝ) * Real.exp (-10 * Real.sqrt p) * Real.exp (9 * Real.sqrt p) := by
      gcongr
      exact two_thirds_pow_cutoff_le hL
    _ = (p + 1 : ℝ) * Real.exp (-Real.sqrt p) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (p + 1 : ℝ) * (24 / (p : ℝ)^2) := by gcongr; exact exp_neg_sqrt_le hp
    _ ≤ 48 / (p : ℝ) := by
      calc
        _ ≤ (2 * (p : ℝ)) * (24 / (p : ℝ)^2) := by gcongr; linarith
        _ = _ := by field_simp; norm_num

/-- The pairing series has an inverse-order tail at the same cutoff. -/
theorem abs_tsum_pairingRookCoefficient_tail_inv_order {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) {S : Finset (ZMod p)} (hS : S.Nonempty) (hdense : (p : ℝ) ≤ 3 * S.card)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) {L : ℕ}
    (hL : 30 * Real.sqrt p ≤ (L : ℝ)) :
    |∑' m : ℕ, pairingRookCoefficient (centeredCirculant S) (m + (L + 1))| ≤
      (24 * Real.exp (27 / 4)) / (p : ℝ) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hneg : -10 * Real.sqrt p ≤ -Real.sqrt p := by linarith [Real.sqrt_nonneg (p : ℝ)]
  have hge := (two_thirds_pow_cutoff_le hL).trans (Real.exp_le_exp.mpr hneg)
  calc
    _ ≤ (2 / 3 : ℝ) ^ (L + 1) * Real.exp (27 / 4) :=
      abs_tsum_pairingRookCoefficient_tail_le hp hS hdense hgap L
    _ ≤ (24 / (p : ℝ)^2) * Real.exp (27 / 4) := by
      gcongr
      exact hge.trans (exp_neg_sqrt_le (by omega))
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith

end NemethSeberryShu
