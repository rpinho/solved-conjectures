import Conjectures.NemethSeberryShuRookRateBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Factorial rook weights below the square-root cutoff. -/

open Finset

namespace NemethSeberryShu

private theorem rookNormalization_eq_prod {p m : ℕ} (hm : m ≤ p) :
    rookNormalization p m = ∏ j ∈ range m, (p : ℝ) / ((p : ℝ) - j) := by
  have hfac : (((p - m).factorial : ℕ) : ℝ) * (p.descFactorial m : ℝ) =
      (p.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hm
  have hprod : (p.descFactorial m : ℝ) = ∏ j ∈ range m, ((p : ℝ) - j) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply prod_congr rfl
    intro j hj
    exact Nat.cast_sub ((mem_range.mp hj).le.trans hm)
  have hdesc : (p.descFactorial m : ℝ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfac
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)) hfac.symm
  rw [prod_div_distrib, prod_const, card_range, ← hprod, rookNormalization, ← hfac]
  field_simp

private theorem twice_sum_range_cast (m : ℕ) :
    (2 : ℝ) * ∑ j ∈ range m, (j : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

/-- Below half the matrix order, the rook weight is at least one and grows at
most as the exponential of the squared degree divided by the order. -/
theorem rookNormalization_exp_bounds {p m : ℕ} (hp : 0 < p) (hm : 2 * m ≤ p) :
    1 ≤ rookNormalization p m ∧ rookNormalization p m ≤ Real.exp ((m : ℝ)^2 / p) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hden (j : ℕ) (hj : j ∈ range m) : 0 < (p : ℝ) - j := by
    have : j < p := by have := mem_range.mp hj; omega
    exact sub_pos.mpr (by exact_mod_cast this)
  have hhalf {j : ℕ} (hj : j ∈ range m) : (2 : ℝ) * j ≤ p := by
    have : 2 * j ≤ p := by have := mem_range.mp hj; omega
    exact_mod_cast this
  rw [rookNormalization_eq_prod (show m ≤ p by omega)]
  constructor
  · exact one_le_prod₀ fun j hj => (le_div_iff₀ (hden j hj)).mpr (by
      simp only [one_mul]
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith)
  · calc
      _ ≤ ∏ j ∈ range m, Real.exp (2 * (j : ℝ) / p) := by
        apply prod_le_prod₀
        · exact fun j hj => div_nonneg hp'.le (hden j hj).le
        · intro j hj
          have heq : (p : ℝ) / ((p : ℝ) - j) = 1 + (j : ℝ) / ((p : ℝ) - j) := by
            field_simp [(hden j hj).ne']
            ring
          rw [heq]
          refine le_trans ?_ (by
            simpa only [add_comm] using Real.add_one_le_exp (2 * (j : ℝ) / p))
          apply add_le_add_right
          apply (div_le_div_iff₀ (hden j hj) hp').mpr
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr (hhalf hj))]
      _ = Real.exp ((m : ℝ) * ((m : ℝ) - 1) / p) := by
        simp only [← Real.exp_sum, div_eq_mul_inv, ← sum_mul, ← mul_sum, twice_sum_range_cast]
      _ ≤ _ := by
        gcongr
        nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- A uniform bound on the squared degree divided by the order gives a
quadratic bound on the weight's deviation from one. -/
theorem rookNormalization_sub_one_le {p m : ℕ} (hp : 0 < p) (hm : 2 * m ≤ p)
    {A : ℝ} (hA : (m : ℝ)^2 / p ≤ A) :
    rookNormalization p m - 1 ≤ Real.exp A * ((m : ℝ)^2 / p) := by
  let x : ℝ := (m : ℝ)^2 / p
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero x)] at h
  calc
    _ ≤ Real.exp x - 1 := sub_le_sub_right (rookNormalization_exp_bounds hp hm).2 1
    _ ≤ Real.exp x * x := by linarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hA) hx

end NemethSeberryShu
