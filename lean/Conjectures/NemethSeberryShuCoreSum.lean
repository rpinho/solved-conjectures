import Mathlib.Analysis.SpecificLimits.Normed

/-! Summation of the low-degree core majorant for the middle-density circulant estimate. -/

open Finset

namespace NemethSeberryShu

private theorem core_majorant_term_le {D x : ℝ} (hD : 1 ≤ D) (hx₀ : 0 ≤ x)
    (hx : (2 * D) ^ 3 * x ≤ 1) {e v : ℕ} (he : 0 < e) (hv : 3 * v ≤ 2 * e) :
    D ^ e * x ^ (e - v) ≤ (2 * D) ^ 3 * x * (1 / 2 : ℝ) ^ e := by
  have hbase : 1 ≤ (2 * D : ℝ) := by linarith
  have hbase₀ : 0 ≤ 2 * D := by linarith
  have hd : e ≤ 3 * (e - v) := by omega
  have hd₀ : 0 < e - v := by omega
  have hproduct₀ : 0 ≤ (2 * D) ^ 3 * x := mul_nonneg (pow_nonneg hbase₀ _) hx₀
  have hprod : (2 * D) ^ e * x ^ (e - v) ≤ (2 * D) ^ 3 * x := by
    calc
      _ ≤ (2 * D) ^ (3 * (e - v)) * x ^ (e - v) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase hd) (pow_nonneg hx₀ _)
      _ = ((2 * D) ^ 3 * x) ^ (e - v) := by rw [pow_mul, ← mul_pow]
      _ ≤ (2 * D) ^ 3 * x := by
        simpa only [pow_one] using pow_le_pow_of_le_one hproduct₀ hx hd₀
  calc
    D ^ e * x ^ (e - v) = ((2 * D) ^ e * x ^ (e - v)) * (1 / 2 : ℝ) ^ e := by
      rw [mul_right_comm, ← mul_pow]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod (by positivity)

/-- If the cutoff `L` is at most `p / (2D)^3`, the sum of the core majorants
over path counts `e` and high-vertex counts `v` is bounded by a constant times `1/p`. -/
theorem sum_core_majorant_le {D p : ℝ} (hD : 1 ≤ D) (hp : 0 < p) {L : ℕ}
    (hL : (2 * D) ^ 3 * L ≤ p) :
    (∑ e ∈ Icc 1 L, ∑ v ∈ range (2 * e / 3 + 1),
      D ^ e * ((e : ℝ) / p) ^ (e - v)) ≤ 6 * (2 * D) ^ 3 / p := by
  have hD₀ : 0 ≤ D := by linarith
  have hinner (e : ℕ) (he : e ∈ Icc 1 L) :
      (∑ v ∈ range (2 * e / 3 + 1), D ^ e * ((e : ℝ) / p) ^ (e - v)) ≤
        ((2 * D) ^ 3 / p) * ((e : ℝ) ^ 2 * (1 / 2 : ℝ) ^ e) := by
    rcases mem_Icc.mp he with ⟨he₁, heL⟩
    have hx : (2 * D) ^ 3 * ((e : ℝ) / p) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hp, one_mul]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast heL) (by positivity)).trans hL
    have hcount : (2 * e / 3 + 1 : ℕ) ≤ e := by omega
    calc
      _ ≤ ∑ v ∈ range (2 * e / 3 + 1), (2 * D) ^ 3 * ((e : ℝ) / p) * (1 / 2 : ℝ) ^ e :=
        sum_le_sum fun v hv => core_majorant_term_le hD (by positivity) hx he₁
          (by have := mem_range.mp hv; omega)
      _ ≤ (e : ℝ) * ((2 * D) ^ 3 * ((e : ℝ) / p) * (1 / 2 : ℝ) ^ e) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)
      _ = _ := by ring
  have hsum : HasSum (fun e : ℕ => (e : ℝ) ^ 2 * (1 / 2 : ℝ) ^ e) 6 := by
    convert hasSum_sq_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num) using 1
    norm_num
  calc
    _ ≤ ∑ e ∈ Icc 1 L, ((2 * D) ^ 3 / p) * ((e : ℝ) ^ 2 * (1 / 2 : ℝ) ^ e) :=
      sum_le_sum hinner
    _ ≤ ((2 * D) ^ 3 / p) * 6 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((hsum.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq hsum.tsum_eq)
        (by positivity)
    _ = _ := by ring

end NemethSeberryShu
