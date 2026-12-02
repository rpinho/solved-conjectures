import Conjectures.NemethSeberryShuAlternativePairCoefficient
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Nat.Choose.Central

/-! Bounds for the choices in an encoding of numbered cores. -/

open Finset

namespace NemethSeberryShu

/-- The number of pairings of `2 * e` numbered ends is at most `2 ^ e * e!`. -/
theorem card_rookPairing_le_two_pow_mul_factorial (e : ℕ) :
    Fintype.card (RookPairing (Fin (2 * e))) ≤ 2 ^ e * e.factorial := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ e * e.factorial)
  rw [card_rookPairing_mul, ← Nat.choose_mul_factorial_mul_factorial (show e ≤ 2 * e by omega),
    show 2 * e - e = e by omega]
  have hc : (2 * e).choose e ≤ 2 ^ e * 2 ^ e := by
    rw [← pow_add, ← two_mul]
    exact Nat.choose_le_two_pow _ _
  calc
    _ ≤ (2 ^ e * 2 ^ e) * e.factorial * e.factorial := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ hc)
    _ = _ := by ring

/-- A composition records the degree blocks of numbered vertices. -/
theorem card_composition_two_mul_le (e : ℕ) :
    Fintype.card (Composition (2 * e)) ≤ 4 ^ e := by
  rw [composition_card, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

/-- After accounting for the numbering of the vertices, each remaining factorial
factor is at most the number of paths. -/
theorem factorial_div_factorial_le_pow {e v : ℕ} (hv : v ≤ e) :
    (e.factorial : ℝ) / v.factorial ≤ (e : ℝ) ^ (e - v) := by
  have h : e.factorial ≤ v.factorial * e ^ (e - v) := by
    induction e with
    | zero => simp [show v = 0 by omega]
    | succ e ih =>
      rcases eq_or_lt_of_le hv with rfl | hv'
      · simp
      · have hve : v ≤ e := by omega
        rw [Nat.factorial_succ, show e + 1 - v = (e - v) + 1 by omega, pow_succ]
        calc
          _ ≤ (e + 1) * (v.factorial * e ^ (e - v)) := Nat.mul_le_mul_left _ (ih hve)
          _ ≤ (e + 1) * (v.factorial * (e + 1) ^ (e - v)) := by gcongr; omega
          _ = _ := by ring
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < v.factorial)).mpr
  rw [mul_comm]
  exact_mod_cast h

/-- The sum of the geometric weights over length functions with values in `1..L`
is at most one, uniformly in the number of paths. -/
theorem sum_path_length_weights_le_one (e L : ℕ) :
    (∑ f : Fin e → Fin L, (1 / 2 : ℝ) ^ (∑ i, ((f i : ℕ) + 1))) ≤ 1 := by
  have hgeom : (∑ l : Fin L, (1 / 2 : ℝ) ^ ((l : ℕ) + 1)) ≤ 1 := by
    simp only [pow_succ, ← sum_mul, Fin.sum_univ_eq_sum_range]
    calc
      _ ≤ (∑' j : ℕ, (1 / 2 : ℝ) ^ j) * (1 / 2) := by
        gcongr
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
          (fun j _ => by positivity)
      _ = 1 := by rw [tsum_geometric_of_norm_lt_one (by norm_num)]; norm_num
  simp_rw [← prod_pow_eq_pow_sum]
  calc
    _ = ∏ _i : Fin e, ∑ l : Fin L, (1 / 2 : ℝ) ^ ((l : ℕ) + 1) := by
      simpa only [Fintype.piFinset_univ] using
        (sum_prod_piFinset (univ : Finset (Fin L))
          (fun (_ : Fin e) l => (1 / 2 : ℝ) ^ ((l : ℕ) + 1)))
    _ ≤ 1 := prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) (fun _ _ => hgeom)

/-- Group the bounded length functions by their total length. -/
theorem sum_card_path_length_fiber_le_one (e L : ℕ) :
    (∑ k ∈ Icc 1 L, ((univ.filter fun f : Fin e → Fin L =>
      (∑ i, ((f i : ℕ) + 1)) = k).card : ℝ) * (1 / 2 : ℝ) ^ k) ≤ 1 := by
  classical
  let lengthSum (f : Fin e → Fin L) := ∑ i, ((f i : ℕ) + 1)
  have heq (k : ℕ) :
      ((univ.filter fun f => lengthSum f = k).card : ℝ) * (1 / 2 : ℝ) ^ k =
        ∑ f ∈ univ.filter (fun f => lengthSum f = k), (1 / 2 : ℝ) ^ lengthSum f := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]
  change (∑ k ∈ Icc 1 L, ((univ.filter fun f => lengthSum f = k).card : ℝ) *
    (1 / 2 : ℝ) ^ k) ≤ 1
  simp_rw [heq, sum_fiberwise_eq_sum_filter]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans
    (sum_path_length_weights_le_one e L)

/-- The cardinal bound from an injection of numbered cores gives the desired
weighted majorant at a fixed number of paths and high vertices. -/
theorem sum_numbered_core_count_le {p : ℝ} (hp : 0 < p) {e v L : ℕ} (hv : v ≤ e)
    (count : ℕ → ℕ)
    (hcount : ∀ k ∈ Icc 1 L, count k * v.factorial ≤
      Fintype.card (Composition (2 * e)) * 2 ^ v *
        Fintype.card (RookPairing (Fin (2 * e))) *
        (univ.filter fun f : Fin e → Fin L => (∑ i, ((f i : ℕ) + 1)) = k).card * k.factorial) :
    (∑ k ∈ Icc 1 L, (count k : ℝ) / k.factorial *
      (p ^ v / p ^ e * 8 ^ e * (1 / 2 : ℝ) ^ k)) ≤ 128 ^ e * (e / p) ^ (e - v) := by
  let choices := (Fintype.card (Composition (2 * e)) : ℝ) * 2 ^ v *
    Fintype.card (RookPairing (Fin (2 * e)))
  let lengths (k : ℕ) := (univ.filter fun f : Fin e → Fin L => (∑ i, ((f i : ℕ) + 1)) = k).card
  have hchoices : choices ≤ 16 ^ e * e.factorial := by
    dsimp [choices]
    calc
      _ ≤ (4 : ℝ) ^ e * 2 ^ e * (2 ^ e * e.factorial) := by
        gcongr
        · exact_mod_cast card_composition_two_mul_le e
        · norm_num
        · exact_mod_cast card_rookPairing_le_two_pow_mul_factorial e
      _ = _ := by simp only [← mul_assoc, ← mul_pow]; norm_num
  have hnormalized (k : ℕ) (hk : k ∈ Icc 1 L) :
      (count k : ℝ) / k.factorial ≤ choices / v.factorial * lengths k := by
    have hc : (count k : ℝ) * v.factorial ≤ choices * lengths k * k.factorial := by
      dsimp [choices, lengths]
      exact_mod_cast hcount k hk
    have h := div_le_div_of_nonneg_right hc
      (show 0 ≤ (v.factorial : ℝ) * k.factorial by positivity)
    convert h using 1 <;>
      field_simp [show (v.factorial : ℝ) ≠ 0 by positivity,
        show (k.factorial : ℝ) ≠ 0 by positivity]
  have hpowers : p ^ e = p ^ v * p ^ (e - v) := by rw [← pow_add, Nat.add_sub_of_le hv]
  have hquot : p ^ v / p ^ e = (p ^ (e - v))⁻¹ := by
    rw [hpowers, div_eq_mul_inv]
    field_simp
  calc
    _ ≤ (choices / v.factorial * (p ^ v / p ^ e * 8 ^ e)) *
        ∑ k ∈ Icc 1 L, (lengths k : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      exact (mul_le_mul_of_nonneg_right (hnormalized k hk) (by positivity)).trans_eq (by ring)
    _ ≤ choices / v.factorial * (p ^ v / p ^ e * 8 ^ e) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (sum_card_path_length_fiber_le_one e L)
        (by positivity : 0 ≤ choices / v.factorial * (p ^ v / p ^ e * 8 ^ e))
    _ ≤ (16 ^ e * e.factorial) / v.factorial * (p ^ v / p ^ e * 8 ^ e) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hchoices (by positivity)) (by positivity)
    _ = (128 : ℝ) ^ e * ((e.factorial : ℝ) / v.factorial / p ^ (e - v)) := by
      rw [hquot, show (128 : ℝ) = 16 * 8 by norm_num, mul_pow]
      ring
    _ ≤ _ := by
      rw [div_pow]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (factorial_div_factorial_le_pow hv) (by positivity))
        (by positivity)

end NemethSeberryShu
