import Conjectures.NemethSeberryShuPairingGeometricSeries

/-! Uniform generating-function and tail bounds for the circulant pairing series. -/

open Classical Finset
open scoped BigOperators

namespace NemethSeberryShu

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- Every pairing rook coefficient of a centered binary circulant is nonnegative. -/
theorem pairingRookCoefficient_nonneg (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) (m : ℕ) :
    0 ≤ pairingRookCoefficient (centeredCirculant S) m := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · rw [pairingRookCoefficient_even hp S hS r]
    exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _
  · rw [pairingRookCoefficient_odd]

private theorem sum_pairFrequencyWeight (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) :
    2 * (∑ c : FrequencyPairs p, pairFrequencyWeight S c) =
      (p : ℝ) / S.card - 1 := by
  let f (l : ZMod p) : ℝ := ‖centeredFourier S l‖ ^ 2
  have hf0 : f 0 = 0 := by simp [f, centeredFourier]
  have hparseval : ∑ l : ZMod p, f l = (p : ℝ) / S.card - 1 := centeredFourier_parseval hS
  rw [← sum_erase_add univ f (mem_univ 0), hf0, add_zero] at hparseval
  rw [sum_subtype (p := fun l : ZMod p => l ≠ 0) (univ.erase 0) (by simp) f,
    ← (signedFrequencyEquiv hp).sum_comp, Fintype.sum_prod_type] at hparseval
  simp only [Fintype.sum_bool, signedFrequencyEquiv_false] at hparseval
  have htrue (c : FrequencyPairs p) :
      (signedFrequencyEquiv hp (c, true)).1 = -c.1.1 := by
    simpa only [Bool.not_false, signedFrequencyEquiv_false] using
      signedFrequencyEquiv_true hp c false
  have hneg (l : ZMod p) : f (-l) = f l := by
    simp only [f, centeredFourier_neg, Complex.norm_conj]
  have hpair (c : FrequencyPairs p) :
      f (signedFrequencyEquiv hp (c, true)).1 + f c.1.1 =
        2 * pairFrequencyWeight S c := by
    rw [htrue c, hneg]
    dsimp [f, pairFrequencyWeight]
    ring
  rw [sum_congr rfl fun c _ => hpair c, ← mul_sum] at hparseval
  exact hparseval

private theorem inv_one_sub_le_exp_three_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 9 / 16) :
    (1 - u)⁻¹ ≤ Real.exp (3 * u) := by
  have hpos : 0 < 1 - u := by linarith
  have hlin : (1 - u)⁻¹ ≤ 1 + 3 * u := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  exact hlin.trans ((add_comm (1 : ℝ) (3 * u)).trans_le (Real.add_one_le_exp (3 * u)))

private theorem sq_le_sixteen_mul_threeHalves_pow (m : ℕ) :
    (m : ℝ) ^ 2 ≤ 16 * (3 / 2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rcases lt_or_ge m 5 with hm | hm
    · interval_cases m <;> norm_num
    · have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm
      have hstep : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (m : ℝ) ^ 2 := by
        push_cast
        nlinarith
      calc
        ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (m : ℝ) ^ 2 := hstep
        _ ≤ (3 / 2 : ℝ) * (16 * (3 / 2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 16 * (3 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

private theorem hasSum_scaled_pairingRookCoefficient (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) :
    HasSum (fun m => (3 / 2 : ℝ) ^ m * pairingRookCoefficient (centeredCirculant S) m)
      (∏ c : FrequencyPairs p, (1 - (9 / 4 : ℝ) * pairFrequencyWeight S c)⁻¹) := by
  let x (c : FrequencyPairs p) : ℝ := (9 / 4 : ℝ) * pairFrequencyWeight S c
  have hx0 (c : FrequencyPairs p) : 0 ≤ x c := by
    dsimp [x, pairFrequencyWeight]
    positivity
  have hx1 (c : FrequencyPairs p) : x c < 1 := by
    dsimp [x, pairFrequencyWeight]
    have hc := hgap c.1.1
    have hnn := norm_nonneg (centeredFourier S c.1.1)
    nlinarith
  have hgeom := hasSum_wordMultiplicities_geometric x hx0 hx1
  have hscale (r : ℕ) :
      (∑ m : WordMultiplicities (FrequencyPairs p) r, ∏ c, x c ^ (m.1 c : ℕ)) =
        (3 / 2 : ℝ) ^ (2 * r) *
          pairingRookCoefficient (centeredCirculant S) (2 * r) := by
    rw [pairingRookCoefficient_even hp S hS r, frequencyPairCoefficient, mul_sum]
    apply sum_congr rfl
    intro m _
    dsimp only [x]
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum univ (fun c => (m.1 c : ℕ)) (9 / 4 : ℝ), m.2,
      pow_mul (3 / 2 : ℝ) 2 r]
    norm_num
  simp_rw [hscale] at hgeom
  let double (r : ℕ) := 2 * r
  have hinj : Function.Injective double := fun a b hab => by
    change 2 * a = 2 * b at hab
    omega
  have hzero (n : ℕ) (hn : n ∉ Set.range double) :
      (3 / 2 : ℝ) ^ n * pairingRookCoefficient (centeredCirculant S) n = 0 := by
    have hn' : 2 * (n / 2) ≠ n := fun h => hn ⟨n / 2, h⟩
    have hodd : pairingRookCoefficient (centeredCirculant S) n = 0 :=
      (congrArg (pairingRookCoefficient (centeredCirculant S))
        (show n = 2 * (n / 2) + 1 by omega)).trans
        (pairingRookCoefficient_odd (centeredCirculant S) (n / 2))
    rw [hodd, mul_zero]
  exact (hinj.hasSum_iff hzero).mp hgeom

private theorem scaled_pairing_tsum_le (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hdense : (p : ℝ) ≤ 3 * S.card)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) :
    (∏ c : FrequencyPairs p, (1 - (9 / 4 : ℝ) * pairFrequencyWeight S c)⁻¹) ≤
      Real.exp (27 / 4) := by
  have hk : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have hsum_le : (∑ c : FrequencyPairs p, pairFrequencyWeight S c) ≤ 1 := by
    have hpar := sum_pairFrequencyWeight hp hS
    have hdiv : (p : ℝ) / S.card ≤ 3 := (div_le_iff₀ hk).2 (by linarith)
    linarith
  calc
    (∏ c : FrequencyPairs p, (1 - (9 / 4 : ℝ) * pairFrequencyWeight S c)⁻¹) ≤
        ∏ c : FrequencyPairs p, Real.exp (3 * ((9 / 4 : ℝ) * pairFrequencyWeight S c)) := by
      apply Finset.prod_le_prod₀
      · intro c _
        have hc := hgap c.1.1
        have hnn := norm_nonneg (centeredFourier S c.1.1)
        have hlt : (9 / 4 : ℝ) * pairFrequencyWeight S c < 1 := by
          dsimp [pairFrequencyWeight]
          nlinarith
        exact inv_nonneg.mpr (sub_nonneg.mpr hlt.le)
      · intro c _
        have hc := hgap c.1.1
        have hnn := norm_nonneg (centeredFourier S c.1.1)
        exact inv_one_sub_le_exp_three_mul (by dsimp [pairFrequencyWeight]; positivity)
          (by dsimp [pairFrequencyWeight]; nlinarith)
    _ = Real.exp (∑ c : FrequencyPairs p, (27 / 4 : ℝ) * pairFrequencyWeight S c) := by
      rw [← Real.exp_sum]
      congr 1
      apply sum_congr rfl
      intro c _
      ring
    _ ≤ Real.exp (27 / 4) := by
      rw [← mul_sum]
      exact Real.exp_le_exp.mpr (by linarith)

private theorem sum_le_of_scaled_hasSum {b : ℕ → ℝ} {T : ℝ}
    (hb : ∀ m, 0 ≤ b m) (hs : HasSum (fun m => (3 / 2 : ℝ) ^ m * b m) T) (s : Finset ℕ) :
    (∑ m ∈ s, b m) ≤ T := by
  calc
    (∑ m ∈ s, b m) ≤ ∑ m ∈ s, (3 / 2 : ℝ) ^ m * b m := by
      apply sum_le_sum
      intro m _
      have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (hb m)
    _ ≤ ∑' m, (3 / 2 : ℝ) ^ m * b m :=
      hs.summable.sum_le_tsum s fun m _ => mul_nonneg (by positivity) (hb m)
    _ = T := hs.tsum_eq

private theorem sum_sq_mul_le_of_scaled_hasSum {b : ℕ → ℝ} {T : ℝ}
    (hb : ∀ m, 0 ≤ b m) (hs : HasSum (fun m => (3 / 2 : ℝ) ^ m * b m) T) (s : Finset ℕ) :
    (∑ m ∈ s, (m : ℝ) ^ 2 * b m) ≤ 16 * T := by
  calc
    (∑ m ∈ s, (m : ℝ) ^ 2 * b m) ≤
        ∑ m ∈ s, 16 * ((3 / 2 : ℝ) ^ m * b m) := by
      apply sum_le_sum
      intro m _
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (sq_le_sixteen_mul_threeHalves_pow m) (hb m)
    _ = 16 * ∑ m ∈ s, (3 / 2 : ℝ) ^ m * b m := (mul_sum _ _ _).symm
    _ ≤ 16 * ∑' m, (3 / 2 : ℝ) ^ m * b m :=
      mul_le_mul_of_nonneg_left
        (hs.summable.sum_le_tsum s fun m _ => mul_nonneg (by positivity) (hb m)) (by norm_num)
    _ = 16 * T := by rw [hs.tsum_eq]

private theorem abs_tsum_tail_le_of_scaled_hasSum {b : ℕ → ℝ} {T : ℝ}
    (hb : ∀ m, 0 ≤ b m) (hs : HasSum (fun m => (3 / 2 : ℝ) ^ m * b m) T) (L : ℕ) :
    |∑' m : ℕ, b (m + (L + 1))| ≤ (2 / 3 : ℝ) ^ (L + 1) * T := by
  have hshift : Summable (fun m : ℕ => (3 / 2 : ℝ) ^ (m + (L + 1)) * b (m + (L + 1))) :=
    (summable_nat_add_iff (L + 1)).mpr hs.summable
  have hle (m : ℕ) :
      b (m + (L + 1)) ≤
        (2 / 3 : ℝ) ^ (L + 1) * ((3 / 2 : ℝ) ^ (m + (L + 1)) * b (m + (L + 1))) := by
    rw [pow_add (3 / 2 : ℝ) m (L + 1)]
    have hcancel : (2 / 3 : ℝ) ^ (L + 1) * (3 / 2 : ℝ) ^ (L + 1) = 1 := by
      rw [← mul_pow, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_pow]
    have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    calc
      b (m + (L + 1)) = 1 * b (m + (L + 1)) := (one_mul _).symm
      _ ≤ (3 / 2 : ℝ) ^ m * b (m + (L + 1)) :=
        mul_le_mul_of_nonneg_right hpow (hb _)
      _ = (2 / 3 : ℝ) ^ (L + 1) *
            ((3 / 2 : ℝ) ^ m * (3 / 2 : ℝ) ^ (L + 1) * b (m + (L + 1))) := by
        linear_combination -((3 / 2 : ℝ) ^ m * b (m + (L + 1))) * hcancel
  have hbsum : Summable (fun m : ℕ => b (m + (L + 1))) :=
    (hshift.mul_left _).of_nonneg_of_le (fun m => hb _) hle
  rw [abs_of_nonneg (tsum_nonneg fun m => hb _)]
  calc
    (∑' m : ℕ, b (m + (L + 1))) ≤
        ∑' m : ℕ, (2 / 3 : ℝ) ^ (L + 1) * ((3 / 2 : ℝ) ^ (m + (L + 1)) * b (m + (L + 1))) :=
      hbsum.tsum_le_tsum hle (hshift.mul_left _)
    _ = (2 / 3 : ℝ) ^ (L + 1) * ∑' m : ℕ, (3 / 2 : ℝ) ^ (m + (L + 1)) * b (m + (L + 1)) :=
      tsum_mul_left
    _ ≤ (2 / 3 : ℝ) ^ (L + 1) * ∑' m : ℕ, (3 / 2 : ℝ) ^ m * b m := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← hs.summable.sum_add_tsum_nat_add (L + 1)]
      have hprefix : 0 ≤ ∑ i ∈ range (L + 1), (3 / 2 : ℝ) ^ i * b i :=
        sum_nonneg fun i _ => mul_nonneg (by positivity) (hb i)
      linarith
    _ = (2 / 3 : ℝ) ^ (L + 1) * T := by rw [hs.tsum_eq]

/-- Any finite partial sum of pairing rook coefficients is uniformly bounded. -/
theorem sum_pairingRookCoefficient_le (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hdense : (p : ℝ) ≤ 3 * S.card)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) (s : Finset ℕ) :
    (∑ m ∈ s, pairingRookCoefficient (centeredCirculant S) m) ≤ Real.exp (27 / 4) :=
  (sum_le_of_scaled_hasSum (pairingRookCoefficient_nonneg hp hS)
    (hasSum_scaled_pairingRookCoefficient hp hS hgap) s).trans
    (scaled_pairing_tsum_le hp hS hdense hgap)

/-- The quadratically weighted pairing rook coefficients have a uniform finite sum bound. -/
theorem sum_sq_mul_pairingRookCoefficient_le (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hdense : (p : ℝ) ≤ 3 * S.card)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) (s : Finset ℕ) :
    (∑ m ∈ s, (m : ℝ) ^ 2 * pairingRookCoefficient (centeredCirculant S) m) ≤
      16 * Real.exp (27 / 4) :=
  (sum_sq_mul_le_of_scaled_hasSum (pairingRookCoefficient_nonneg hp hS)
    (hasSum_scaled_pairingRookCoefficient hp hS hgap) s).trans
    (mul_le_mul_of_nonneg_left (scaled_pairing_tsum_le hp hS hdense hgap) (by norm_num))

/-- Exponential tail bound for the circulant pairing rook series above any cutoff `L`. -/
theorem abs_tsum_pairingRookCoefficient_tail_le (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hdense : (p : ℝ) ≤ 3 * S.card)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) (L : ℕ) :
    |∑' m : ℕ, pairingRookCoefficient (centeredCirculant S) (m + (L + 1))| ≤
      (2 / 3 : ℝ) ^ (L + 1) * Real.exp (27 / 4) :=
  (abs_tsum_tail_le_of_scaled_hasSum (pairingRookCoefficient_nonneg hp hS)
    (hasSum_scaled_pairingRookCoefficient hp hS hgap) L).trans
    (mul_le_mul_of_nonneg_left (scaled_pairing_tsum_le hp hS hdense hgap) (by positivity))

end

end NemethSeberryShu
