import Conjectures.NemethSeberryShuAlternativePairing
import Conjectures.NemethSeberryShuRookCoefficients
import Conjectures.NemethSeberryShuRookInclusionExclusion

/-! Decomposition of derangement rook contractions into pure degree-two cycles and core pairs. -/

open Classical Finset
open scoped BigOperators Matrix

namespace NemethSeberryShu

noncomputable section

/-- The fixed-point-free involution flipping the two endpoints of each labeled edge. -/
def edgeFlip (ι : Type*) : Equiv.Perm (ι × Bool) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by rcases x with ⟨_, _ | _⟩ <;> rfl
  right_inv x := by rcases x with ⟨_, _ | _⟩ <;> rfl

theorem edgeFlip_involutive (ι : Type*) : Function.Involutive (edgeFlip ι) := fun x => by
  rcases x with ⟨_, _ | _⟩ <;> rfl

theorem edgeFlip_ne_self {ι : Type*} (x : ι × Bool) : edgeFlip ι x ≠ x := by
  rcases x with ⟨_, _ | _⟩ <;> simp [edgeFlip]

private def degTwoFun {ι : Type*} (σ : Equiv.Perm ι) (t : ι) : ι :=
  if σ (σ t) = t then σ t else t

private theorem degTwoFun_involutive {ι : Type*} (σ : Equiv.Perm ι) :
    Function.Involutive (degTwoFun σ) := by
  intro t
  unfold degTwoFun
  by_cases h : σ (σ t) = t
  · have h' : σ (σ (σ t)) = σ t := congrArg σ h
    rw [ite_eq_left h, ite_eq_left h', h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Restriction of a permutation to its transpositions, fixing cycles of length at least three. -/
def degTwoPerm {ι : Type*} (σ : Equiv.Perm ι) : Equiv.Perm ι where
  toFun := degTwoFun σ
  invFun := degTwoFun σ
  left_inv := degTwoFun_involutive σ
  right_inv := degTwoFun_involutive σ

@[simp]
theorem degTwoPerm_apply {ι : Type*} (σ : Equiv.Perm ι) (t : ι) :
    degTwoPerm σ t = if σ (σ t) = t then σ t else t := rfl

theorem degTwoPerm_involutive {ι : Type*} (σ : Equiv.Perm ι) :
    Function.Involutive (degTwoPerm σ) :=
  degTwoFun_involutive σ

theorem degTwoPerm_eq_self_iff {ι : Type*} {σ : Equiv.Perm ι} (hσ : ∀ t, σ t ≠ t) (t : ι) :
    degTwoPerm σ t = t ↔ σ (σ t) ≠ t := by
  rw [degTwoPerm_apply]
  by_cases h : σ (σ t) = t
  · rw [ite_eq_left h]
    exact ⟨fun hc => (hσ t hc).elim, fun hc => (hc h).elim⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ => h, fun _ => rfl⟩

private theorem degTwoPerm_inv {ι : Type*} (σ : Equiv.Perm ι) :
    degTwoPerm σ⁻¹ = degTwoPerm σ := by
  apply Equiv.ext
  intro t
  simp only [degTwoPerm_apply]
  have heq : (σ⁻¹ (σ⁻¹ t) = t) ↔ (σ (σ t) = t) := by
    constructor
    · intro h
      have h' := congrArg (fun u => σ (σ u)) h
      simpa using h'.symm
    · intro h
      have h' := congrArg (fun u => σ⁻¹ (σ⁻¹ u)) h
      simpa using h'.symm
  by_cases h : σ (σ t) = t
  · rw [ite_eq_left (heq.mpr h), ite_eq_left h]
    nth_rw 1 [← h]
    exact σ.symm_apply_apply (σ t)
  · rw [ite_eq_right (mt heq.mp h), ite_eq_right h]

/-- The involution gluing half-edges across degree-two cycles on both sides. -/
def degTwoGlue {ι : Type*} (σ τ : Equiv.Perm ι) : Equiv.Perm (ι × Bool) where
  toFun x := if x.2 then (degTwoPerm τ x.1, true) else (degTwoPerm σ x.1, false)
  invFun x := if x.2 then (degTwoPerm τ x.1, true) else (degTwoPerm σ x.1, false)
  left_inv x := by
    rcases x with ⟨t, _ | _⟩ <;> exact Prod.ext (degTwoPerm_involutive _ t) rfl
  right_inv x := by
    rcases x with ⟨t, _ | _⟩ <;> exact Prod.ext (degTwoPerm_involutive _ t) rfl

theorem degTwoGlue_involutive {ι : Type*} (σ τ : Equiv.Perm ι) :
    Function.Involutive (degTwoGlue σ τ) := fun x => by
  rcases x with ⟨t, _ | _⟩ <;> exact Prod.ext (degTwoPerm_involutive _ t) rfl

/-- Half-edges incident to cycles of length at least three (fixed points of `degTwoGlue`). -/
def isHighEnd {ι : Type*} (σ τ : Equiv.Perm ι) (x : ι × Bool) : Prop :=
  degTwoGlue σ τ x = x

theorem isHighEnd_false_iff {ι : Type*} {σ τ : Equiv.Perm ι} (hσ : ∀ t, σ t ≠ t) (t : ι) :
    isHighEnd σ τ (t, false) ↔ σ (σ t) ≠ t := by
  change (degTwoPerm σ t, false) = (t, false) ↔ σ (σ t) ≠ t
  rw [Prod.mk.injEq, and_iff_left rfl, degTwoPerm_eq_self_iff hσ]

theorem isHighEnd_true_iff {ι : Type*} {σ τ : Equiv.Perm ι} (hτ : ∀ t, τ t ≠ t) (t : ι) :
    isHighEnd σ τ (t, true) ↔ τ (τ t) ≠ t := by
  change (degTwoPerm τ t, true) = (t, true) ↔ τ (τ t) ≠ t
  rw [Prod.mk.injEq, and_iff_left rfl, degTwoPerm_eq_self_iff hτ]

/-- Alternating walk along edges and degree-two vertices on half-edges. -/
def pathWalk {ι : Type*} (σ τ : Equiv.Perm ι) : Equiv.Perm (ι × Bool) :=
  degTwoGlue σ τ * edgeFlip ι

theorem degTwoGlue_semiconj_pathWalk {ι : Type*} (σ τ : Equiv.Perm ι) :
    SemiconjBy (degTwoGlue σ τ) (pathWalk σ τ) (pathWalk σ τ)⁻¹ := by
  change degTwoGlue σ τ * pathWalk σ τ = (pathWalk σ τ)⁻¹ * degTwoGlue σ τ
  apply Equiv.ext
  intro x
  unfold pathWalk
  rw [mul_inv_rev]
  have hg : (degTwoGlue σ τ)⁻¹ = degTwoGlue σ τ := Equiv.ext fun _ => rfl
  have he : (edgeFlip ι)⁻¹ = edgeFlip ι := Equiv.ext fun _ => rfl
  rw [hg, he]
  simp only [Equiv.Perm.mul_apply]
  rw [degTwoGlue_involutive, degTwoGlue_involutive]

theorem degTwoGlue_pathWalk_zpow {ι : Type*} (σ τ : Equiv.Perm ι) (n : ℤ) (x : ι × Bool) :
    degTwoGlue σ τ (((pathWalk σ τ) ^ n) x) = ((pathWalk σ τ) ^ (-n)) (degTwoGlue σ τ x) := by
  have h := (degTwoGlue_semiconj_pathWalk σ τ).zpow_right n
  have heq := Equiv.congr_fun h x
  simpa only [Equiv.Perm.mul_apply, inv_zpow, zpow_neg] using heq

/-- An edge belongs to the core if its walk component meets a vertex of degree at least three. -/
def isCoreEdge {ι : Type*} (σ τ : Equiv.Perm ι) (t : ι) : Prop :=
  ∃ x : ι × Bool, isHighEnd σ τ x ∧ (pathWalk σ τ).SameCycle (t, false) x

private theorem sameCycle_flip_of_high {ι : Type*} (σ τ : Equiv.Perm ι) {x : ι × Bool}
    (hx : isHighEnd σ τ x) (y : ι × Bool)
    (hy : (pathWalk σ τ).SameCycle y x) :
    (pathWalk σ τ).SameCycle (edgeFlip ι y) x := by
  obtain ⟨n, hn⟩ := hy.symm
  refine Equiv.Perm.SameCycle.symm ⟨-(1 + n), ?_⟩
  have hflip : edgeFlip ι y = degTwoGlue σ τ (pathWalk σ τ y) := by
    change edgeFlip ι y = degTwoGlue σ τ (degTwoGlue σ τ (edgeFlip ι y))
    rw [degTwoGlue_involutive]
  have hstep : pathWalk σ τ (((pathWalk σ τ) ^ n) x) = ((pathWalk σ τ) ^ (1 + n)) x := by
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
  rw [hflip, ← hn, hstep, degTwoGlue_pathWalk_zpow, hx]

theorem sameCycle_true_iff_false_of_high {ι : Type*} (σ τ : Equiv.Perm ι) {x : ι × Bool}
    (hx : isHighEnd σ τ x) (t : ι) :
    (pathWalk σ τ).SameCycle (t, true) x ↔ (pathWalk σ τ).SameCycle (t, false) x :=
  ⟨fun h => sameCycle_flip_of_high σ τ hx (t, true) h,
   fun h => sameCycle_flip_of_high σ τ hx (t, false) h⟩

private theorem isCoreEdge_apply_left_imp {ι : Type*} (σ τ : Equiv.Perm ι) {t : ι} :
    isCoreEdge σ τ t → isCoreEdge σ τ (σ t) := by
  rintro ⟨x, hx, hsc⟩
  by_cases h2 : σ (σ t) = t
  · obtain ⟨n, hn⟩ := hsc.symm
    refine ⟨x, hx, Equiv.Perm.SameCycle.symm ⟨-n, ?_⟩⟩
    have hglue : (σ t, false) = degTwoGlue σ τ (t, false) := by
      change (σ t, false) = (degTwoPerm σ t, false)
      rw [degTwoPerm_apply, ite_eq_left h2]
    rw [hglue, ← hn, degTwoGlue_pathWalk_zpow, hx]
  · have h2' : σ (σ (σ t)) ≠ σ t := fun hc => h2 (σ.injective hc)
    have hhigh : isHighEnd σ τ (σ t, false) := by
      change (degTwoPerm σ (σ t), false) = (σ t, false)
      rw [degTwoPerm_apply, ite_eq_right h2']
    exact ⟨(σ t, false), hhigh, Equiv.Perm.SameCycle.rfl⟩

private theorem isCoreEdge_apply_right_imp {ι : Type*} (σ τ : Equiv.Perm ι) {t : ι} :
    isCoreEdge σ τ t → isCoreEdge σ τ (τ t) := by
  rintro ⟨x, hx, hsc⟩
  have htrue := (sameCycle_true_iff_false_of_high σ τ hx t).mpr hsc
  by_cases h2 : τ (τ t) = t
  · obtain ⟨n, hn⟩ := htrue.symm
    refine ⟨x, hx, (sameCycle_true_iff_false_of_high σ τ hx (τ t)).mp ?_⟩
    refine Equiv.Perm.SameCycle.symm ⟨-n, ?_⟩
    have hglue : (τ t, true) = degTwoGlue σ τ (t, true) := by
      change (τ t, true) = (degTwoPerm τ t, true)
      rw [degTwoPerm_apply, ite_eq_left h2]
    rw [hglue, ← hn, degTwoGlue_pathWalk_zpow, hx]
  · have h2' : τ (τ (τ t)) ≠ τ t := fun hc => h2 (τ.injective hc)
    have hhigh : isHighEnd σ τ (τ t, true) := by
      change (degTwoPerm τ (τ t), true) = (τ t, true)
      rw [degTwoPerm_apply, ite_eq_right h2']
    exact ⟨(τ t, true), hhigh,
      (sameCycle_true_iff_false_of_high σ τ hhigh (τ t)).mp Equiv.Perm.SameCycle.rfl⟩

theorem isCoreEdge_apply_left {ι : Type*} (σ τ : Equiv.Perm ι) (t : ι) :
    isCoreEdge σ τ (σ t) ↔ isCoreEdge σ τ t := by
  have hg : degTwoGlue σ⁻¹ τ = degTwoGlue σ τ := by
    apply Equiv.ext
    rintro ⟨u, _ | _⟩ <;> simp [degTwoGlue, degTwoPerm_inv]
  have hinv : isCoreEdge σ⁻¹ τ = isCoreEdge σ τ := by
    funext u
    unfold isCoreEdge isHighEnd pathWalk
    rw [hg]
  refine ⟨fun h => ?_, isCoreEdge_apply_left_imp σ τ⟩
  have h' := isCoreEdge_apply_left_imp σ⁻¹ τ (t := σ t) (by rwa [hinv])
  rw [hinv] at h'
  simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h'

theorem isCoreEdge_apply_right {ι : Type*} (σ τ : Equiv.Perm ι) (t : ι) :
    isCoreEdge σ τ (τ t) ↔ isCoreEdge σ τ t := by
  have hg : degTwoGlue σ τ⁻¹ = degTwoGlue σ τ := by
    apply Equiv.ext
    rintro ⟨u, _ | _⟩ <;> simp [degTwoGlue, degTwoPerm_inv]
  have hinv : isCoreEdge σ τ⁻¹ = isCoreEdge σ τ := by
    funext u
    unfold isCoreEdge isHighEnd pathWalk
    rw [hg]
  refine ⟨fun h => ?_, isCoreEdge_apply_right_imp σ τ⟩
  have h' := isCoreEdge_apply_right_imp σ τ⁻¹ (t := τ t) (by rwa [hinv])
  rw [hinv] at h'
  simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h'

private theorem permCongr_zpow {α β : Type*} (f : α ≃ β) (g : Equiv.Perm α) :
    ∀ (n : ℤ) (x : α), ((f.permCongr g) ^ n) (f x) = f ((g ^ n) x) := by
  intro n
  induction n using Int.induction_on with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have h1 : (f.permCongr g) (f x) = f (g x) := by simp [Equiv.permCongr_apply]
    rw [h1, ih (g x)]
  | pred k ih =>
    intro x
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have h1 : (f.permCongr g)⁻¹ (f x) = f (g⁻¹ x) := by
      apply (f.permCongr g).injective
      simp [Equiv.permCongr_apply]
    rw [h1, ih (g⁻¹ x)]

private theorem isCoreEdge_permCongr {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (σ τ : Equiv.Perm ι₁) (a : ι₁) :
    isCoreEdge (e.permCongr σ) (e.permCongr τ) (e a) ↔ isCoreEdge σ τ a := by
  let eb : ι₁ × Bool ≃ ι₂ × Bool := e.prodCongr (Equiv.refl Bool)
  have hglue : degTwoGlue (e.permCongr σ) (e.permCongr τ) = eb.permCongr (degTwoGlue σ τ) := by
    apply Equiv.ext
    rintro ⟨y, _ | _⟩ <;> obtain ⟨u, rfl⟩ := e.surjective y <;>
      simp [degTwoGlue, eb, Equiv.permCongr_apply] <;> split_ifs <;> rfl
  have hflip : edgeFlip ι₂ = eb.permCongr (edgeFlip ι₁) := by
    apply Equiv.ext
    rintro ⟨_, _ | _⟩ <;> simp [eb, edgeFlip, Equiv.permCongr_apply]
  have hwalk : pathWalk (e.permCongr σ) (e.permCongr τ) = eb.permCongr (pathWalk σ τ) := by
    apply Equiv.ext
    intro z
    unfold pathWalk
    rw [Equiv.Perm.mul_apply, hglue, hflip]
    simp [Equiv.permCongr_apply]
  have hhigh (x : ι₁ × Bool) :
      isHighEnd (e.permCongr σ) (e.permCongr τ) (eb x) ↔ isHighEnd σ τ x := by
    unfold isHighEnd
    rw [hglue, Equiv.permCongr_apply, eb.symm_apply_apply, eb.injective.eq_iff]
  have hsc (x y : ι₁ × Bool) :
      (pathWalk (e.permCongr σ) (e.permCongr τ)).SameCycle (eb x) (eb y) ↔
        (pathWalk σ τ).SameCycle x y := by
    rw [hwalk]
    constructor
    · rintro ⟨n, hn⟩
      rw [permCongr_zpow] at hn
      exact ⟨n, eb.injective hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [permCongr_zpow, hn]⟩
  unfold isCoreEdge
  constructor
  · rintro ⟨y, hy, hcy⟩
    obtain ⟨x, rfl⟩ := eb.surjective y
    exact ⟨x, (hhigh x).mp hy, (hsc (a, false) x).mp hcy⟩
  · rintro ⟨x, hx, hcx⟩
    exact ⟨eb x, (hhigh x).mpr hx, (hsc (a, false) x).mpr hcx⟩

private theorem sumCongr_zpow_inl {α β : Type*} (g₁ : Equiv.Perm α) (g₂ : Equiv.Perm β) :
    ∀ (n : ℤ) (x : α), ((g₁.sumCongr g₂) ^ n) (Sum.inl x) = Sum.inl ((g₁ ^ n) x) := by
  intro n
  induction n using Int.induction_on with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact ih (g₁ x)
  | pred k ih =>
    intro x
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact ih (g₁⁻¹ x)

private theorem sumCongr_zpow_inr {α β : Type*} (g₁ : Equiv.Perm α) (g₂ : Equiv.Perm β) :
    ∀ (n : ℤ) (y : β), ((g₁.sumCongr g₂) ^ n) (Sum.inr y) = Sum.inr ((g₂ ^ n) y) := by
  intro n
  induction n using Int.induction_on with
  | zero => intro y; rfl
  | succ k ih =>
    intro y
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact ih (g₂ y)
  | pred k ih =>
    intro y
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact ih (g₂⁻¹ y)

private def sumProdBoolEquiv (ι₁ ι₂ : Type*) :
    (ι₁ × Bool) ⊕ (ι₂ × Bool) ≃ (ι₁ ⊕ ι₂) × Bool where
  toFun
    | Sum.inl (a, b) => (Sum.inl a, b)
    | Sum.inr (c, b) => (Sum.inr c, b)
  invFun
    | (Sum.inl a, b) => Sum.inl (a, b)
    | (Sum.inr c, b) => Sum.inr (c, b)
  left_inv
    | Sum.inl (_, _) => rfl
    | Sum.inr (_, _) => rfl
  right_inv
    | (Sum.inl _, _) => rfl
    | (Sum.inr _, _) => rfl

private theorem pathWalk_sumCongr {ι₁ ι₂ : Type*}
    (σ₁ τ₁ : Equiv.Perm ι₁) (σ₂ τ₂ : Equiv.Perm ι₂) :
    pathWalk (σ₁.sumCongr σ₂) (τ₁.sumCongr τ₂) =
      (sumProdBoolEquiv ι₁ ι₂).permCongr ((pathWalk σ₁ τ₁).sumCongr (pathWalk σ₂ τ₂)) := by
  have hd₁ (π₁ : Equiv.Perm ι₁) (π₂ : Equiv.Perm ι₂) (a : ι₁) :
      degTwoPerm (π₁.sumCongr π₂) (Sum.inl a) = Sum.inl (degTwoPerm π₁ a) := by
    simp only [degTwoPerm_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq]
    by_cases h : π₁ (π₁ a) = a <;> simp [h]
  have hd₂ (π₁ : Equiv.Perm ι₁) (π₂ : Equiv.Perm ι₂) (c : ι₂) :
      degTwoPerm (π₁.sumCongr π₂) (Sum.inr c) = Sum.inr (degTwoPerm π₂ c) := by
    simp only [degTwoPerm_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq]
    by_cases h : π₂ (π₂ c) = c <;> simp [h]
  apply Equiv.ext
  rintro ⟨a | c, _ | _⟩
  · change (degTwoPerm (τ₁.sumCongr τ₂) (Sum.inl a), true) = _
    rw [hd₁ τ₁ τ₂ a]; rfl
  · change (degTwoPerm (σ₁.sumCongr σ₂) (Sum.inl a), false) = _
    rw [hd₁ σ₁ σ₂ a]; rfl
  · change (degTwoPerm (τ₁.sumCongr τ₂) (Sum.inr c), true) = _
    rw [hd₂ τ₁ τ₂ c]; rfl
  · change (degTwoPerm (σ₁.sumCongr σ₂) (Sum.inr c), false) = _
    rw [hd₂ σ₁ σ₂ c]; rfl

private theorem isHighEnd_sumCongr_inl {ι₁ ι₂ : Type*}
    (σ₁ τ₁ : Equiv.Perm ι₁) (σ₂ τ₂ : Equiv.Perm ι₂) (x : ι₁ × Bool) :
    isHighEnd (σ₁.sumCongr σ₂) (τ₁.sumCongr τ₂) (sumProdBoolEquiv ι₁ ι₂ (Sum.inl x)) ↔
      isHighEnd σ₁ τ₁ x := by
  rcases x with ⟨a, _ | _⟩
  · change (degTwoPerm (σ₁.sumCongr σ₂) (Sum.inl a), false) = (Sum.inl a, false) ↔
      (degTwoPerm σ₁ a, false) = (a, false)
    simp only [degTwoPerm_apply, Equiv.sumCongr_apply, Sum.map_inl, Prod.mk.injEq,
      Sum.inl.injEq, and_true]
    by_cases h : σ₁ (σ₁ a) = a <;> simp [h]
  · change (degTwoPerm (τ₁.sumCongr τ₂) (Sum.inl a), true) = (Sum.inl a, true) ↔
      (degTwoPerm τ₁ a, true) = (a, true)
    simp only [degTwoPerm_apply, Equiv.sumCongr_apply, Sum.map_inl, Prod.mk.injEq,
      Sum.inl.injEq, and_true]
    by_cases h : τ₁ (τ₁ a) = a <;> simp [h]

private theorem isHighEnd_sumCongr_inr {ι₁ ι₂ : Type*}
    (σ₁ τ₁ : Equiv.Perm ι₁) (σ₂ τ₂ : Equiv.Perm ι₂) (y : ι₂ × Bool) :
    isHighEnd (σ₁.sumCongr σ₂) (τ₁.sumCongr τ₂) (sumProdBoolEquiv ι₁ ι₂ (Sum.inr y)) ↔
      isHighEnd σ₂ τ₂ y := by
  rcases y with ⟨c, _ | _⟩
  · change (degTwoPerm (σ₁.sumCongr σ₂) (Sum.inr c), false) = (Sum.inr c, false) ↔
      (degTwoPerm σ₂ c, false) = (c, false)
    simp only [degTwoPerm_apply, Equiv.sumCongr_apply, Sum.map_inr, Prod.mk.injEq,
      Sum.inr.injEq, and_true]
    by_cases h : σ₂ (σ₂ c) = c <;> simp [h]
  · change (degTwoPerm (τ₁.sumCongr τ₂) (Sum.inr c), true) = (Sum.inr c, true) ↔
      (degTwoPerm τ₂ c, true) = (c, true)
    simp only [degTwoPerm_apply, Equiv.sumCongr_apply, Sum.map_inr, Prod.mk.injEq,
      Sum.inr.injEq, and_true]
    by_cases h : τ₂ (τ₂ c) = c <;> simp [h]

private theorem isCoreEdge_sumCongr_inl {ι₁ ι₂ : Type*}
    (σ₁ τ₁ : Equiv.Perm ι₁) (σ₂ τ₂ : Equiv.Perm ι₂) (a : ι₁) :
    isCoreEdge (σ₁.sumCongr σ₂) (τ₁.sumCongr τ₂) (Sum.inl a) ↔ isCoreEdge σ₁ τ₁ a := by
  let es := sumProdBoolEquiv ι₁ ι₂
  unfold isCoreEdge
  constructor
  · rintro ⟨w, hw, n, hn⟩
    obtain ⟨z, rfl⟩ := es.surjective w
    have hw_step : ((pathWalk (σ₁.sumCongr σ₂) (τ₁.sumCongr τ₂)) ^ n) (es (Sum.inl (a, false))) =
        es (Sum.inl (((pathWalk σ₁ τ₁) ^ n) (a, false))) := by
      rw [pathWalk_sumCongr, permCongr_zpow, sumCongr_zpow_inl]
    change ((pathWalk (σ₁.sumCongr σ₂) (τ₁.sumCongr τ₂)) ^ n) (es (Sum.inl (a, false))) = es z at hn
    rw [hw_step] at hn
    have hzeq := es.injective hn
    rcases z with x | y
    · rw [Sum.inl.injEq] at hzeq
      exact ⟨x, (isHighEnd_sumCongr_inl σ₁ τ₁ σ₂ τ₂ x).mp hw, ⟨n, hzeq⟩⟩
    · exact nomatch hzeq
  · rintro ⟨x, hx, n, hn⟩
    refine ⟨es (Sum.inl x), (isHighEnd_sumCongr_inl σ₁ τ₁ σ₂ τ₂ x).mpr hx, ⟨n, ?_⟩⟩
    change ((pathWalk (σ₁.sumCongr σ₂) (τ₁.sumCongr τ₂)) ^ n) (es (Sum.inl (a, false))) =
      es (Sum.inl x)
    rw [pathWalk_sumCongr, permCongr_zpow, sumCongr_zpow_inl, hn]

private theorem isCoreEdge_sumCongr_inr {ι₁ ι₂ : Type*}
    (σ₁ τ₁ : Equiv.Perm ι₁) (σ₂ τ₂ : Equiv.Perm ι₂) (c : ι₂) :
    isCoreEdge (σ₁.sumCongr σ₂) (τ₁.sumCongr τ₂) (Sum.inr c) ↔ isCoreEdge σ₂ τ₂ c := by
  let es := sumProdBoolEquiv ι₁ ι₂
  unfold isCoreEdge
  constructor
  · rintro ⟨w, hw, n, hn⟩
    obtain ⟨z, rfl⟩ := es.surjective w
    have hw_step : ((pathWalk (σ₁.sumCongr σ₂) (τ₁.sumCongr τ₂)) ^ n) (es (Sum.inr (c, false))) =
        es (Sum.inr (((pathWalk σ₂ τ₂) ^ n) (c, false))) := by
      rw [pathWalk_sumCongr, permCongr_zpow, sumCongr_zpow_inr]
    change ((pathWalk (σ₁.sumCongr σ₂) (τ₁.sumCongr τ₂)) ^ n) (es (Sum.inr (c, false))) = es z at hn
    rw [hw_step] at hn
    have hzeq := es.injective hn
    rcases z with x | y
    · exact nomatch hzeq
    · rw [Sum.inr.injEq] at hzeq
      exact ⟨y, (isHighEnd_sumCongr_inr σ₁ τ₁ σ₂ τ₂ y).mp hw, ⟨n, hzeq⟩⟩
  · rintro ⟨y, hy, n, hn⟩
    refine ⟨es (Sum.inr y), (isHighEnd_sumCongr_inr σ₁ τ₁ σ₂ τ₂ y).mpr hy, ⟨n, ?_⟩⟩
    change ((pathWalk (σ₁.sumCongr σ₂) (τ₁.sumCongr τ₂)) ^ n) (es (Sum.inr (c, false))) =
      es (Sum.inr y)
    rw [pathWalk_sumCongr, permCongr_zpow, sumCongr_zpow_inr, hn]

private theorem not_isCoreEdge_forall_iff_involutive {ι : Type*}
    {σ τ : Equiv.Perm ι} (hσ : ∀ t, σ t ≠ t) (hτ : ∀ t, τ t ≠ t) :
    (∀ t, ¬ isCoreEdge σ τ t) ↔ Function.Involutive σ ∧ Function.Involutive τ := by
  constructor
  · intro h
    refine ⟨fun t => ?_, fun t => ?_⟩
    · by_contra hne
      have hhigh := (isHighEnd_false_iff (τ := τ) hσ t).mpr hne
      exact h t ⟨(t, false), hhigh, Equiv.Perm.SameCycle.rfl⟩
    · by_contra hne
      have hhigh := (isHighEnd_true_iff (σ := σ) hτ t).mpr hne
      exact h t ⟨(t, true), hhigh,
        (sameCycle_true_iff_false_of_high σ τ hhigh t).mp Equiv.Perm.SameCycle.rfl⟩
  · rintro ⟨hσ2, hτ2⟩ t ⟨⟨u, b⟩, hhigh, _⟩
    cases b
    · exact ((isHighEnd_false_iff (τ := τ) hσ u).mp hhigh) (hσ2 u)
    · exact ((isHighEnd_true_iff (σ := σ) hτ u).mp hhigh) (hτ2 u)

/-- Pairs of derangements on `Fin k` in which every component meets a vertex of degree `≥ 3`. -/
def CoreDerangementPairs (k : ℕ) : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :=
  univ.filter fun p => (∀ t, p.1 t ≠ t) ∧ (∀ t, p.2 t ≠ t) ∧ ∀ t, isCoreEdge p.1 p.2 t

/-- Absolute core rook contribution of size `k`, normalized by `k!`. -/
def coreRookBound {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ) (k : ℕ) : ℝ :=
  (∑ p ∈ CoreDerangementPairs k, |rookContraction B p.1 p.2|) / (k.factorial : ℝ)

theorem coreRookBound_nonneg {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ) (k : ℕ) :
    0 ≤ coreRookBound B k := by
  unfold coreRookBound
  positivity

/-- Signed contraction sum over labeled derangement pairs whose components meet a high vertex. -/
def signedCoreRook {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ) (k : ℕ) : ℝ :=
  (∑ p ∈ CoreDerangementPairs k,
    realPermSign p.1 * realPermSign p.2 * rookContraction B p.1 p.2) / (k.factorial : ℝ)

private theorem abs_signedCoreRook_le {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ) (k : ℕ) :
    |signedCoreRook B k| ≤ coreRookBound B k := by
  unfold signedCoreRook coreRookBound
  have hfac : 0 < (k.factorial : ℝ) := by positivity
  rw [abs_div, abs_of_pos hfac]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) hfac.le
  apply sum_le_sum
  intro p _
  have hs1 : |realPermSign p.1| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p.1) with h | h <;> simp [realPermSign, h]
  have hs2 : |realPermSign p.2| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p.2) with h | h <;> simp [realPermSign, h]
  rw [abs_mul, abs_mul, hs1, hs2, one_mul, one_mul]

private def prodFunEquiv {α ι₁ ι₂ ι : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) :
    ((ι₁ → α) × (ι₂ → α)) ≃ (ι → α) where
  toFun x t := match e.symm t with
    | Sum.inl a => x.1 a
    | Sum.inr c => x.2 c
  invFun f := (fun a => f (e (Sum.inl a)), fun c => f (e (Sum.inr c)))
  left_inv x := by
    apply Prod.ext
    · funext a; simp
    · funext c; simp
  right_inv f := by
    funext t
    obtain ⟨a | c, rfl⟩ := e.surjective t <;> simp

private theorem rookContraction_permCongr_sumCongr {α ι₁ ι₂ ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι] [DecidableEq ι]
    (B : Matrix α α ℝ) (e : ι₁ ⊕ ι₂ ≃ ι)
    (σ₁ τ₁ : Equiv.Perm ι₁) (σ₂ τ₂ : Equiv.Perm ι₂) :
    rookContraction B (e.permCongr (σ₁.sumCongr σ₂)) (e.permCongr (τ₁.sumCongr τ₂)) =
      rookContraction B σ₁ τ₁ * rookContraction B σ₂ τ₂ := by
  let ef := prodFunEquiv (α := α) e
  have hef_inl (x : (ι₁ → α) × (ι₂ → α)) (a : ι₁) : ef x (e (Sum.inl a)) = x.1 a := by
    simp [ef, prodFunEquiv]
  have hef_inr (x : (ι₁ → α) × (ι₂ → α)) (c : ι₂) : ef x (e (Sum.inr c)) = x.2 c := by
    simp [ef, prodFunEquiv]
  have hconst (g₁ : Equiv.Perm ι₁) (g₂ : Equiv.Perm ι₂) (x : (ι₁ → α) × (ι₂ → α)) :
      (∀ t : ι, ef x ((e.permCongr (g₁.sumCongr g₂)) t) = ef x t) ↔
        (∀ a : ι₁, x.1 (g₁ a) = x.1 a) ∧ (∀ c : ι₂, x.2 (g₂ c) = x.2 c) := by
    constructor
    · intro h
      refine ⟨fun a => ?_, fun c => ?_⟩
      · have ha := h (e (Sum.inl a))
        simpa [Equiv.permCongr_apply, hef_inl] using ha
      · have hc := h (e (Sum.inr c))
        simpa [Equiv.permCongr_apply, hef_inr] using hc
    · rintro ⟨h1, h2⟩ t
      obtain ⟨a | c, rfl⟩ := e.surjective t
      · simpa [Equiv.permCongr_apply, hef_inl] using h1 a
      · simpa [Equiv.permCongr_apply, hef_inr] using h2 c
  have hprod (x y : (ι₁ → α) × (ι₂ → α)) :
      (∏ t : ι, B (ef x t) (ef y t)) =
        (∏ a : ι₁, B (x.1 a) (y.1 a)) * (∏ c : ι₂, B (x.2 c) (y.2 c)) := by
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    congr 1
    · apply prod_congr rfl; intro a _; rw [hef_inl, hef_inl]
    · apply prod_congr rfl; intro c _; rw [hef_inr, hef_inr]
  let termL (x₁ y₁ : ι₁ → α) : ℝ :=
    if (∀ a, x₁ (σ₁ a) = x₁ a) ∧ (∀ a, y₁ (τ₁ a) = y₁ a) then ∏ a, B (x₁ a) (y₁ a) else 0
  let termR (x₂ y₂ : ι₂ → α) : ℝ :=
    if (∀ c, x₂ (σ₂ c) = x₂ c) ∧ (∀ c, y₂ (τ₂ c) = y₂ c) then ∏ c, B (x₂ c) (y₂ c) else 0
  unfold rookContraction
  rw [← ef.sum_comp]
  have hinner (x : (ι₁ → α) × (ι₂ → α)) :
      (∑ y : ι → α,
        if (∀ t, ef x ((e.permCongr (σ₁.sumCongr σ₂)) t) = ef x t) ∧
           (∀ t, y ((e.permCongr (τ₁.sumCongr τ₂)) t) = y t) then
          ∏ t, B (ef x t) (y t) else 0) =
      ∑ y : (ι₁ → α) × (ι₂ → α), termL x.1 y.1 * termR x.2 y.2 := by
    rw [← ef.sum_comp]
    apply sum_congr rfl
    intro y _
    have hx_iff := hconst σ₁ σ₂ x
    have hy_iff := hconst τ₁ τ₂ y
    by_cases hxy : (∀ t, ef x ((e.permCongr (σ₁.sumCongr σ₂)) t) = ef x t) ∧
        (∀ t, ef y ((e.permCongr (τ₁.sumCongr τ₂)) t) = ef y t)
    · rw [ite_eq_left hxy, hprod x y]
      obtain ⟨hx1, hx2⟩ := hx_iff.mp hxy.1
      obtain ⟨hy1, hy2⟩ := hy_iff.mp hxy.2
      dsimp only [termL, termR]
      rw [ite_eq_left ⟨hx1, hy1⟩, ite_eq_left ⟨hx2, hy2⟩]
    · rw [ite_eq_right hxy]
      have hnot : ¬ (((∀ a, x.1 (σ₁ a) = x.1 a) ∧ (∀ a, y.1 (τ₁ a) = y.1 a)) ∧
          ((∀ c, x.2 (σ₂ c) = x.2 c) ∧ (∀ c, y.2 (τ₂ c) = y.2 c))) := by
        rintro ⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩
        exact hxy ⟨hx_iff.mpr ⟨hx1, hx2⟩, hy_iff.mpr ⟨hy1, hy2⟩⟩
      dsimp only [termL, termR]
      by_cases hL : (∀ a, x.1 (σ₁ a) = x.1 a) ∧ (∀ a, y.1 (τ₁ a) = y.1 a)
      · have hR : ¬ ((∀ c, x.2 (σ₂ c) = x.2 c) ∧ (∀ c, y.2 (τ₂ c) = y.2 c)) :=
          fun hc => hnot ⟨hL, hc⟩
        rw [ite_eq_right hR, mul_zero]
      · rw [ite_eq_right hL, zero_mul]
  simp_rw [hinner, Fintype.sum_prod_type]
  change (∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, termL x₁ y₁ * termR x₂ y₂) =
    (∑ x₁, ∑ y₁, termL x₁ y₁) * (∑ x₂, ∑ y₂, termR x₂ y₂)
  rw [Finset.sum_mul_sum]
  apply sum_congr rfl
  intro x₁ _
  rw [sum_comm]
  exact (Finset.sum_mul_sum univ univ (termL x₁) (fun x₂ => ∑ y₂, termR x₂ y₂) |> fun _ => by
    simp_rw [← mul_sum]
    exact (Finset.sum_mul univ (fun y₁ => termL x₁ y₁) (∑ x₂, ∑ y₂, termR x₂ y₂)).symm)

private theorem realPermSign_permCongr_sumCongr {ι₁ ι₂ ι : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι] [DecidableEq ι]
    (e : ι₁ ⊕ ι₂ ≃ ι) (g₁ : Equiv.Perm ι₁) (g₂ : Equiv.Perm ι₂) :
    realPermSign (e.permCongr (g₁.sumCongr g₂)) = realPermSign g₁ * realPermSign g₂ := by
  unfold realPermSign
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Units.val_mul, Int.cast_mul]

private theorem rookPairing_sign_mul {n : ℕ} (σ τ : RookPairing (Fin n)) :
    realPermSign σ.1 * realPermSign τ.1 = 1 := by
  have hp (g : RookPairing (Fin n)) : g.1 ^ 2 = 1 :=
    Equiv.ext fun i => by simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using g.2.1 i
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hct (g : RookPairing (Fin n)) :
      g.1.cycleType = Multiset.replicate g.1.cycleType.card 2 :=
    Equiv.Perm.cycleType_of_pow_prime_eq_one (hp g)
  have hsum (g : RookPairing (Fin n)) : 2 * g.1.cycleType.card = n := by
    have hs : g.1.support = univ := by ext i; simp [g.2.2 i]
    calc
      2 * g.1.cycleType.card = (Multiset.replicate g.1.cycleType.card 2).sum := by
        simp [Nat.mul_comm]
      _ = #g.1.support := (hct g) ▸ Equiv.Perm.sum_cycleType g.1
      _ = n := by simp [hs]
  have hcard : σ.1.cycleType.card = τ.1.cycleType.card := by
    have h₁ := hsum σ
    have h₂ := hsum τ
    omega
  have hsign : σ.1.sign = τ.1.sign := by
    rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sign_of_cycleType, hct σ, hct τ, hcard]
  have heq : realPermSign σ.1 = realPermSign τ.1 := by unfold realPermSign; rw [hsign]
  rw [heq]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ.1) with h | h <;> simp [realPermSign, h]

private def sliceGlueEquiv {m : ℕ} (s : Finset (Fin m)) :
    ↥s ⊕ ↥(sᶜ) ≃ Fin m where
  toFun
    | Sum.inl u => u.1
    | Sum.inr v => v.1
  invFun t := if ht : t ∈ s then Sum.inl ⟨t, ht⟩ else Sum.inr ⟨t, mem_compl.mpr ht⟩
  left_inv := by
    rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · simp [ht]
    · simp [mem_compl.mp ht]
  right_inv t := by by_cases ht : t ∈ s <;> simp [ht]

private def glueSlicePair {m k : ℕ} (s : Finset (Fin m)) (hs : s.card = k)
    (c : ↥(CoreDerangementPairs k))
    (p₁ p₂ : RookPairing (Fin (m - k))) :
    Equiv.Perm (Fin m) × Equiv.Perm (Fin m) :=
  let eC : Fin k ≃ ↥s := (s.equivFinOfCardEq hs).symm
  let eP : Fin (m - k) ≃ ↥(sᶜ) :=
    ((sᶜ).equivFinOfCardEq (by rw [card_compl, Fintype.card_fin, hs])).symm
  let es := sliceGlueEquiv s
  (es.permCongr ((eC.permCongr c.1.1).sumCongr (eP.permCongr p₁.1)),
   es.permCongr ((eC.permCongr c.1.2).sumCongr (eP.permCongr p₂.1)))

private def DerangementPairsWithCore {m : ℕ} (s : Finset (Fin m)) :
    Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :=
  univ.filter fun q =>
    (∀ t, q.1 t ≠ t) ∧ (∀ t, q.2 t ≠ t) ∧ univ.filter (isCoreEdge q.1 q.2) = s

private theorem glueSlicePair_inl_fst {m k : ℕ} (s : Finset (Fin m)) (hs : s.card = k)
    (c : ↥(CoreDerangementPairs k)) (p₁ p₂ : RookPairing (Fin (m - k))) (a : Fin k) :
    (glueSlicePair s hs c p₁ p₂).1 (((s.equivFinOfCardEq hs).symm a).1) =
      (((s.equivFinOfCardEq hs).symm (c.1.1 a)).1) := by
  let eC : Fin k ≃ ↥s := (s.equivFinOfCardEq hs).symm
  let es := sliceGlueEquiv s
  change (glueSlicePair s hs c p₁ p₂).1 (es (Sum.inl (eC a))) = es (Sum.inl (eC (c.1.1 a)))
  simp [glueSlicePair, es, eC, Equiv.permCongr_apply]

private theorem glueSlicePair_inl_snd {m k : ℕ} (s : Finset (Fin m)) (hs : s.card = k)
    (c : ↥(CoreDerangementPairs k)) (p₁ p₂ : RookPairing (Fin (m - k))) (a : Fin k) :
    (glueSlicePair s hs c p₁ p₂).2 (((s.equivFinOfCardEq hs).symm a).1) =
      (((s.equivFinOfCardEq hs).symm (c.1.2 a)).1) := by
  let eC : Fin k ≃ ↥s := (s.equivFinOfCardEq hs).symm
  let es := sliceGlueEquiv s
  change (glueSlicePair s hs c p₁ p₂).2 (es (Sum.inl (eC a))) = es (Sum.inl (eC (c.1.2 a)))
  simp [glueSlicePair, es, eC, Equiv.permCongr_apply]

private theorem glueSlicePair_inr_fst {m k : ℕ} (s : Finset (Fin m)) (hs : s.card = k)
    (c : ↥(CoreDerangementPairs k)) (p₁ p₂ : RookPairing (Fin (m - k))) (b : Fin (m - k)) :
    let eP : Fin (m - k) ≃ ↥(sᶜ) :=
      ((sᶜ).equivFinOfCardEq (by rw [card_compl, Fintype.card_fin, hs])).symm
    (glueSlicePair s hs c p₁ p₂).1 (eP b).1 = (eP (p₁.1 b)).1 := by
  let eP : Fin (m - k) ≃ ↥(sᶜ) :=
    ((sᶜ).equivFinOfCardEq (by rw [card_compl, Fintype.card_fin, hs])).symm
  let es := sliceGlueEquiv s
  change (glueSlicePair s hs c p₁ p₂).1 (es (Sum.inr (eP b))) = es (Sum.inr (eP (p₁.1 b)))
  simp [glueSlicePair, es, eP, Equiv.permCongr_apply]

private theorem glueSlicePair_inr_snd {m k : ℕ} (s : Finset (Fin m)) (hs : s.card = k)
    (c : ↥(CoreDerangementPairs k)) (p₁ p₂ : RookPairing (Fin (m - k))) (b : Fin (m - k)) :
    let eP : Fin (m - k) ≃ ↥(sᶜ) :=
      ((sᶜ).equivFinOfCardEq (by rw [card_compl, Fintype.card_fin, hs])).symm
    (glueSlicePair s hs c p₁ p₂).2 (eP b).1 = (eP (p₂.1 b)).1 := by
  let eP : Fin (m - k) ≃ ↥(sᶜ) :=
    ((sᶜ).equivFinOfCardEq (by rw [card_compl, Fintype.card_fin, hs])).symm
  let es := sliceGlueEquiv s
  change (glueSlicePair s hs c p₁ p₂).2 (es (Sum.inr (eP b))) = es (Sum.inr (eP (p₂.1 b)))
  simp [glueSlicePair, es, eP, Equiv.permCongr_apply]

private def derangementSliceEquiv {m k : ℕ} (s : Finset (Fin m)) (hs : s.card = k) :
    (↥(CoreDerangementPairs k) × RookPairing (Fin (m - k)) × RookPairing (Fin (m - k))) ≃
      ↥(DerangementPairsWithCore s) := by
  let eC : Fin k ≃ ↥s := (s.equivFinOfCardEq hs).symm
  let eP : Fin (m - k) ≃ ↥(sᶜ) :=
    ((sᶜ).equivFinOfCardEq (by rw [card_compl, Fintype.card_fin, hs])).symm
  let es := sliceGlueEquiv s
  refine
    { toFun := fun x => ⟨glueSlicePair s hs x.1 x.2.1 x.2.2, ?_⟩
      invFun := fun q => ?_
      left_inv := ?_
      right_inv := ?_ }
  · rcases x with ⟨c, p₁, p₂⟩
    rcases (mem_filter.mp c.2).2 with ⟨hc1, hc2, hcore⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
    · intro t
      by_cases ht : t ∈ s
      · obtain ⟨a, ha⟩ := eC.surjective ⟨t, ht⟩
        have hval : t = (eC a).1 := (congrArg Subtype.val ha).symm
        rw [hval, glueSlicePair_inl_fst]
        intro hc
        exact hc1 a (eC.injective (Subtype.ext hc))
      · obtain ⟨b, hb⟩ := eP.surjective ⟨t, mem_compl.mpr ht⟩
        have hval : t = (eP b).1 := (congrArg Subtype.val hb).symm
        rw [hval, glueSlicePair_inr_fst]
        intro hc
        exact p₁.2.2 b (eP.injective (Subtype.ext hc))
    · intro t
      by_cases ht : t ∈ s
      · obtain ⟨a, ha⟩ := eC.surjective ⟨t, ht⟩
        have hval : t = (eC a).1 := (congrArg Subtype.val ha).symm
        rw [hval, glueSlicePair_inl_snd]
        intro hc
        exact hc2 a (eC.injective (Subtype.ext hc))
      · obtain ⟨b, hb⟩ := eP.surjective ⟨t, mem_compl.mpr ht⟩
        have hval : t = (eP b).1 := (congrArg Subtype.val hb).symm
        rw [hval, glueSlicePair_inr_snd]
        intro hc
        exact p₂.2.2 b (eP.injective (Subtype.ext hc))
    · ext t
      simp only [mem_filter, mem_univ, true_and]
      obtain ⟨u | v, rfl⟩ := es.surjective t
      · obtain ⟨a, rfl⟩ := eC.surjective u
        have hmem : es (Sum.inl (eC a)) ∈ s := (eC a).2
        have hcore' : isCoreEdge (glueSlicePair s hs c p₁ p₂).1 (glueSlicePair s hs c p₁ p₂).2
            (es (Sum.inl (eC a))) := by
          unfold glueSlicePair
          rw [isCoreEdge_permCongr, isCoreEdge_sumCongr_inl, isCoreEdge_permCongr]
          exact hcore a
        exact ⟨fun _ => hmem, fun _ => hcore'⟩
      · obtain ⟨b, rfl⟩ := eP.surjective v
        have hnmem : es (Sum.inr (eP b)) ∉ s := mem_compl.mp (eP b).2
        have hncore : ¬ isCoreEdge (glueSlicePair s hs c p₁ p₂).1 (glueSlicePair s hs c p₁ p₂).2
            (es (Sum.inr (eP b))) := by
          unfold glueSlicePair
          rw [isCoreEdge_permCongr, isCoreEdge_sumCongr_inr, isCoreEdge_permCongr]
          exact (not_isCoreEdge_forall_iff_involutive p₁.2.2 p₂.2.2).mpr ⟨p₁.2.1, p₂.2.1⟩ b
        exact ⟨fun hc => (hncore hc).elim, fun hm => (hnmem hm).elim⟩
  · rcases q with ⟨⟨σ, τ⟩, hq⟩
    rcases (mem_filter.mp hq).2 with ⟨hσ, hτ, hfilter⟩
    have hmem_iff (t : Fin m) : t ∈ s ↔ isCoreEdge σ τ t := by
      rw [← hfilter, mem_filter]
      simp
    have hσs (t : Fin m) : σ t ∈ s ↔ t ∈ s := by
      rw [hmem_iff, hmem_iff]
      exact isCoreEdge_apply_left σ τ t
    have hτs (t : Fin m) : τ t ∈ s ↔ t ∈ s := by
      rw [hmem_iff, hmem_iff]
      exact isCoreEdge_apply_right σ τ t
    have hσsc (t : Fin m) : σ t ∈ sᶜ ↔ t ∈ sᶜ := by simp [hσs]
    have hτsc (t : Fin m) : τ t ∈ sᶜ ↔ t ∈ sᶜ := by simp [hτs]
    let σs := σ.subtypePerm hσs
    let τs := τ.subtypePerm hτs
    let σsc := σ.subtypePerm hσsc
    let τsc := τ.subtypePerm hτsc
    have hdecompσ : σ = es.permCongr (σs.sumCongr σsc) := by
      apply Equiv.ext
      intro t
      by_cases ht : t ∈ s
      · simp [Equiv.permCongr_apply, es, sliceGlueEquiv, ht, σs]
      · simp [Equiv.permCongr_apply, es, sliceGlueEquiv, ht, σsc]
    have hdecompτ : τ = es.permCongr (τs.sumCongr τsc) := by
      apply Equiv.ext
      intro t
      by_cases ht : t ∈ s
      · simp [Equiv.permCongr_apply, es, sliceGlueEquiv, ht, τs]
      · simp [Equiv.permCongr_apply, es, sliceGlueEquiv, ht, τsc]
    let σC := eC.symm.permCongr σs
    let τC := eC.symm.permCongr τs
    let σP := eP.symm.permCongr σsc
    let τP := eP.symm.permCongr τsc
    have hc1 (a : Fin k) : σC a ≠ a := by
      intro hc
      have h' : σs (eC a) = eC a := by
        have := congrArg eC hc
        simpa [σC, Equiv.permCongr_apply] using this
      exact hσ (eC a).1 (congrArg Subtype.val h')
    have hc2 (a : Fin k) : τC a ≠ a := by
      intro hc
      have h' : τs (eC a) = eC a := by
        have := congrArg eC hc
        simpa [τC, Equiv.permCongr_apply] using this
      exact hτ (eC a).1 (congrArg Subtype.val h')
    have hcoreC (a : Fin k) : isCoreEdge σC τC a := by
      have ha : isCoreEdge σ τ (es (Sum.inl (eC a))) := (hmem_iff (eC a).1).mp (eC a).2
      rw [hdecompσ, hdecompτ, isCoreEdge_permCongr, isCoreEdge_sumCongr_inl] at ha
      simpa only [σC, τC, isCoreEdge_permCongr, eC.symm_apply_apply] using
        (isCoreEdge_permCongr eC.symm σs τs (eC a)).mpr ha
    have hp1_ne (b : Fin (m - k)) : σP b ≠ b := by
      intro hc
      have h' : σsc (eP b) = eP b := by
        have := congrArg eP hc
        simpa [σP, Equiv.permCongr_apply] using this
      exact hσ (eP b).1 (congrArg Subtype.val h')
    have hp2_ne (b : Fin (m - k)) : τP b ≠ b := by
      intro hc
      have h' : τsc (eP b) = eP b := by
        have := congrArg eP hc
        simpa [τP, Equiv.permCongr_apply] using this
      exact hτ (eP b).1 (congrArg Subtype.val h')
    have hncoreP (b : Fin (m - k)) : ¬ isCoreEdge σP τP b := by
      have hb : ¬ isCoreEdge σ τ (es (Sum.inr (eP b))) :=
        mt (hmem_iff (eP b).1).mpr (mem_compl.mp (eP b).2)
      rw [hdecompσ, hdecompτ, isCoreEdge_permCongr, isCoreEdge_sumCongr_inr] at hb
      exact fun hc => hb ((isCoreEdge_permCongr eP.symm σsc τsc (eP b)).mp
        (by simpa [σP, τP] using hc))
    obtain ⟨hp1_inv, hp2_inv⟩ := (not_isCoreEdge_forall_iff_involutive hp1_ne hp2_ne).mp hncoreP
    exact (⟨(σC, τC), mem_filter.mpr ⟨mem_univ _, hc1, hc2, hcoreC⟩⟩,
      ⟨σP, hp1_inv, hp1_ne⟩, ⟨τP, hp2_inv, hp2_ne⟩)
  · rintro ⟨c, p₁, p₂⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · apply Equiv.ext
        intro a
        have h := glueSlicePair_inl_fst s hs c p₁ p₂ a
        apply eC.injective
        apply Subtype.ext
        simpa [eC, Equiv.permCongr_apply] using h
      · apply Equiv.ext
        intro a
        have h := glueSlicePair_inl_snd s hs c p₁ p₂ a
        apply eC.injective
        apply Subtype.ext
        simpa [eC, Equiv.permCongr_apply] using h
    · apply Prod.ext
      · apply Subtype.ext
        apply Equiv.ext
        intro b
        have h := glueSlicePair_inr_fst s hs c p₁ p₂ b
        apply eP.injective
        apply Subtype.ext
        simpa [eP, Equiv.permCongr_apply] using h
      · apply Subtype.ext
        apply Equiv.ext
        intro b
        have h := glueSlicePair_inr_snd s hs c p₁ p₂ b
        apply eP.injective
        apply Subtype.ext
        simpa [eP, Equiv.permCongr_apply] using h
  · rintro ⟨⟨σ, τ⟩, hq⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Equiv.ext
      intro t
      by_cases ht : t ∈ s
      · obtain ⟨a, ha⟩ := eC.surjective ⟨t, ht⟩
        have hval : t = (eC a).1 := (congrArg Subtype.val ha).symm
        rw [hval, glueSlicePair_inl_fst]
        simp [eC, Equiv.permCongr_apply]
      · obtain ⟨b, hb⟩ := eP.surjective ⟨t, mem_compl.mpr ht⟩
        have hval : t = (eP b).1 := (congrArg Subtype.val hb).symm
        rw [hval, glueSlicePair_inr_fst]
        simp [eP, Equiv.permCongr_apply]
    · apply Equiv.ext
      intro t
      by_cases ht : t ∈ s
      · obtain ⟨a, ha⟩ := eC.surjective ⟨t, ht⟩
        have hval : t = (eC a).1 := (congrArg Subtype.val ha).symm
        rw [hval, glueSlicePair_inl_snd]
        simp [eC, Equiv.permCongr_apply]
      · obtain ⟨b, hb⟩ := eP.surjective ⟨t, mem_compl.mpr ht⟩
        have hval : t = (eP b).1 := (congrArg Subtype.val hb).symm
        rw [hval, glueSlicePair_inr_snd]
        simp [eP, Equiv.permCongr_apply]

set_option maxHeartbeats 600000 in
private theorem slice_sum_eq {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ)
    {m k : ℕ} (s : Finset (Fin m)) (hs : s.card = k) :
    (∑ q ∈ DerangementPairsWithCore s,
        realPermSign q.1 * realPermSign q.2 * rookContraction B q.1 q.2) =
      ((k.factorial : ℝ) * signedCoreRook B k) *
        (((m - k).factorial : ℝ) * pairingRookCoefficient B (m - k)) := by
  let eC : Fin k ≃ ↥s := (s.equivFinOfCardEq hs).symm
  let eP : Fin (m - k) ≃ ↥(sᶜ) :=
    ((sᶜ).equivFinOfCardEq (by rw [card_compl, Fintype.card_fin, hs])).symm
  rw [← sum_attach (DerangementPairsWithCore s), attach_eq_univ,
    ← (derangementSliceEquiv s hs).sum_comp]
  have hterm (x : ↥(CoreDerangementPairs k) × RookPairing (Fin (m - k)) × RookPairing (Fin (m - k))) :
      (let q := (derangementSliceEquiv s hs x).1
       realPermSign q.1 * realPermSign q.2 * rookContraction B q.1 q.2) =
      (realPermSign x.1.1.1 * realPermSign x.1.1.2 * rookContraction B x.1.1.1 x.1.1.2) *
        rookContraction B x.2.1.1 x.2.2.1 := by
    rcases x with ⟨⟨⟨c₁, c₂⟩, hc⟩, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
    have hsignP : realPermSign p₁ * realPermSign p₂ = 1 :=
      rookPairing_sign_mul ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
    change
      realPermSign ((sliceGlueEquiv s).permCongr
          (Equiv.Perm.sumCongr (eC.permCongr c₁) (eP.permCongr p₁))) *
        realPermSign ((sliceGlueEquiv s).permCongr
          (Equiv.Perm.sumCongr (eC.permCongr c₂) (eP.permCongr p₂))) *
        rookContraction B
          ((sliceGlueEquiv s).permCongr
            (Equiv.Perm.sumCongr (eC.permCongr c₁) (eP.permCongr p₁)))
          ((sliceGlueEquiv s).permCongr
            (Equiv.Perm.sumCongr (eC.permCongr c₂) (eP.permCongr p₂))) =
      (realPermSign c₁ * realPermSign c₂ * rookContraction B c₁ c₂) * rookContraction B p₁ p₂
    rw [realPermSign_permCongr_sumCongr (sliceGlueEquiv s) (eC.permCongr c₁) (eP.permCongr p₁),
      realPermSign_permCongr_sumCongr (sliceGlueEquiv s) (eC.permCongr c₂) (eP.permCongr p₂),
      rookContraction_permCongr_sumCongr B (sliceGlueEquiv s) (eC.permCongr c₁) (eC.permCongr c₂)
        (eP.permCongr p₁) (eP.permCongr p₂)]
    have hsC1 : realPermSign (eC.permCongr c₁) = realPermSign c₁ := by
      unfold realPermSign; rw [Equiv.Perm.sign_permCongr]
    have hsC2 : realPermSign (eC.permCongr c₂) = realPermSign c₂ := by
      unfold realPermSign; rw [Equiv.Perm.sign_permCongr]
    have hsP1 : realPermSign (eP.permCongr p₁) = realPermSign p₁ := by
      unfold realPermSign; rw [Equiv.Perm.sign_permCongr]
    have hsP2 : realPermSign (eP.permCongr p₂) = realPermSign p₂ := by
      unfold realPermSign; rw [Equiv.Perm.sign_permCongr]
    have hrC : rookContraction B (eC.permCongr c₁) (eC.permCongr c₂) =
        rookContraction B c₁ c₂ := by
      let ec0 : (Fin k ⊕ Empty) ≃ ↥s := (Equiv.sumEmpty (Fin k) Empty).trans eC
      have h1 : eC.permCongr c₁ = ec0.permCongr (c₁.sumCongr (Equiv.refl Empty)) := by
        apply Equiv.ext
        intro u
        obtain ⟨a, rfl⟩ := eC.surjective u
        rfl
      have h2 : eC.permCongr c₂ = ec0.permCongr (c₂.sumCongr (Equiv.refl Empty)) := by
        apply Equiv.ext
        intro u
        obtain ⟨a, rfl⟩ := eC.surjective u
        rfl
      rw [h1, h2, rookContraction_permCongr_sumCongr]
      have hempty : rookContraction B (Equiv.refl Empty) (Equiv.refl Empty) = 1 := by
        unfold rookContraction
        simp
      rw [hempty, mul_one]
    have hrP : rookContraction B (eP.permCongr p₁) (eP.permCongr p₂) =
        rookContraction B p₁ p₂ := by
      let ep0 : (Fin (m - k) ⊕ Empty) ≃ ↥(sᶜ) := (Equiv.sumEmpty (Fin (m - k)) Empty).trans eP
      have h1 : eP.permCongr p₁ = ep0.permCongr (p₁.sumCongr (Equiv.refl Empty)) := by
        apply Equiv.ext
        intro v
        obtain ⟨b, rfl⟩ := eP.surjective v
        rfl
      have h2 : eP.permCongr p₂ = ep0.permCongr (p₂.sumCongr (Equiv.refl Empty)) := by
        apply Equiv.ext
        intro v
        obtain ⟨b, rfl⟩ := eP.surjective v
        rfl
      rw [h1, h2, rookContraction_permCongr_sumCongr]
      have hempty : rookContraction B (Equiv.refl Empty) (Equiv.refl Empty) = 1 := by
        unfold rookContraction
        simp
      rw [hempty, mul_one]
    rw [hsC1, hsC2, hsP1, hsP2, hrC, hrP]
    calc
      (realPermSign c₁ * realPermSign p₁) * (realPermSign c₂ * realPermSign p₂) *
          (rookContraction B c₁ c₂ * rookContraction B p₁ p₂) =
        (realPermSign c₁ * realPermSign c₂ * rookContraction B c₁ c₂) *
          ((realPermSign p₁ * realPermSign p₂) * rookContraction B p₁ p₂) := by ring
      _ = _ := by rw [hsignP, one_mul]
  let a (q : ↥(CoreDerangementPairs k)) :=
    realPermSign q.1.1 * realPermSign q.1.2 * rookContraction B q.1.1 q.1.2
  let b (σ τ : RookPairing (Fin (m - k))) := rookContraction B σ.1 τ.1
  have ha : (∑ q, a q) = (k.factorial : ℝ) * signedCoreRook B k := by
    dsimp only [a]
    rw [← attach_eq_univ, sum_attach (CoreDerangementPairs k)
      (fun q => realPermSign q.1 * realPermSign q.2 * rookContraction B q.1 q.2)]
    simp [signedCoreRook, mul_div_cancel₀, show (k.factorial : ℝ) ≠ 0 by positivity]
  have hb : (∑ σ, ∑ τ, b σ τ) = ((m - k).factorial : ℝ) * pairingRookCoefficient B (m - k) := by
    dsimp only [b, pairingRookCoefficient]
    rw [mul_div_cancel₀ _ (by positivity)]
  rw [sum_congr rfl fun x _ => hterm x]
  change (∑ x : ↥(CoreDerangementPairs k) × RookPairing (Fin (m - k)) ×
    RookPairing (Fin (m - k)), a x.1 * b x.2.1 x.2.2) = _
  calc
    _ = ∑ q, a q * (∑ σ, ∑ τ, b σ τ) := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro q _
      rw [Fintype.sum_prod_type, mul_sum]
      simp_rw [mul_sum]
    _ = _ := by rw [← sum_mul, ha, hb]

private theorem signedCoreRook_zero {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ) :
    signedCoreRook B 0 = 1 := by
  unfold signedCoreRook
  have hmem : ((1 : Equiv.Perm (Fin 0)), (1 : Equiv.Perm (Fin 0))) ∈ CoreDerangementPairs 0 := by
    simp [CoreDerangementPairs]
  have huniv : CoreDerangementPairs 0 = {(1, 1)} := by
    ext p
    simp only [mem_singleton]
    exact ⟨fun _ => Subsingleton.elim p (1, 1), fun h => h ▸ hmem⟩
  have hcontr : rookContraction B (1 : Equiv.Perm (Fin 0)) (1 : Equiv.Perm (Fin 0)) = 1 := by
    unfold rookContraction
    simp
  rw [huniv, sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one, hcontr]
  simp [realPermSign]

/-- Split the signed rook coefficient into its core and pure degree-two pairing contributions. -/
theorem rookCoefficient_eq_sum_signedCoreRook {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (m : ℕ)
    (hr0 : ∀ i, ∑ j, B i j = 0) (hc0 : ∀ j, ∑ i, B i j = 0) :
    rookCoefficient B m =
      ∑ k ∈ range (m + 1), signedCoreRook B k * pairingRookCoefficient B (m - k) := by
  rw [rookCoefficient_eq_sum_ite_injective, injective_rook_sum_eq_contractions]
  let D : Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :=
    univ.filter fun q => (∀ t, q.1 t ≠ t) ∧ (∀ t, q.2 t ≠ t)
  let W (q : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) : ℝ :=
    realPermSign q.1 * realPermSign q.2 * rookContraction B q.1 q.2
  have hred : (∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m), W (σ, τ)) = ∑ q ∈ D, W q := by
    rw [← Fintype.sum_prod_type']
    symm
    apply sum_subset (filter_subset _ _)
    intro q _ hq
    have hnot : ¬ ((∀ t, q.1 t ≠ t) ∧ (∀ t, q.2 t ≠ t)) := by simpa [D] using hq
    by_cases h1 : ∀ t, q.1 t ≠ t
    · have h2 : ∃ t, q.2 t = t := by simpa [h1, not_forall] using hnot
      obtain ⟨t, ht⟩ := h2
      simp [W, rookContraction_eq_zero_of_right_fixed B hr0 q.1 q.2 ht]
    · have h1' : ∃ t, q.1 t = t := by simpa [not_forall] using h1
      obtain ⟨t, ht⟩ := h1'
      simp [W, rookContraction_eq_zero_of_left_fixed B hc0 q.1 q.2 ht]
  rw [hred]
  have hpart : (∑ q ∈ D, W q) =
      ∑ s : Finset (Fin m), ∑ q ∈ DerangementPairsWithCore s, W q := by
    rw [← sum_fiberwise_of_maps_to
      (g := fun q : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) => univ.filter (isCoreEdge q.1 q.2))
      (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro s _
    congr 1
    ext q
    simp [D, DerangementPairsWithCore, and_assoc]
  rw [hpart]
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (m + 1))
    (fun s _ => mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ s).trans_eq (Fintype.card_fin m))))]
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hslice (s : Finset (Fin m)) (hs : s ∈ univ.filter (fun s : Finset (Fin m) => s.card = k)) :
      (∑ q ∈ DerangementPairsWithCore s, W q) =
        ((k.factorial : ℝ) * signedCoreRook B k) *
          (((m - k).factorial : ℝ) * pairingRookCoefficient B (m - k)) :=
    slice_sum_eq B s (mem_filter.mp hs).2
  rw [sum_congr rfl hslice, sum_const]
  have hpow : (univ.filter (fun s : Finset (Fin m) => s.card = k)).card = m.choose k := by
    have hpeq : univ.filter (fun s : Finset (Fin m) => s.card = k) =
        (univ : Finset (Fin m)).powersetCard k := by
      ext s
      simp [mem_powersetCard]
    rw [hpeq, card_powersetCard, card_univ, Fintype.card_fin]
  rw [hpow, nsmul_eq_mul]
  have hchoose : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
      (m.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have hmfac : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hmfac]
  linear_combination (signedCoreRook B k * pairingRookCoefficient B (m - k)) * hchoose

/-- Bound the non-pairing part of each rook coefficient by a convolution of core bounds
and nonnegative pairing coefficients. -/
theorem abs_rookCoefficient_sub_pairing_le_convolution_of_nonneg {α : Type*}
    [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (m : ℕ)
    (hr0 : ∀ i, ∑ j, B i j = 0) (hc0 : ∀ j, ∑ i, B i j = 0)
    (hb : ∀ j, 0 ≤ pairingRookCoefficient B j) :
    |rookCoefficient B m - pairingRookCoefficient B m| ≤
      ∑ k ∈ Icc 1 m, coreRookBound B k * pairingRookCoefficient B (m - k) := by
  have hexp := rookCoefficient_eq_sum_signedCoreRook B m hr0 hc0
  have hsplit : range (m + 1) = insert 0 (Icc 1 m) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hsplit, sum_insert (by simp), signedCoreRook_zero, Nat.sub_zero, one_mul] at hexp
  have hdiff : rookCoefficient B m - pairingRookCoefficient B m =
      ∑ k ∈ Icc 1 m, signedCoreRook B k * pairingRookCoefficient B (m - k) :=
    sub_eq_iff_eq_add'.mpr hexp
  rw [hdiff]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro k _
  have hbk := hb (m - k)
  rw [abs_mul, abs_of_nonneg hbk]
  exact mul_le_mul_of_nonneg_right (abs_signedCoreRook_le B k) hbk

end

end NemethSeberryShu
