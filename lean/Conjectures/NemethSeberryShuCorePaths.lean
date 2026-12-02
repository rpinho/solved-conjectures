import Conjectures.NemethSeberryShuCoreDecomposition

/-! Path decomposition and contraction bounds for core derangement pairs. -/

open Finset
open scoped BigOperators Matrix

namespace NemethSeberryShu

noncomputable section

section OrbitPeriod

private theorem exists_pos_pow_eq_self {β : Type*} [Fintype β]
    (ψ : Equiv.Perm β) (x : β) :
    ∃ m > 0, (ψ ^ m) x = x := by
  let f : Fin (Fintype.card β + 1) → β := fun i => (ψ ^ (i : ℕ)) x
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · refine ⟨j.val - i.val, Nat.sub_pos_of_lt hlt, ?_⟩
    have hpow : (ψ ^ j.val) x = (ψ ^ i.val) ((ψ ^ (j.val - i.val)) x) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact (ψ ^ i.val).injective (hpow.symm.trans hfeq.symm)
  · refine ⟨i.val - j.val, Nat.sub_pos_of_lt hlt, ?_⟩
    have hpow : (ψ ^ i.val) x = (ψ ^ j.val) ((ψ ^ (i.val - j.val)) x) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact (ψ ^ j.val).injective (hpow.symm.trans hfeq)

/-- Minimal positive period of an element `x` under a permutation `ψ` of a finite type. -/
def orbitPeriod {β : Type*} [Fintype β] [DecidableEq β]
    (ψ : Equiv.Perm β) (x : β) : ℕ :=
  Nat.find (exists_pos_pow_eq_self ψ x)

theorem orbitPeriod_pos {β : Type*} [Fintype β] [DecidableEq β]
    (ψ : Equiv.Perm β) (x : β) :
    0 < orbitPeriod ψ x :=
  (Nat.find_spec (exists_pos_pow_eq_self ψ x)).1

theorem pow_orbitPeriod {β : Type*} [Fintype β] [DecidableEq β]
    (ψ : Equiv.Perm β) (x : β) :
    (ψ ^ orbitPeriod ψ x) x = x :=
  (Nat.find_spec (exists_pos_pow_eq_self ψ x)).2

theorem orbitPeriod_le_of_pos_pow {β : Type*} [Fintype β] [DecidableEq β]
    (ψ : Equiv.Perm β) (x : β) {m : ℕ} (hm : 0 < m) (h : (ψ ^ m) x = x) :
    orbitPeriod ψ x ≤ m :=
  Nat.find_min' (exists_pos_pow_eq_self ψ x) ⟨hm, h⟩

private theorem pow_mul_orbitPeriod {β : Type*} [Fintype β] [DecidableEq β]
    (ψ : Equiv.Perm β) (x : β) (q : ℕ) :
    (ψ ^ (orbitPeriod ψ x * q)) x = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, pow_orbitPeriod]

theorem pow_eq_self_iff_dvd {β : Type*} [Fintype β] [DecidableEq β]
    (ψ : Equiv.Perm β) (x : β) (m : ℕ) :
    (ψ ^ m) x = x ↔ orbitPeriod ψ x ∣ m := by
  constructor
  · intro hm
    let P := orbitPeriod ψ x
    have hdiv : m = m % P + P * (m / P) := by
      rw [add_comm]
      exact (Nat.div_add_mod m P).symm
    have hrem : (ψ ^ (m % P)) x = x := by
      have h1 : (ψ ^ m) x = (ψ ^ (m % P)) ((ψ ^ (P * (m / P))) x) := by
        conv_lhs => rw [hdiv]
        rw [pow_add, Equiv.Perm.mul_apply]
      rw [pow_mul_orbitPeriod] at h1
      exact h1.symm.trans hm
    by_cases hr0 : m % P = 0
    · exact Nat.dvd_of_mod_eq_zero hr0
    · have hlt : m % P < P := Nat.mod_lt m (orbitPeriod_pos ψ x)
      have hle := orbitPeriod_le_of_pos_pow ψ x (Nat.pos_of_ne_zero hr0) hrem
      omega
  · rintro ⟨q, rfl⟩
    exact pow_mul_orbitPeriod ψ x q

theorem pow_inj_of_lt_orbitPeriod {β : Type*} [Fintype β] [DecidableEq β]
    (ψ : Equiv.Perm β) (x : β) {i j : ℕ}
    (hi : i < orbitPeriod ψ x) (hj : j < orbitPeriod ψ x)
    (h : (ψ ^ i) x = (ψ ^ j) x) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hpow : (ψ ^ j) x = (ψ ^ i) ((ψ ^ (j - i)) x) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]
    have hsub : (ψ ^ (j - i)) x = x := (ψ ^ i).injective (hpow.symm.trans h.symm)
    have hle := orbitPeriod_le_of_pos_pow ψ x (Nat.sub_pos_of_lt hlt) hsub
    omega
  · have hpow : (ψ ^ i) x = (ψ ^ j) ((ψ ^ (i - j)) x) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]
    have hsub : (ψ ^ (i - j)) x = x := (ψ ^ j).injective (hpow.symm.trans h)
    have hle := orbitPeriod_le_of_pos_pow ψ x (Nat.sub_pos_of_lt hlt) hsub
    omega

end OrbitPeriod

section HighCycles

/-- Elements of `Fin k` lying in cycles of `π` of length at least `3` (assuming no fixed points). -/
def highSet {k : ℕ} (π : Equiv.Perm (Fin k)) : Finset (Fin k) :=
  univ.filter fun t => π (π t) ≠ t

@[simp]
theorem mem_highSet {k : ℕ} {π : Equiv.Perm (Fin k)} {t : Fin k} :
    t ∈ highSet π ↔ π (π t) ≠ t := by
  simp [highSet]

theorem apply_mem_highSet {k : ℕ} (π : Equiv.Perm (Fin k)) {t : Fin k}
    (ht : t ∈ highSet π) : π t ∈ highSet π :=
  mem_highSet.mpr fun hc => (mem_highSet.mp ht) (π.injective hc)

private theorem symm_apply_mem_highSet {k : ℕ} (π : Equiv.Perm (Fin k)) {t : Fin k}
    (ht : t ∈ highSet π) : π.symm t ∈ highSet π :=
  mem_highSet.mpr fun hc => by
    have h1 := congrArg π hc
    simp only [Equiv.apply_symm_apply] at h1
    exact (mem_highSet.mp ht) h1

/-- Restriction of `π` to `highSet π`. -/
def restrictHigh {k : ℕ} (π : Equiv.Perm (Fin k)) : Equiv.Perm ↥(highSet π) where
  toFun u := ⟨π u.1, apply_mem_highSet π u.2⟩
  invFun u := ⟨π.symm u.1, symm_apply_mem_highSet π u.2⟩
  left_inv u := Subtype.ext (π.symm_apply_apply u.1)
  right_inv u := Subtype.ext (π.apply_symm_apply u.1)

@[simp]
theorem restrictHigh_apply_val {k : ℕ} (π : Equiv.Perm (Fin k)) (u : ↥(highSet π)) :
    (restrictHigh π u).1 = π u.1 := rfl

theorem restrictHigh_ne_self {k : ℕ} {π : Equiv.Perm (Fin k)} (hπ : ∀ t, π t ≠ t)
    (u : ↥(highSet π)) : restrictHigh π u ≠ u :=
  fun hc => hπ u.1 (congrArg Subtype.val hc)

theorem restrictHigh_two_ne_self {k : ℕ} (π : Equiv.Perm (Fin k)) (u : ↥(highSet π)) :
    restrictHigh π (restrictHigh π u) ≠ u :=
  fun hc => (mem_highSet.mp u.2) (congrArg Subtype.val hc)

/-- Number of cycles of length at least `3` of a derangement `π`. -/
def highCycleCount {k : ℕ} (π : Equiv.Perm (Fin k)) : ℕ :=
  (restrictHigh π).cycleType.card

theorem three_mul_highCycleCount_le {k : ℕ} {π : Equiv.Perm (Fin k)} (hπ : ∀ t, π t ≠ t) :
    3 * highCycleCount π ≤ (highSet π).card := by
  classical
  let g := restrictHigh π
  have hsupp : g.support = univ := by
    ext u
    simp [g, Equiv.Perm.mem_support, restrictHigh_ne_self hπ u]
  have hsum : g.cycleType.sum = (highSet π).card := by
    rw [Equiv.Perm.sum_cycleType, hsupp, card_univ, Fintype.card_coe]
  have hthree : ∀ n ∈ g.cycleType, 3 ≤ n := by
    intro n hn
    rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hn
    obtain ⟨c, hc_mem, rfl⟩ := hn
    change c ∈ g.cycleFactorsFinset at hc_mem
    change 3 ≤ c.support.card
    obtain ⟨hc_cyc, hc_disj⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem
    have h2 : 2 ≤ c.support.card := hc_cyc.two_le_card_support
    by_contra hlt
    have hcard2 : c.support.card = 2 := by omega
    obtain ⟨u, hu⟩ := hc_cyc.nonempty_support
    have hc2 : c ^ 2 = 1 := by
      have hct : c.cycleType = {2} := by
        rw [hc_cyc.cycleType, hcard2]
      have hord : orderOf c = 2 := by
        rw [← Equiv.Perm.lcm_cycleType, hct]
        simp
      rw [← hord]
      exact pow_orderOf_eq_one c
    have hcu : c u = g u := hc_disj u hu
    have hcu2 : c (g u) = g (g u) := by
      have hu' : g u ∈ c.support := by
        rw [← hcu]
        exact Equiv.Perm.apply_mem_support.mpr hu
      exact hc_disj (g u) hu'
    have hfix : g (g u) = u := by
      rw [← hcu2, ← hcu, ← Equiv.Perm.mul_apply, ← pow_two, hc2, Equiv.Perm.one_apply]
    exact restrictHigh_two_ne_self π u hfix
  have hbound : g.cycleType.card • (3 : ℕ) ≤ g.cycleType.sum :=
    Multiset.card_nsmul_le_sum hthree
  change 3 * g.cycleType.card ≤ (highSet π).card
  rw [← hsum, mul_comm]
  simpa using hbound

end HighCycles

section CorePaths

instance {ι : Type*} [DecidableEq ι] (σ τ : Equiv.Perm ι) :
    DecidablePred (isHighEnd σ τ) :=
  fun x => inferInstanceAs (Decidable (degTwoGlue σ τ x = x))

/-- Half-edges incident to cycles of length at least `3`. -/
def HighEnds {k : ℕ} (σ τ : Equiv.Perm (Fin k)) : Finset (Fin k × Bool) :=
  univ.filter (isHighEnd σ τ)

@[simp]
theorem mem_HighEnds {k : ℕ} {σ τ : Equiv.Perm (Fin k)} {x : Fin k × Bool} :
    x ∈ HighEnds σ τ ↔ isHighEnd σ τ x := by
  simp [HighEnds]

theorem card_HighEnds {k : ℕ} {σ τ : Equiv.Perm (Fin k)}
    (hσ : ∀ t, σ t ≠ t) (hτ : ∀ t, τ t ≠ t) :
    (HighEnds σ τ).card = (highSet σ).card + (highSet τ).card := by
  let embL : Fin k ↪ Fin k × Bool := ⟨fun t => (t, false), fun _ _ h => (Prod.mk.inj h).1⟩
  let embR : Fin k ↪ Fin k × Bool := ⟨fun t => (t, true), fun _ _ h => (Prod.mk.inj h).1⟩
  have hdisj : Disjoint ((highSet σ).map embL) ((highSet τ).map embR) := by
    rw [disjoint_left]
    intro x hxL hxR
    obtain ⟨t₁, _, rfl⟩ := mem_map.mp hxL
    obtain ⟨t₂, _, hEq⟩ := mem_map.mp hxR
    exact Bool.false_ne_true (Prod.mk.inj hEq).2.symm
  have hunion : HighEnds σ τ = (highSet σ).map embL ∪ (highSet τ).map embR := by
    ext ⟨t, b⟩
    cases b
    · simp only [mem_HighEnds, isHighEnd_false_iff hσ, mem_union, mem_map]
      change _ ↔ (∃ a ∈ highSet σ, (a, false) = (t, false)) ∨
        (∃ a ∈ highSet τ, (a, true) = (t, false))
      simp
    · simp only [mem_HighEnds, isHighEnd_true_iff hτ, mem_union, mem_map]
      change _ ↔ (∃ a ∈ highSet σ, (a, false) = (t, true)) ∨
        (∃ a ∈ highSet τ, (a, true) = (t, true))
      simp
  rw [hunion, card_union_of_disjoint hdisj, card_map, card_map]

private theorem zpow_neg_nat_eq_of_pow_eq {β : Type*} (ψ : Equiv.Perm β)
    {m a : ℕ} (ha : a ≤ m) {x : β} (hm : (ψ ^ m) x = x) :
    ((ψ ^ (-(a : ℤ))) x) = (ψ ^ (m - a)) x := by
  apply (ψ ^ a).injective
  have h1 : (ψ ^ a) (((ψ ^ (-(a : ℤ))) x)) = x := by
    change ((ψ ^ (a : ℤ)) * (ψ ^ (-(a : ℤ)))) x = x
    rw [← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
  have h2 : (ψ ^ a) ((ψ ^ (m - a)) x) = x := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le ha, hm]
  exact h1.trans h2.symm

theorem even_orbitPeriod_of_isHighEnd {k : ℕ} (σ τ : Equiv.Perm (Fin k))
    {x : Fin k × Bool} (hx : isHighEnd σ τ x) :
    Even (orbitPeriod (pathWalk σ τ) x) := by
  let ψ := pathWalk σ τ
  let γ := degTwoGlue σ τ
  let ε := edgeFlip (Fin k)
  let P := orbitPeriod ψ x
  rcases Nat.even_or_odd' P with ⟨q, h2q | h2q1⟩
  · exact ⟨q, by change P = q + q; omega⟩
  · exfalso
    have hP : (ψ ^ (2 * q + 1)) x = x := h2q1 ▸ pow_orbitPeriod ψ x
    have hflip : ε ((ψ ^ q) x) = γ ((ψ ^ (q + 1)) x) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
      change ε ((ψ ^ q) x) = γ (γ (ε ((ψ ^ q) x)))
      rw [degTwoGlue_involutive]
    have hglue : γ ((ψ ^ (q + 1)) x) = (ψ ^ q) x := by
      have hz := degTwoGlue_pathWalk_zpow σ τ ((q + 1 : ℕ) : ℤ) x
      rw [zpow_natCast, hx] at hz
      exact hz.trans (zpow_neg_nat_eq_of_pow_eq ψ (by omega : q + 1 ≤ 2 * q + 1) hP |> fun h => by
        simpa [show 2 * q + 1 - (q + 1) = q by omega] using h)
    exact edgeFlip_ne_self ((ψ ^ q) x) (hflip.trans hglue)

/-- Edge length of the core path starting at a high-degree half-edge `x`. -/
def pathLen {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (x : ↥(HighEnds σ τ)) : ℕ :=
  orbitPeriod (pathWalk σ τ) x.1 / 2

theorem two_mul_pathLen {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (x : ↥(HighEnds σ τ)) :
    2 * pathLen σ τ x = orbitPeriod (pathWalk σ τ) x.1 := by
  obtain ⟨q, hq⟩ := even_orbitPeriod_of_isHighEnd σ τ (mem_HighEnds.mp x.2)
  unfold pathLen
  omega

theorem pathLen_pos {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (x : ↥(HighEnds σ τ)) :
    0 < pathLen σ τ x := by
  have hpos := orbitPeriod_pos (pathWalk σ τ) x.1
  have h2 := two_mul_pathLen σ τ x
  omega

theorem isHighEnd_pow_iff_of_lt {k : ℕ} (σ τ : Equiv.Perm (Fin k))
    (x : ↥(HighEnds σ τ)) {r : ℕ} (hr : r < 2 * pathLen σ τ x) :
    isHighEnd σ τ (((pathWalk σ τ) ^ r) x.1) ↔ r = 0 ∨ r = pathLen σ τ x := by
  let ψ := pathWalk σ τ
  let L := pathLen σ τ x
  have h2L : 2 * L = orbitPeriod ψ x.1 := two_mul_pathLen σ τ x
  have hP : (ψ ^ (2 * L)) x.1 = x.1 := h2L.symm ▸ pow_orbitPeriod ψ x.1
  have hx : isHighEnd σ τ x.1 := mem_HighEnds.mp x.2
  constructor
  · intro hhigh
    change degTwoGlue σ τ ((ψ ^ r) x.1) = (ψ ^ r) x.1 at hhigh
    have hz := degTwoGlue_pathWalk_zpow σ τ (r : ℤ) x.1
    rw [zpow_natCast, hx] at hz
    have hneg := zpow_neg_nat_eq_of_pow_eq ψ (by omega : r ≤ 2 * L) hP
    have heq : (ψ ^ (2 * L - r)) x.1 = (ψ ^ r) x.1 := (hz.symm.trans hhigh).symm.trans hneg |>.symm
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      have hlt1 : 2 * L - r < orbitPeriod ψ x.1 := by omega
      have hlt2 : r < orbitPeriod ψ x.1 := by omega
      have hinj := pow_inj_of_lt_orbitPeriod ψ x.1 hlt1 hlt2 heq
      omega
  · rintro (rfl | rfl)
    · simpa using hx
    · change degTwoGlue σ τ ((ψ ^ L) x.1) = (ψ ^ L) x.1
      have hz := degTwoGlue_pathWalk_zpow σ τ (L : ℤ) x.1
      rw [zpow_natCast, hx] at hz
      have hneg := zpow_neg_nat_eq_of_pow_eq ψ (by omega : L ≤ 2 * L) hP
      rw [hz, hneg, show 2 * L - L = L by omega]

private theorem endPartner_mem {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (x : ↥(HighEnds σ τ)) :
    (((pathWalk σ τ) ^ pathLen σ τ x) x.1) ∈ HighEnds σ τ := by
  rw [mem_HighEnds]
  have hpos := pathLen_pos σ τ x
  exact (isHighEnd_pow_iff_of_lt σ τ x (by omega)).mpr (Or.inr rfl)

private theorem orbitPeriod_pow_eq {β : Type*} [Fintype β] [DecidableEq β]
    (ψ : Equiv.Perm β) (x : β) (r : ℕ) :
    orbitPeriod ψ ((ψ ^ r) x) = orbitPeriod ψ x := by
  apply Nat.dvd_antisymm
  · rw [← pow_eq_self_iff_dvd]
    have hcomm : (ψ ^ orbitPeriod ψ x) ((ψ ^ r) x) = (ψ ^ r) ((ψ ^ orbitPeriod ψ x) x) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply]
    rw [hcomm, pow_orbitPeriod]
  · rw [← pow_eq_self_iff_dvd]
    apply (ψ ^ r).injective
    have hcomm : (ψ ^ r) ((ψ ^ orbitPeriod ψ ((ψ ^ r) x)) x) =
        (ψ ^ orbitPeriod ψ ((ψ ^ r) x)) ((ψ ^ r) x) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply]
    rw [hcomm, pow_orbitPeriod]

private def endPartnerFun {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (x : ↥(HighEnds σ τ)) :
    ↥(HighEnds σ τ) :=
  ⟨((pathWalk σ τ) ^ pathLen σ τ x) x.1, endPartner_mem σ τ x⟩

private theorem pathLen_endPartnerFun {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (x : ↥(HighEnds σ τ)) :
    pathLen σ τ (endPartnerFun σ τ x) = pathLen σ τ x := by
  unfold pathLen endPartnerFun
  rw [orbitPeriod_pow_eq]

private theorem endPartnerFun_involutive {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    Function.Involutive (endPartnerFun σ τ) := by
  intro x
  apply Subtype.ext
  change ((pathWalk σ τ) ^ pathLen σ τ (endPartnerFun σ τ x))
      (((pathWalk σ τ) ^ pathLen σ τ x) x.1) = x.1
  rw [pathLen_endPartnerFun, ← Equiv.Perm.mul_apply, ← pow_add,
    show pathLen σ τ x + pathLen σ τ x = 2 * pathLen σ τ x by omega,
    two_mul_pathLen, pow_orbitPeriod]

/-- The fixed-point-free involution pairing the two high-degree endpoints of each core path. -/
def endPartner {k : ℕ} (σ τ : Equiv.Perm (Fin k)) : Equiv.Perm ↥(HighEnds σ τ) where
  toFun := endPartnerFun σ τ
  invFun := endPartnerFun σ τ
  left_inv := endPartnerFun_involutive σ τ
  right_inv := endPartnerFun_involutive σ τ

@[simp]
theorem endPartner_apply_val {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (x : ↥(HighEnds σ τ)) :
    (endPartner σ τ x).1 = ((pathWalk σ τ) ^ pathLen σ τ x) x.1 := rfl

theorem endPartner_involutive {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    Function.Involutive (endPartner σ τ) :=
  endPartnerFun_involutive σ τ

theorem pathLen_endPartner {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (x : ↥(HighEnds σ τ)) :
    pathLen σ τ (endPartner σ τ x) = pathLen σ τ x :=
  pathLen_endPartnerFun σ τ x

theorem endPartner_ne_self {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (x : ↥(HighEnds σ τ)) :
    endPartner σ τ x ≠ x := by
  intro h
  have hv : ((pathWalk σ τ) ^ pathLen σ τ x) x.1 = ((pathWalk σ τ) ^ 0) x.1 := by
    simpa using congrArg Subtype.val h
  have hpos := pathLen_pos σ τ x
  have h2 := two_mul_pathLen σ τ x
  have hinj := pow_inj_of_lt_orbitPeriod (pathWalk σ τ) x.1 (by omega) (by omega) hv
  omega

/-- Canonical integer rank on half-edges `Fin k × Bool`. -/
def halfEdgeRank {k : ℕ} (x : Fin k × Bool) : ℕ :=
  2 * x.1.val + cond x.2 1 0

theorem halfEdgeRank_injective {k : ℕ} : Function.Injective (@halfEdgeRank k) := by
  rintro ⟨t₁, _ | _⟩ ⟨t₂, _ | _⟩ h
  · change 2 * t₁.val + 0 = 2 * t₂.val + 0 at h
    have ht : t₁.val = t₂.val := by omega
    exact Prod.ext (Fin.ext ht) rfl
  · change 2 * t₁.val + 0 = 2 * t₂.val + 1 at h
    omega
  · change 2 * t₁.val + 1 = 2 * t₂.val + 0 at h
    omega
  · change 2 * t₁.val + 1 = 2 * t₂.val + 1 at h
    have ht : t₁.val = t₂.val := by omega
    exact Prod.ext (Fin.ext ht) rfl

/-- Canonical representatives (smaller `halfEdgeRank`) of the core paths. -/
def PathSeeds {k : ℕ} (σ τ : Equiv.Perm (Fin k)) : Type :=
  {x : ↥(HighEnds σ τ) // halfEdgeRank x.1 < halfEdgeRank (endPartner σ τ x).1}

instance {k : ℕ} (σ τ : Equiv.Perm (Fin k)) : Fintype (PathSeeds σ τ) :=
  inferInstanceAs (Fintype {x : ↥(HighEnds σ τ) //
    halfEdgeRank x.1 < halfEdgeRank (endPartner σ τ x).1})

/-- Bijection between `PathSeeds σ τ × Bool` and `HighEnds σ τ`. -/
def pathSeedChart {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    PathSeeds σ τ × Bool ≃ ↥(HighEnds σ τ) where
  toFun sb := if sb.2 then endPartner σ τ sb.1.1 else sb.1.1
  invFun x :=
    if hx : halfEdgeRank x.1 < halfEdgeRank (endPartner σ τ x).1 then
      (⟨x, hx⟩, false)
    else
      (⟨endPartner σ τ x, by
        rw [endPartner_involutive]
        have hne : halfEdgeRank x.1 ≠ halfEdgeRank (endPartner σ τ x).1 :=
          fun hc => endPartner_ne_self σ τ x (Subtype.ext (halfEdgeRank_injective hc)).symm
        omega⟩, true)
  left_inv := by
    rintro ⟨⟨x, hx⟩, _ | _⟩
    · simp [-endPartner_apply_val, hx]
    · have hnot : ¬ halfEdgeRank (endPartner σ τ x).1 < halfEdgeRank x.1 := by omega
      simp [-endPartner_apply_val, hnot, endPartner_involutive σ τ x]
  right_inv x := by
    by_cases hx : halfEdgeRank x.1 < halfEdgeRank (endPartner σ τ x).1
    · simp [-endPartner_apply_val, hx]
    · simp [-endPartner_apply_val, hx, endPartner_involutive σ τ x]

/-- Number of maximal degree-two paths in a core derangement pair. -/
def corePathCount {k : ℕ} (σ τ : Equiv.Perm (Fin k)) : ℕ :=
  Fintype.card (PathSeeds σ τ)

theorem card_HighEnds_eq_two_mul_corePathCount {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    (HighEnds σ τ).card = 2 * corePathCount σ τ := by
  have hc := Fintype.card_congr (pathSeedChart σ τ)
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hc
  unfold corePathCount
  omega

theorem edgeFlip_pow_pathWalk_eq {k : ℕ} (σ τ : Equiv.Perm (Fin k))
    (x : ↥(HighEnds σ τ)) {j : ℕ} (hj : j < 2 * pathLen σ τ x) :
    edgeFlip (Fin k) (((pathWalk σ τ) ^ j) x.1) =
      ((pathWalk σ τ) ^ (2 * pathLen σ τ x - 1 - j)) x.1 := by
  let ψ := pathWalk σ τ
  let γ := degTwoGlue σ τ
  let L := pathLen σ τ x
  have hP : (ψ ^ (2 * L)) x.1 = x.1 := (two_mul_pathLen σ τ x).symm ▸ pow_orbitPeriod ψ x.1
  have hx : isHighEnd σ τ x.1 := mem_HighEnds.mp x.2
  have h1 : edgeFlip (Fin k) ((ψ ^ j) x.1) = γ ((ψ ^ (j + 1)) x.1) := by
    rw [pow_succ', Equiv.Perm.mul_apply]
    change edgeFlip (Fin k) ((ψ ^ j) x.1) = γ (γ (edgeFlip (Fin k) ((ψ ^ j) x.1)))
    rw [degTwoGlue_involutive]
  have hz := degTwoGlue_pathWalk_zpow σ τ ((j + 1 : ℕ) : ℤ) x.1
  rw [zpow_natCast, hx] at hz
  have hneg := zpow_neg_nat_eq_of_pow_eq ψ (by omega : j + 1 ≤ 2 * L) hP
  rw [h1, hz, hneg, show 2 * L - (j + 1) = 2 * L - 1 - j by omega]

private theorem pow_mod_orbitPeriod {β : Type*} [Fintype β] [DecidableEq β]
    (ψ : Equiv.Perm β) (x : β) (m : ℕ) :
    (ψ ^ m) x = (ψ ^ (m % orbitPeriod ψ x)) x := by
  let P := orbitPeriod ψ x
  conv_lhs => rw [show m = m % P + P * (m / P) by rw [add_comm]; exact (Nat.div_add_mod m P).symm]
  rw [pow_add, Equiv.Perm.mul_apply, pow_mul_orbitPeriod]

private theorem sameCycle_exists_lt_orbitPeriod {β : Type*} [Fintype β] [DecidableEq β]
    (ψ : Equiv.Perm β) {x y : β} (h : ψ.SameCycle x y) :
    ∃ r < orbitPeriod ψ x, (ψ ^ r) x = y := by
  obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
  exact ⟨m % orbitPeriod ψ x, Nat.mod_lt m (orbitPeriod_pos ψ x),
    (pow_mod_orbitPeriod ψ x m).symm.trans hm⟩

private def pathEdgeMap {k : ℕ} (σ τ : Equiv.Perm (Fin k))
    (sj : Σ s : PathSeeds σ τ, Fin (pathLen σ τ s.1)) : Fin k :=
  (((pathWalk σ τ) ^ (sj.2 : ℕ)) sj.1.1.1).1

private theorem pathEdgeMap_bijective {k : ℕ} {σ τ : Equiv.Perm (Fin k)}
    (hp : (σ, τ) ∈ CoreDerangementPairs k) :
    Function.Bijective (pathEdgeMap σ τ) := by
  classical
  obtain ⟨_, _, hcore⟩ := (mem_filter.mp hp).2
  let ψ := pathWalk σ τ
  constructor
  · rintro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ heq
    let u₁ := (ψ ^ (j₁ : ℕ)) s₁.1.1
    let u₂ := (ψ ^ (j₂ : ℕ)) s₂.1.1
    have hu_fst : u₁.1 = u₂.1 := heq
    have hrel : u₁ = u₂ ∨ u₁ = edgeFlip (Fin k) u₂ := by
      rcases u₁ with ⟨t₁, b₁⟩
      rcases u₂ with ⟨t₂, b₂⟩
      dsimp at hu_fst
      subst t₂
      cases b₁ <;> cases b₂ <;> simp [edgeFlip]
    have hsc_u₁ : ψ.SameCycle s₁.1.1 u₁ := ⟨(j₁ : ℕ), by simp [u₁]⟩
    have hsc_u₂ : ψ.SameCycle s₂.1.1 u₂ := ⟨(j₂ : ℕ), by simp [u₂]⟩
    have hsc_12 : ψ.SameCycle s₁.1.1 s₂.1.1 := by
      rcases hrel with hEq | hFlip
      · exact hsc_u₁.trans (hEq ▸ hsc_u₂.symm)
      · have hflip_sc : ψ.SameCycle (edgeFlip (Fin k) u₂) s₂.1.1 :=
          by
            have hiff := sameCycle_true_iff_false_of_high σ τ (mem_HighEnds.mp s₂.1.2) u₂.1
            cases hb : u₂.2
            · have he : u₂ = (u₂.1, false) := Prod.ext rfl hb
              exact (by rw [he]; exact hiff.mpr (he ▸ hsc_u₂.symm))
            · have he : u₂ = (u₂.1, true) := Prod.ext rfl hb
              exact (by rw [he]; exact hiff.mp (he ▸ hsc_u₂.symm))
        exact hsc_u₁.trans (hFlip ▸ hflip_sc)
    obtain ⟨r, hr_lt, hr_eq⟩ := sameCycle_exists_lt_orbitPeriod ψ hsc_12
    have hr_lt' : r < 2 * pathLen σ τ s₁.1 := by
      rwa [two_mul_pathLen]
    have hs₂_high : isHighEnd σ τ ((ψ ^ r) s₁.1.1) := by
      rw [hr_eq]
      exact mem_HighEnds.mp s₂.1.2
    have hr_cases := (isHighEnd_pow_iff_of_lt σ τ s₁.1 hr_lt').mp hs₂_high
    have hs_eq : s₁ = s₂ := by
      rcases hr_cases with rfl | rfl
      · apply Subtype.ext
        apply Subtype.ext
        simpa using hr_eq
      · exfalso
        have hend : endPartner σ τ s₁.1 = s₂.1 := Subtype.ext hr_eq
        have h1 := s₁.2
        have h2 := s₂.2
        rw [← hend, endPartner_involutive] at h2
        omega
    subst hs_eq
    congr 1
    apply Fin.ext
    have hperiod : 2 * pathLen σ τ s₁.1 = orbitPeriod ψ s₁.1.1 := two_mul_pathLen σ τ s₁.1
    have hj₁_lt : (j₁ : ℕ) < orbitPeriod ψ s₁.1.1 := by
      have := j₁.isLt; omega
    have hj₂_lt : (j₂ : ℕ) < orbitPeriod ψ s₁.1.1 := by
      have := j₂.isLt; omega
    rcases hrel with hEq | hFlip
    · exact pow_inj_of_lt_orbitPeriod ψ s₁.1.1 hj₁_lt hj₂_lt hEq
    · exfalso
      have hj₂_2 : (j₂ : ℕ) < 2 * pathLen σ τ s₁.1 := by have := j₂.isLt; omega
      have hfeq := edgeFlip_pow_pathWalk_eq σ τ s₁.1 hj₂_2
      have hpow_eq : (ψ ^ (j₁ : ℕ)) s₁.1.1 =
          (ψ ^ (2 * pathLen σ τ s₁.1 - 1 - (j₂ : ℕ))) s₁.1.1 := hFlip.trans hfeq
      have hlt_rhs : 2 * pathLen σ τ s₁.1 - 1 - (j₂ : ℕ) < orbitPeriod ψ s₁.1.1 := by
        have := j₂.isLt; omega
      have hinj := pow_inj_of_lt_orbitPeriod ψ s₁.1.1 hj₁_lt hlt_rhs hpow_eq
      have := j₁.isLt; have := j₂.isLt
      omega
  · intro t
    obtain ⟨w, hw_high, hsc_tw⟩ := hcore t
    let wH : ↥(HighEnds σ τ) := ⟨w, mem_HighEnds.mpr hw_high⟩
    obtain ⟨sb, hsb⟩ := (pathSeedChart σ τ).surjective wH
    rcases sb with ⟨s, b⟩
    have hsc_sw : ψ.SameCycle s.1.1 w := by
      cases b
      · have hval : s.1.1 = w := congrArg Subtype.val hsb
        exact hval ▸ Equiv.Perm.SameCycle.rfl
      · have hval : ((ψ ^ pathLen σ τ s.1) s.1.1) = w := congrArg Subtype.val hsb
        exact ⟨(pathLen σ τ s.1 : ℕ), by simpa using hval⟩
    have hsc_st : ψ.SameCycle s.1.1 (t, false) := hsc_sw.trans hsc_tw.symm
    obtain ⟨r, hr_lt, hr_eq⟩ := sameCycle_exists_lt_orbitPeriod ψ hsc_st
    have hr_2L : r < 2 * pathLen σ τ s.1 := by rwa [two_mul_pathLen]
    by_cases hrL : r < pathLen σ τ s.1
    · refine ⟨⟨s, ⟨r, hrL⟩⟩, ?_⟩
      change ((ψ ^ r) s.1.1).1 = t
      rw [hr_eq]
    · let r' := 2 * pathLen σ τ s.1 - 1 - r
      have hr'_lt : r' < pathLen σ τ s.1 := by omega
      refine ⟨⟨s, ⟨r', hr'_lt⟩⟩, ?_⟩
      have hfeq := edgeFlip_pow_pathWalk_eq σ τ s.1 hr_2L
      change ((ψ ^ r') s.1.1).1 = t
      have hflip_eq : (ψ ^ r') s.1.1 = edgeFlip (Fin k) (t, false) := by
        rw [← hfeq, hr_eq]
      rw [hflip_eq]
      rfl

/-- Bijection between core path positions `(s, j)` and edges `Fin k`. -/
def pathEdgeEquiv {k : ℕ} {σ τ : Equiv.Perm (Fin k)}
    (hp : (σ, τ) ∈ CoreDerangementPairs k) :
    (Σ s : PathSeeds σ τ, Fin (pathLen σ τ s.1)) ≃ Fin k :=
  Equiv.ofBijective (pathEdgeMap σ τ) (pathEdgeMap_bijective hp)

@[simp]
theorem pathEdgeEquiv_apply {k : ℕ} {σ τ : Equiv.Perm (Fin k)}
    (hp : (σ, τ) ∈ CoreDerangementPairs k)
    (s : PathSeeds σ τ) (j : Fin (pathLen σ τ s.1)) :
    pathEdgeEquiv hp ⟨s, j⟩ = (((pathWalk σ τ) ^ (j : ℕ)) s.1.1).1 := rfl

theorem sum_pathLen_eq {k : ℕ} {σ τ : Equiv.Perm (Fin k)}
    (hp : (σ, τ) ∈ CoreDerangementPairs k) :
    (∑ s : PathSeeds σ τ, pathLen σ τ s.1) = k := by
  have hc := Fintype.card_congr (pathEdgeEquiv hp)
  simpa only [Fintype.card_sigma, Fintype.card_fin] using hc

theorem corePathCount_pos {k : ℕ} (hk : 1 ≤ k) {σ τ : Equiv.Perm (Fin k)}
    (hp : (σ, τ) ∈ CoreDerangementPairs k) :
    1 ≤ corePathCount σ τ := by
  have hsum := sum_pathLen_eq hp
  by_contra h0
  have hc0 : Fintype.card (PathSeeds σ τ) = 0 := by unfold corePathCount at h0; omega
  have hempty : IsEmpty (PathSeeds σ τ) := Fintype.card_eq_zero_iff.mp hc0
  simp at hsum
  omega

theorem corePathCount_le {k : ℕ} {σ τ : Equiv.Perm (Fin k)}
    (hp : (σ, τ) ∈ CoreDerangementPairs k) :
    corePathCount σ τ ≤ k := by
  calc
    (univ : Finset (PathSeeds σ τ)).card = ∑ _s : PathSeeds σ τ, 1 := by simp
    _ ≤ ∑ s : PathSeeds σ τ, pathLen σ τ s.1 :=
      sum_le_sum fun s _ => pathLen_pos σ τ s.1
    _ = k := sum_pathLen_eq hp

theorem three_mul_highCycleCount_add_le {k : ℕ} {σ τ : Equiv.Perm (Fin k)}
    (hp : (σ, τ) ∈ CoreDerangementPairs k) :
    3 * (highCycleCount σ + highCycleCount τ) ≤ 2 * corePathCount σ τ := by
  classical
  obtain ⟨hσ, hτ, _⟩ := (mem_filter.mp hp).2
  change ∀ t, σ t ≠ t at hσ
  change ∀ t, τ t ≠ t at hτ
  have h1 := three_mul_highCycleCount_le hσ
  have h2 := three_mul_highCycleCount_le hτ
  have hcard := card_HighEnds hσ hτ
  have hseeds := card_HighEnds_eq_two_mul_corePathCount σ τ
  omega

theorem highCycleCount_add_pos {k : ℕ} (hk : 1 ≤ k) {σ τ : Equiv.Perm (Fin k)}
    (hp : (σ, τ) ∈ CoreDerangementPairs k) :
    1 ≤ highCycleCount σ + highCycleCount τ := by
  classical
  obtain ⟨hσ, hτ, _⟩ := (mem_filter.mp hp).2
  change ∀ t, σ t ≠ t at hσ
  change ∀ t, τ t ≠ t at hτ
  have hE := corePathCount_pos hk hp
  have hH : 2 ≤ (highSet σ).card + (highSet τ).card := by
    rw [← card_HighEnds hσ hτ, card_HighEnds_eq_two_mul_corePathCount]
    omega
  by_contra h0
  have hc1 : (restrictHigh σ).cycleType.card = 0 := by unfold highCycleCount at h0; omega
  have hc2 : (restrictHigh τ).cycleType.card = 0 := by unfold highCycleCount at h0; omega
  have hs1 : (highSet σ).card = 0 := by
    classical
    have hsupp : (restrictHigh σ).support = univ := by
      ext u; simp [Equiv.Perm.mem_support, restrictHigh_ne_self hσ u]
    have hsum : (restrictHigh σ).cycleType.sum = (highSet σ).card := by
      rw [Equiv.Perm.sum_cycleType, hsupp, card_univ, Fintype.card_coe]
    rw [Multiset.card_eq_zero.mp hc1, Multiset.sum_zero] at hsum
    exact hsum.symm
  have hs2 : (highSet τ).card = 0 := by
    classical
    have hsupp : (restrictHigh τ).support = univ := by
      ext u; simp [Equiv.Perm.mem_support, restrictHigh_ne_self hτ u]
    have hsum : (restrictHigh τ).cycleType.sum = (highSet τ).card := by
      rw [Equiv.Perm.sum_cycleType, hsupp, card_univ, Fintype.card_coe]
    rw [Multiset.card_eq_zero.mp hc2, Multiset.sum_zero] at hsum
    exact hsum.symm
  omega

/-- A core derangement pair is uniquely determined by `degTwoGlue` and its restrictions
to `highSet`. -/
theorem corePair_eq_of_glue_and_high {k : ℕ}
    {σ₁ τ₁ σ₂ τ₂ : Equiv.Perm (Fin k)}
    (hg : degTwoGlue σ₁ τ₁ = degTwoGlue σ₂ τ₂)
    (hL_set : highSet σ₁ = highSet σ₂)
    (hL_eq : ∀ t ∈ highSet σ₁, σ₁ t = σ₂ t)
    (hR_set : highSet τ₁ = highSet τ₂)
    (hR_eq : ∀ t ∈ highSet τ₁, τ₁ t = τ₂ t) :
    (σ₁, τ₁) = (σ₂, τ₂) := by
  apply Prod.ext
  · apply Equiv.ext
    intro t
    by_cases ht : t ∈ highSet σ₁
    · exact hL_eq t ht
    · have ht₂ : t ∉ highSet σ₂ := hL_set ▸ ht
      have h2_1 : σ₁ (σ₁ t) = t := not_ne_iff.mp (by simpa [highSet] using ht)
      have h2_2 : σ₂ (σ₂ t) = t := not_ne_iff.mp (by simpa [highSet] using ht₂)
      have hgf := congrArg Prod.fst (Equiv.congr_fun hg (t, false))
      simpa [degTwoGlue, degTwoPerm_apply, h2_1, h2_2] using hgf
  · apply Equiv.ext
    intro t
    by_cases ht : t ∈ highSet τ₁
    · exact hR_eq t ht
    · have ht₂ : t ∉ highSet τ₂ := hR_set ▸ ht
      have h2_1 : τ₁ (τ₁ t) = t := not_ne_iff.mp (by simpa [highSet] using ht)
      have h2_2 : τ₂ (τ₂ t) = t := not_ne_iff.mp (by simpa [highSet] using ht₂)
      have hgt := congrArg Prod.fst (Equiv.congr_fun hg (t, true))
      simpa [degTwoGlue, degTwoPerm_apply, h2_1, h2_2] using hgt

end CorePaths

end

end NemethSeberryShu
