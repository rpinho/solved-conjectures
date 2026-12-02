import Conjectures.NemethSeberryShuCorePaths
import Conjectures.NemethSeberryShuRookPath

/-! Contraction bounds after summing the internal labels of core paths. -/

open Finset
open scoped BigOperators Matrix

namespace NemethSeberryShu

noncomputable section

section CoreContraction

/-- Directed matrix step along a half-edge `(t, b)`. -/
def stepMatrix {α : Type*} (B : Matrix α α ℝ) (b : Bool) : Matrix α α ℝ :=
  if b then Bᵀ else B

/-- Alternating matrix product along a degree-two chain of length `m` starting at side `b`. -/
def chainMatrix {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ) :
    Bool → ℕ → Matrix α α ℝ
  | _, 0 => 1
  | b, m + 1 => stepMatrix B b * chainMatrix B (!b) m

private theorem stepMatrix_entry {α : Type*} (B : Matrix α α ℝ) (f : Fin k × Bool → α)
    (u : Fin k × Bool) :
    B (f (u.1, false)) (f (u.1, true)) =
      stepMatrix B u.2 (f u) (f (edgeFlip (Fin k) u)) := by
  rcases u with ⟨t, _ | _⟩ <;> rfl

private theorem sum_chain_contraction {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) :
    ∀ (n : ℕ) (b : Bool) (u v : α),
      (∑ z : Fin n → α,
        ∏ j : Fin (n + 1),
          stepMatrix B (Bool.xor b (decide (Odd (j : ℕ))))
            (if hj : (j : ℕ) = 0 then u else z ⟨(j : ℕ) - 1, by omega⟩)
            (if hj' : (j : ℕ) = n then v else z ⟨(j : ℕ), by omega⟩)) =
        chainMatrix B b (n + 1) u v
  | 0, b, u, v => by
    simp [chainMatrix]
  | n + 1, b, u, v => by
    let eSplit : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun z => (z 0, Fin.tail z)
        left_inv := fun p => by simp
        right_inv := fun z => Fin.cons_self_tail z }
    rw [← eSplit.sum_comp, Fintype.sum_prod_type]
    have hterm (z₀ : α) (z' : Fin n → α) :
        (∏ j : Fin (n + 2),
          stepMatrix B (Bool.xor b (decide (Odd (j : ℕ))))
            (if _ : (j : ℕ) = 0 then u else (Fin.cons (α := fun _ => α) z₀ z') (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin (n + 1)))
            (if _ : (j : ℕ) = n + 1 then v else (Fin.cons (α := fun _ => α) z₀ z') (⟨(j : ℕ), by have := j.isLt; omega⟩ : Fin (n + 1)))) =
          stepMatrix B b u z₀ *
            ∏ i : Fin (n + 1),
              stepMatrix B (Bool.xor (!b) (decide (Odd (i : ℕ))))
                (if _ : (i : ℕ) = 0 then z₀ else z' ⟨(i : ℕ) - 1, by omega⟩)
                (if _ : (i : ℕ) = n then v else z' ⟨(i : ℕ), by omega⟩) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · simp
      · apply prod_congr rfl
        intro i _
        have hodd : Bool.xor b (decide (Odd ((i.succ : Fin (n + 2)) : ℕ))) =
            Bool.xor (!b) (decide (Odd (i : ℕ))) := by
          simp only [Fin.val_succ, Nat.odd_add_one, decide_not]
          cases b <;> cases decide (Odd (i : ℕ)) <;> rfl
        have hin :
            (if _ : ((i.succ : Fin (n + 2)) : ℕ) = 0 then u
              else (Fin.cons (α := fun _ => α) z₀ z') ⟨(i.succ : ℕ) - 1, by omega⟩) =
            (if _ : (i : ℕ) = 0 then z₀ else z' ⟨(i : ℕ) - 1, by omega⟩) := by
          rw [dite_eq_right (show (i.succ : ℕ) ≠ 0 by simp)]
          by_cases hi0 : (i : ℕ) = 0
          · rw [dite_eq_left hi0]
            have hidx : (⟨(i.succ : ℕ) - 1, by omega⟩ : Fin (n + 1)) = 0 := by
              ext; simp [hi0]
            rw [hidx, Fin.cons_zero]
          · rw [dite_eq_right hi0]
            have hidx : (⟨(i.succ : ℕ) - 1, by omega⟩ : Fin (n + 1)) =
                (⟨(i : ℕ) - 1, by omega⟩ : Fin n).succ := by
              ext; simp; omega
            rw [hidx, Fin.cons_succ]
        have hout :
            (if _ : ((i.succ : Fin (n + 2)) : ℕ) = n + 1 then v
              else (Fin.cons (α := fun _ => α) z₀ z') ⟨(i.succ : ℕ), by omega⟩) =
            (if _ : (i : ℕ) = n then v else z' ⟨(i : ℕ), by omega⟩) := by
          by_cases hin_eq : (i : ℕ) = n
          · have h1 : ((i.succ : Fin (n + 2)) : ℕ) = n + 1 := by simp [hin_eq]
            rw [dite_eq_left h1, dite_eq_left hin_eq]
          · have h1 : ((i.succ : Fin (n + 2)) : ℕ) ≠ n + 1 := by simp [hin_eq]
            rw [dite_eq_right h1, dite_eq_right hin_eq]
            have hidx : (⟨(i.succ : ℕ), by omega⟩ : Fin (n + 1)) =
                (⟨(i : ℕ), by omega⟩ : Fin n).succ := by
              ext; simp
            rw [hidx, Fin.cons_succ]
        rw [hodd, hin, hout]
    change _ = ∑ z₀ : α, stepMatrix B b u z₀ * chainMatrix B (!b) (n + 1) z₀ v
    refine sum_congr rfl fun z₀ _ => ?_
    rw [← sum_chain_contraction B n (!b) z₀ v, mul_sum]
    exact sum_congr rfl fun z' _ => hterm z₀ z'

private theorem pathWalk_pow_snd {k : ℕ} (σ τ : Equiv.Perm (Fin k))
    (x : Fin k × Bool) (r : ℕ) :
    (((pathWalk σ τ) ^ r) x).2 = Bool.xor x.2 (decide (Odd r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hstep (u : Fin k × Bool) : (pathWalk σ τ u).2 = !u.2 := by
      rcases u with ⟨t, _ | _⟩ <;> rfl
    simp only [hstep, ih, Nat.odd_add_one, decide_not]
    cases x.2 <;> cases decide (Odd r) <;> rfl

private def halfEdgePathMap {k : ℕ} (σ τ : Equiv.Perm (Fin k))
    (sjc : Σ s : PathSeeds σ τ, Fin (pathLen σ τ s.1) × Bool) : Fin k × Bool :=
  let u := ((pathWalk σ τ) ^ (sjc.2.1 : ℕ)) sjc.1.1.1
  if sjc.2.2 then edgeFlip (Fin k) u else u

private theorem halfEdgePathMap_bijective {k : ℕ} {σ τ : Equiv.Perm (Fin k)}
    (hp : (σ, τ) ∈ CoreDerangementPairs k) :
    Function.Bijective (halfEdgePathMap σ τ) := by
  have hinj : Function.Injective (halfEdgePathMap σ τ) := by
    rintro ⟨s₁, j₁, c₁⟩ ⟨s₂, j₂, c₂⟩ heq
    have hfst : pathEdgeEquiv hp ⟨s₁, j₁⟩ = pathEdgeEquiv hp ⟨s₂, j₂⟩ := by
      have hf := congrArg Prod.fst heq
      cases c₁ <;> cases c₂ <;> simpa [halfEdgePathMap, edgeFlip] using hf
    have hsj := (pathEdgeEquiv hp).injective hfst
    rcases Sigma.mk.inj_iff.mp hsj with ⟨rfl, hj⟩
    rcases eq_of_heq hj with rfl
    cases c₁ <;> cases c₂
    · rfl
    · exfalso; exact edgeFlip_ne_self _ heq.symm
    · exfalso; exact edgeFlip_ne_self _ heq
    · rfl
  refine ⟨hinj, Finite.injective_iff_surjective_of_equiv ?_ |>.mp hinj⟩
  exact (Equiv.sigmaProdDistrib (fun s : PathSeeds σ τ => Fin (pathLen σ τ s.1)) Bool).symm.trans
    ((pathEdgeEquiv hp).prodCongr (Equiv.refl Bool))

private def halfEdgePathEquiv {k : ℕ} {σ τ : Equiv.Perm (Fin k)}
    (hp : (σ, τ) ∈ CoreDerangementPairs k) :
    (Σ s : PathSeeds σ τ, Fin (pathLen σ τ s.1) × Bool) ≃ Fin k × Bool :=
  Equiv.ofBijective (halfEdgePathMap σ τ) (halfEdgePathMap_bijective hp)

private def HighInvariant (α : Type*) {k : ℕ} (π : Equiv.Perm (Fin k)) : Type _ :=
  {g : ↥(highSet π) → α // ∀ u, g (restrictHigh π u) = g u}

private instance {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Fintype (HighInvariant α π) :=
  inferInstanceAs (Fintype {g : ↥(highSet π) → α // ∀ u, g (restrictHigh π u) = g u})

private theorem card_highInvariant {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {π : Equiv.Perm (Fin k)} (hπ : ∀ t, π t ≠ t) :
    Fintype.card (HighInvariant α π) = (Fintype.card α) ^ highCycleCount π := by
  classical
  let g := restrictHigh π
  have hg : ∀ u, g u ≠ u := restrictHigh_ne_self hπ
  let blk (u : ↥(highSet π)) : g.cycleFactorsFinset :=
    ⟨g.cycleOf u, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
      (Equiv.Perm.mem_support.mpr (hg u))⟩
  have hsurj : Function.Surjective blk := by
    intro c
    obtain ⟨u, hu⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
    exact ⟨u, Subtype.ext ((g.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ c.property u).2 hu).symm⟩
  let r := hsurj.hasRightInverse.choose
  have hr : Function.RightInverse r blk := hsurj.hasRightInverse.choose_spec
  let E : (g.cycleFactorsFinset → α) ≃ HighInvariant α π :=
    { toFun := fun a => ⟨fun u => a (blk u), fun u =>
        congrArg a (Subtype.ext (Equiv.Perm.cycleOf_self_apply g u))⟩
      invFun := fun f c => f.1 (r c)
      left_inv := fun a => funext fun c => congrArg a (hr c)
      right_inv := fun f => by
        apply Subtype.ext
        funext u
        have hr' : g.cycleOf (r (blk u)) = g.cycleOf u := congrArg Subtype.val (hr (blk u))
        obtain ⟨m, hm⟩ :=
          ((Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support
            (Equiv.Perm.mem_support.mpr (hg (r (blk u))))
            (Equiv.Perm.mem_support.mpr (hg u))).2 hr').exists_nat_pow_eq
        have hinv (m : ℕ) (v : ↥(highSet π)) : f.1 ((g ^ m) v) = f.1 v := by
          induction m with
          | zero => rfl
          | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, f.2, ih]
        exact (hinv m (r (blk u))).symm.trans (congrArg f.1 hm) }
  have hcf : Fintype.card g.cycleFactorsFinset = highCycleCount π := by
    simp [highCycleCount, g, Equiv.Perm.cycleType_def]
  calc
    Fintype.card (HighInvariant α π) = Nat.card (HighInvariant α π) :=
      (Nat.card_eq_fintype_card).symm
    _ = Nat.card (g.cycleFactorsFinset → α) := Nat.card_congr E.symm
    _ = Fintype.card (g.cycleFactorsFinset → α) := Nat.card_eq_fintype_card
    _ = (Fintype.card α) ^ highCycleCount π := by rw [Fintype.card_fun, hcf]

private def highEndVal {α : Type*} {k : ℕ} {σ τ : Equiv.Perm (Fin k)}
    (hσ : ∀ t, σ t ≠ t) (hτ : ∀ t, τ t ≠ t)
    (xH : HighInvariant α σ) (yH : HighInvariant α τ)
    (u : ↥(HighEnds σ τ)) : α := by
  rcases u with ⟨⟨t, b⟩, hu⟩
  cases b
  · exact xH.1 ⟨t, mem_highSet.mpr ((isHighEnd_false_iff hσ t).mp (mem_HighEnds.mp hu))⟩
  · exact yH.1 ⟨t, mem_highSet.mpr ((isHighEnd_true_iff hτ t).mp (mem_HighEnds.mp hu))⟩

private theorem rookContraction_core_eq_chain {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) {k : ℕ} {σ τ : Equiv.Perm (Fin k)}
    (hp : (σ, τ) ∈ CoreDerangementPairs k)
    (hσ : ∀ t, σ t ≠ t) (hτ : ∀ t, τ t ≠ t) :
    rookContraction B σ τ =
      ∑ xH : HighInvariant α σ, ∑ yH : HighInvariant α τ,
        ∏ s : PathSeeds σ τ,
          chainMatrix B s.1.1.2 (pathLen σ τ s.1)
            (highEndVal hσ hτ xH yH s.1)
            (highEndVal hσ hτ xH yH
              (endPartner σ τ s.1)) := by
  classical
  let ψ := pathWalk σ τ
  let γ := degTwoGlue σ τ
  let eHP := halfEdgePathEquiv hp
  let ValidPair := {xy : (Fin k → α) × (Fin k → α) //
    (∀ t, xy.1 (σ t) = xy.1 t) ∧ (∀ t, xy.2 (τ t) = xy.2 t)}
  let Param := HighInvariant α σ × HighInvariant α τ ×
    (∀ s : PathSeeds σ τ, Fin (pathLen σ τ s.1 - 1) → α)
  let coordVal (P : Param) : (Σ s : PathSeeds σ τ, Fin (pathLen σ τ s.1) × Bool) → α :=
    fun ⟨s, j, c⟩ => if c then
      if hj : (j : ℕ) = pathLen σ τ s.1 - 1 then
        highEndVal hσ hτ P.1 P.2.1 (endPartner σ τ s.1)
      else
        P.2.2 s ⟨(j : ℕ), by have := j.isLt; omega⟩
    else
      if hj : (j : ℕ) = 0 then
        highEndVal hσ hτ P.1 P.2.1 s.1
      else
        P.2.2 s ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
  let buildFun (P : Param) (u : Fin k × Bool) : α := coordVal P (eHP.symm u)
  have hbuild_map (P : Param) (s : PathSeeds σ τ) (j : Fin (pathLen σ τ s.1)) (c : Bool) :
      buildFun P (halfEdgePathMap σ τ ⟨s, (j, c)⟩) = coordVal P ⟨s, (j, c)⟩ := by
    change coordVal P (eHP.symm (eHP ⟨s, (j, c)⟩)) = _
    rw [eHP.symm_apply_apply]
  have hlast_flip (s : PathSeeds σ τ) :
      edgeFlip (Fin k) (((pathWalk σ τ) ^ (pathLen σ τ s.1 - 1)) s.1.1) =
        (endPartner σ τ s.1).1 := by
    have hpos := pathLen_pos σ τ s.1
    have hlt : pathLen σ τ s.1 - 1 < 2 * pathLen σ τ s.1 := by omega
    rw [edgeFlip_pow_pathWalk_eq σ τ s.1 hlt,
      show 2 * pathLen σ τ s.1 - 1 - (pathLen σ τ s.1 - 1) = pathLen σ τ s.1 by omega]
    rfl
  have hhigh_val (P : Param) (u : ↥(HighEnds σ τ)) :
      buildFun P u.1 = highEndVal hσ hτ P.1 P.2.1 u := by
    obtain ⟨⟨s, b⟩, rfl⟩ := (pathSeedChart σ τ).surjective u
    cases b
    · have h0 : halfEdgePathMap σ τ ⟨s, (⟨0, pathLen_pos σ τ s.1⟩, false)⟩ = s.1.1 := by
        simp [halfEdgePathMap]
      change buildFun P s.1.1 = highEndVal hσ hτ P.1 P.2.1 s.1
      rw [← h0, hbuild_map]
      simp [coordVal]
    · have hpos := pathLen_pos σ τ s.1
      have hlast : halfEdgePathMap σ τ
          ⟨s, (⟨pathLen σ τ s.1 - 1, by omega⟩, true)⟩ = (endPartner σ τ s.1).1 := by
        simpa [halfEdgePathMap] using hlast_flip s
      change buildFun P (endPartner σ τ s.1).1 =
        highEndVal hσ hτ P.1 P.2.1 (endPartner σ τ s.1)
      rw [← hlast, hbuild_map]
      simp [coordVal]
  have hglue_inv (P : Param) (u : Fin k × Bool) :
      buildFun P (γ u) = buildFun P u := by
    obtain ⟨⟨s, j, c⟩, rfl⟩ := eHP.surjective u
    change buildFun P (γ (halfEdgePathMap σ τ ⟨s, (j, c)⟩)) =
      buildFun P (halfEdgePathMap σ τ ⟨s, (j, c)⟩)
    cases c
    · by_cases hj0 : (j : ℕ) = 0
      · have hu0 : halfEdgePathMap σ τ ⟨s, (j, false)⟩ = s.1.1 := by
          simp [halfEdgePathMap, hj0]
        rw [hu0, mem_HighEnds.mp s.1.2]
      · let prev : Fin (pathLen σ τ s.1) := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
        have hstep : γ (halfEdgePathMap σ τ ⟨s, (j, false)⟩) =
            halfEdgePathMap σ τ ⟨s, (prev, true)⟩ := by
          apply γ.injective
          rw [degTwoGlue_involutive]
          change halfEdgePathMap σ τ ⟨s, (j, false)⟩ =
            pathWalk σ τ (((pathWalk σ τ) ^ (prev : ℕ)) s.1.1)
          have hprev : (prev : ℕ) + 1 = (j : ℕ) := by dsimp [prev]; omega
          change ((pathWalk σ τ) ^ (j : ℕ)) s.1.1 = _
          rw [← Equiv.Perm.mul_apply, ← pow_succ', hprev]
        rw [hstep, hbuild_map, hbuild_map]
        have hprev_ne : (prev : ℕ) ≠ pathLen σ τ s.1 - 1 := by
          dsimp [prev]; have := j.isLt; omega
        simp [coordVal, hj0, hprev_ne, prev]
    · by_cases hjl : (j : ℕ) = pathLen σ τ s.1 - 1
      · have hul : halfEdgePathMap σ τ ⟨s, (j, true)⟩ = (endPartner σ τ s.1).1 := by
          simpa [halfEdgePathMap, hjl] using hlast_flip s
        rw [hul, mem_HighEnds.mp (endPartner σ τ s.1).2]
      · let nxt : Fin (pathLen σ τ s.1) := ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩
        have hstep : γ (halfEdgePathMap σ τ ⟨s, (j, true)⟩) =
            halfEdgePathMap σ τ ⟨s, (nxt, false)⟩ := by
          change pathWalk σ τ (((pathWalk σ τ) ^ (j : ℕ)) s.1.1) =
            ((pathWalk σ τ) ^ (nxt : ℕ)) s.1.1
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
        rw [hstep, hbuild_map, hbuild_map]
        simp [coordVal, hjl, nxt]
  have hvalid (P : Param) :
      (∀ t, buildFun P (σ t, false) = buildFun P (t, false)) ∧
        (∀ t, buildFun P (τ t, true) = buildFun P (t, true)) := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · by_cases ht : t ∈ highSet σ
      · have h1 : isHighEnd σ τ (t, false) := (isHighEnd_false_iff hσ t).mpr (mem_highSet.mp ht)
        have h2 : isHighEnd σ τ (σ t, false) :=
          (isHighEnd_false_iff hσ (σ t)).mpr (mem_highSet.mp (apply_mem_highSet σ ht))
        rw [hhigh_val P ⟨(σ t, false), mem_HighEnds.mpr h2⟩,
          hhigh_val P ⟨(t, false), mem_HighEnds.mpr h1⟩]
        simpa [highEndVal, restrictHigh] using P.1.2 ⟨t, ht⟩
      · have h2 : σ (σ t) = t := not_ne_iff.mp (by simpa [highSet] using ht)
        have hg : γ (t, false) = (σ t, false) := by simp [γ, degTwoGlue, h2]
        rw [← hg, hglue_inv]
    · by_cases ht : t ∈ highSet τ
      · have h1 : isHighEnd σ τ (t, true) := (isHighEnd_true_iff hτ t).mpr (mem_highSet.mp ht)
        have h2 : isHighEnd σ τ (τ t, true) :=
          (isHighEnd_true_iff hτ (τ t)).mpr (mem_highSet.mp (apply_mem_highSet τ ht))
        rw [hhigh_val P ⟨(τ t, true), mem_HighEnds.mpr h2⟩,
          hhigh_val P ⟨(t, true), mem_HighEnds.mpr h1⟩]
        simpa [highEndVal, restrictHigh] using P.2.1.2 ⟨t, ht⟩
      · have h2 : τ (τ t) = t := not_ne_iff.mp (by simpa [highSet] using ht)
        have hg : γ (t, true) = (τ t, true) := by simp [γ, degTwoGlue, h2]
        rw [← hg, hglue_inv]
  let paramEquiv : Param ≃ ValidPair :=
    { toFun := fun P => ⟨(fun t => buildFun P (t, false), fun t => buildFun P (t, true)),
        hvalid P⟩
      invFun := fun xy =>
        let f (u : Fin k × Bool) : α := if u.2 then xy.1.2 u.1 else xy.1.1 u.1
        (⟨fun u => xy.1.1 u.1, fun u => xy.2.1 u.1⟩,
         ⟨fun u => xy.1.2 u.1, fun u => xy.2.2 u.1⟩,
         fun s i => f (((pathWalk σ τ) ^ ((i : ℕ) + 1)) s.1.1))
      left_inv := fun P => by
        rcases P with ⟨xH, yH, z⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · apply Subtype.ext; funext u
          have hh : isHighEnd σ τ (u.1, false) :=
            (isHighEnd_false_iff hσ u.1).mpr (mem_highSet.mp u.2)
          simpa [highEndVal] using hhigh_val (xH, yH, z) ⟨(u.1, false), mem_HighEnds.mpr hh⟩
        · apply Subtype.ext; funext u
          have hh : isHighEnd σ τ (u.1, true) :=
            (isHighEnd_true_iff hτ u.1).mpr (mem_highSet.mp u.2)
          simpa [highEndVal] using hhigh_val (xH, yH, z) ⟨(u.1, true), mem_HighEnds.mpr hh⟩
        · funext s i
          let u := ((pathWalk σ τ) ^ ((i : ℕ) + 1)) s.1.1
          have huf : (if u.2 then buildFun (xH, yH, z) (u.1, true)
              else buildFun (xH, yH, z) (u.1, false)) = buildFun (xH, yH, z) u := by
            rcases u with ⟨t, _ | _⟩ <;> rfl
          change (if u.2 then buildFun (xH, yH, z) (u.1, true)
            else buildFun (xH, yH, z) (u.1, false)) = z s i
          rw [huf]
          let j : Fin (pathLen σ τ s.1) := ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
          have hj_map : halfEdgePathMap σ τ ⟨s, (j, false)⟩ = u := rfl
          rw [← hj_map, hbuild_map]
          simp [coordVal, j]
      right_inv := fun xy => by
        let f (u : Fin k × Bool) : α := if u.2 then xy.1.2 u.1 else xy.1.1 u.1
        let P₀ : Param :=
          (⟨fun u => xy.1.1 u.1, fun u => xy.2.1 u.1⟩,
           ⟨fun u => xy.1.2 u.1, fun u => xy.2.2 u.1⟩,
           fun s i => f (((pathWalk σ τ) ^ ((i : ℕ) + 1)) s.1.1))
        have hf_glue (u : Fin k × Bool) : f (γ u) = f u := by
          rcases u with ⟨t, _ | _⟩
          · have he : γ (t, false) = (degTwoPerm σ t, false) := rfl
            rw [he]
            change xy.1.1 (degTwoPerm σ t) = xy.1.1 t
            rw [degTwoPerm_apply]
            split
            · exact xy.2.1 t
            · rfl
          · have he : γ (t, true) = (degTwoPerm τ t, true) := rfl
            rw [he]
            change xy.1.2 (degTwoPerm τ t) = xy.1.2 t
            rw [degTwoPerm_apply]
            split
            · exact xy.2.2 t
            · rfl
        have hf_high (u : ↥(HighEnds σ τ)) : highEndVal hσ hτ P₀.1 P₀.2.1 u = f u.1 := by
          rcases u with ⟨⟨t, _ | _⟩, hu⟩ <;> rfl
        have hf_eq (u : Fin k × Bool) : buildFun P₀ u = f u := by
          obtain ⟨⟨s, j, c⟩, rfl⟩ := eHP.surjective u
          change buildFun P₀ (halfEdgePathMap σ τ ⟨s, (j, c)⟩) =
            f (halfEdgePathMap σ τ ⟨s, (j, c)⟩)
          rw [hbuild_map]
          cases c
          · by_cases hj0 : (j : ℕ) = 0
            · have hu0 : halfEdgePathMap σ τ ⟨s, (j, false)⟩ = s.1.1 := by
                simp [halfEdgePathMap, hj0]
              rw [hu0]
              simpa [coordVal, hj0] using hf_high s.1
            · have hex : ((j : ℕ) - 1) + 1 = (j : ℕ) := by omega
              simp [coordVal, hj0, P₀, halfEdgePathMap, hex]
          · by_cases hjl : (j : ℕ) = pathLen σ τ s.1 - 1
            · have hul : halfEdgePathMap σ τ ⟨s, (j, true)⟩ = (endPartner σ τ s.1).1 := by
                simpa [halfEdgePathMap, hjl] using hlast_flip s
              rw [hul]
              simpa [coordVal, hjl] using hf_high (endPartner σ τ s.1)
            · have hstep : ((pathWalk σ τ) ^ ((j : ℕ) + 1)) s.1.1 =
                  γ (halfEdgePathMap σ τ ⟨s, (j, true)⟩) := by
                rw [pow_succ', Equiv.Perm.mul_apply]
                rfl
              simpa [coordVal, hjl, P₀] using (congrArg f hstep).trans (hf_glue _)
        apply Subtype.ext
        apply Prod.ext
        · funext t; exact hf_eq (t, false)
        · funext t; exact hf_eq (t, true) }
  classical
  let H (xy : (Fin k → α) × (Fin k → α)) : ℝ :=
    if (∀ t, xy.1 (σ t) = xy.1 t) ∧ (∀ t, xy.2 (τ t) = xy.2 t) then
      ∏ t, B (xy.1 t) (xy.2 t) else 0
  have hH : rookContraction B σ τ = ∑ x, ∑ y, H (x, y) := by
    unfold rookContraction
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold H
    split <;> simp_all
  rw [hH]
  rw [← Fintype.sum_prod_type H]
  unfold H
  rw [← sum_filter, ← sum_subtype_eq_sum_filter, subtype_univ, ← paramEquiv.sum_comp]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro xH _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro yH _
  have hprod_eq (z : ∀ s : PathSeeds σ τ, Fin (pathLen σ τ s.1 - 1) → α) :
      (∏ t : Fin k, B ((paramEquiv (xH, yH, z)).1.1 t) ((paramEquiv (xH, yH, z)).1.2 t)) =
        ∏ s : PathSeeds σ τ, ∏ j : Fin (pathLen σ τ s.1),
          stepMatrix B (Bool.xor s.1.1.2 (decide (Odd (j : ℕ))))
            (if hj : (j : ℕ) = 0 then highEndVal hσ hτ xH yH s.1
              else z s ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩)
            (if hj' : (j : ℕ) = pathLen σ τ s.1 - 1 then
              highEndVal hσ hτ xH yH (endPartner σ τ s.1)
              else z s ⟨(j : ℕ), by have := j.isLt; omega⟩) := by
    let P : Param := (xH, yH, z)
    rw [← (pathEdgeEquiv hp).prod_comp, Fintype.prod_sigma]
    apply prod_congr rfl
    intro s _
    apply prod_congr rfl
    intro j _
    let u := ((pathWalk σ τ) ^ (j : ℕ)) s.1.1
    have hstep := stepMatrix_entry B (buildFun P) u
    have hfst : B ((paramEquiv P).1.1 (pathEdgeEquiv hp ⟨s, j⟩))
        ((paramEquiv P).1.2 (pathEdgeEquiv hp ⟨s, j⟩)) =
        B (buildFun P (u.1, false)) (buildFun P (u.1, true)) := rfl
    rw [hfst, hstep, pathWalk_pow_snd σ τ s.1.1 (j : ℕ)]
    have hin : buildFun P u =
        (if _ : (j : ℕ) = 0 then highEndVal hσ hτ xH yH s.1
          else z s ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩) := by
      have hm : u = halfEdgePathMap σ τ ⟨s, (j, false)⟩ := rfl
      rw [hm, hbuild_map]
      simp [coordVal, P]
    have hout : buildFun P (edgeFlip (Fin k) u) =
        (if _ : (j : ℕ) = pathLen σ τ s.1 - 1 then highEndVal hσ hτ xH yH (endPartner σ τ s.1)
          else z s ⟨(j : ℕ), by have := j.isLt; omega⟩) := by
      have hm : edgeFlip (Fin k) u = halfEdgePathMap σ τ ⟨s, (j, true)⟩ := rfl
      rw [hm, hbuild_map]
      simp [coordVal, P]
    rw [hin, hout]
  simp_rw [hprod_eq]
  let factors (s : PathSeeds σ τ) (zs : Fin (pathLen σ τ s.1 - 1) → α) : ℝ :=
    ∏ j : Fin (pathLen σ τ s.1),
      stepMatrix B (Bool.xor s.1.1.2 (decide (Odd (j : ℕ))))
        (if hj : (j : ℕ) = 0 then highEndVal hσ hτ xH yH s.1
          else zs ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩)
        (if hj : (j : ℕ) = pathLen σ τ s.1 - 1 then highEndVal hσ hτ xH yH (endPartner σ τ s.1)
          else zs ⟨(j : ℕ), by have := j.isLt; omega⟩)
  have hsum_factor := Fintype.prod_sum factors
  change (∑ z : ∀ s : PathSeeds σ τ, Fin (pathLen σ τ s.1 - 1) → α, ∏ s, factors s (z s)) = _
  rw [← hsum_factor]
  apply prod_congr rfl
  intro s _
  have hpos := pathLen_pos σ τ s.1
  let n := pathLen σ τ s.1 - 1
  have hn : n + 1 = pathLen σ τ s.1 := by omega
  let eFin : Fin (n + 1) ≃ Fin (pathLen σ τ s.1) := finCongr hn
  have hsum_s :
      (∑ zs : Fin n → α, ∏ j : Fin (pathLen σ τ s.1),
        stepMatrix B (Bool.xor s.1.1.2 (decide (Odd (j : ℕ))))
          (if _ : (j : ℕ) = 0 then highEndVal hσ hτ xH yH s.1
            else zs ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩)
          (if _ : (j : ℕ) = n then highEndVal hσ hτ xH yH (endPartner σ τ s.1)
            else zs ⟨(j : ℕ), by have := j.isLt; omega⟩)) =
      chainMatrix B s.1.1.2 (n + 1)
        (highEndVal hσ hτ xH yH s.1)
        (highEndVal hσ hτ xH yH (endPartner σ τ s.1)) := by
    rw [← sum_chain_contraction B n s.1.1.2]
    apply sum_congr rfl
    intro zs _
    rw [← eFin.prod_comp]
    apply prod_congr rfl
    intro j _
    rfl
  simpa only [hn] using hsum_s

private theorem chainMatrix_eq_pow_mul {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (hcomm : Commute B Bᵀ) :
    ∀ (m : ℕ) (b : Bool), ∃ a c : ℕ, a + c = m ∧ chainMatrix B b m = (Bᵀ) ^ a * B ^ c
  | 0, _ => ⟨0, 0, rfl, by simp [chainMatrix]⟩
  | m + 1, false => by
    obtain ⟨a, c, hac, ih⟩ := chainMatrix_eq_pow_mul B hcomm m true
    refine ⟨a, c + 1, by omega, ?_⟩
    change B * chainMatrix B true m = (Bᵀ) ^ a * B ^ (c + 1)
    rw [ih]
    have hc : B * (Bᵀ) ^ a = (Bᵀ) ^ a * B := (hcomm.pow_right a).eq
    rw [← mul_assoc, hc, mul_assoc, ← pow_succ']
  | m + 1, true => by
    obtain ⟨a, c, hac, ih⟩ := chainMatrix_eq_pow_mul B hcomm m false
    refine ⟨a + 1, c, by omega, ?_⟩
    change Bᵀ * chainMatrix B false m = (Bᵀ) ^ (a + 1) * B ^ c
    rw [ih, ← mul_assoc, ← pow_succ']

private theorem abs_rookContraction_core_le_of_chain {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) {M r : ℝ}
    (hchain : ∀ (b : Bool) (L : ℕ), 1 ≤ L → ∀ i j : α,
      |chainMatrix B b L i j| ≤ M * r ^ L)
    {k : ℕ} {σ τ : Equiv.Perm (Fin k)} (hp : (σ, τ) ∈ CoreDerangementPairs k) :
    |rookContraction B σ τ| ≤
      (Fintype.card α : ℝ) ^ (highCycleCount σ + highCycleCount τ) *
        M ^ corePathCount σ τ * r ^ k := by
  classical
  obtain ⟨hσ, hτ, _⟩ := (mem_filter.mp hp).2
  change ∀ t, σ t ≠ t at hσ
  change ∀ t, τ t ≠ t at hτ
  rw [rookContraction_core_eq_chain B hp hσ hτ]
  have hinner (xH : HighInvariant α σ) (yH : HighInvariant α τ) :
      |∏ s : PathSeeds σ τ,
          chainMatrix B s.1.1.2 (pathLen σ τ s.1)
            (highEndVal hσ hτ xH yH s.1)
            (highEndVal hσ hτ xH yH (endPartner σ τ s.1))| ≤
        M ^ corePathCount σ τ * r ^ k := by
    rw [Finset.abs_prod]
    calc
      (∏ s : PathSeeds σ τ,
          |chainMatrix B s.1.1.2 (pathLen σ τ s.1)
            (highEndVal hσ hτ xH yH s.1)
            (highEndVal hσ hτ xH yH (endPartner σ τ s.1))|) ≤
        ∏ s : PathSeeds σ τ, (M * r ^ pathLen σ τ s.1) := by
          apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          intro s _
          exact hchain s.1.1.2 (pathLen σ τ s.1) (pathLen_pos σ τ s.1) _ _
      _ = M ^ corePathCount σ τ * r ^ k := by
        rw [Finset.prod_mul_distrib, prod_const, card_univ, ← corePathCount,
          Finset.prod_pow_eq_pow_sum, sum_pathLen_eq hp]
  let factors (xH : HighInvariant α σ) (yH : HighInvariant α τ) :=
    ∏ s : PathSeeds σ τ, chainMatrix B s.1.1.2 (pathLen σ τ s.1)
      (highEndVal hσ hτ xH yH s.1) (highEndVal hσ hτ xH yH (endPartner σ τ s.1))
  calc
    |∑ xH, ∑ yH, factors xH yH| ≤ ∑ xH, |∑ yH, factors xH yH| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ xH, ∑ yH, |factors xH yH| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ _xH : HighInvariant α σ, ∑ _yH : HighInvariant α τ,
          (M ^ corePathCount σ τ * r ^ k) :=
      sum_le_sum fun xH _ => sum_le_sum fun yH _ => hinner xH yH
    _ = (Fintype.card α : ℝ) ^ (highCycleCount σ + highCycleCount τ) *
          M ^ corePathCount σ τ * r ^ k := by
      simp only [sum_const, card_univ, nsmul_eq_mul, card_highInvariant hσ, card_highInvariant hτ]
      push_cast
      rw [pow_add]
      ring

private theorem abs_centeredCirculant_chainMatrix_le {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.Nonempty)
    (hdense : (p : ℝ) ≤ 3 * S.card)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2)
    (b : Bool) {L : ℕ} (hL : 1 ≤ L) (i j : ZMod p) :
    |chainMatrix (centeredCirculant S) b L i j| ≤
      (8 / (p : ℝ)) * (1 / 2 : ℝ) ^ L := by
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hk_pos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  by_cases hL1 : L = 1
  · subst L
    have hentry : |chainMatrix (centeredCirculant S) b 1 i j| ≤ 2 / (p : ℝ) := by
      cases b
      · simpa [chainMatrix, stepMatrix] using centeredCirculant_entry_bound S hdense i j
      · simpa [chainMatrix, stepMatrix, Matrix.transpose_apply] using
          centeredCirculant_entry_bound S hdense j i
    refine hentry.trans ?_
    rw [pow_one, show (8 / (p : ℝ)) * (1 / 2 : ℝ) = 4 / (p : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hp_pos.le
  · have hL2 : 2 ≤ L := by omega
    obtain ⟨a, c, hac, hmat⟩ :=
      chainMatrix_eq_pow_mul (centeredCirculant S) (centeredCirculant_commute_transpose S) L b
    rw [hmat]
    have hpath := abs_centeredCirculant_path_le S hS a c (hac.symm ▸ hL2) hgap i j
    rw [hac] at hpath
    have hdiv : (p : ℝ) / S.card - 1 ≤ 2 := by
      have h3 : (p : ℝ) / S.card ≤ 3 := (div_le_iff₀ hk_pos).2 (by linarith)
      linarith
    refine hpath.trans ?_
    have hpow : (8 / (p : ℝ)) * (1 / 2 : ℝ) ^ L =
        2 * (1 / 2 : ℝ) ^ (L - 2) / (p : ℝ) := by
      conv_lhs => rw [show L = (L - 2) + 2 by omega, pow_add]
      ring
    rw [hpow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdiv (by positivity)) hp_pos.le

/-- Contraction bound for a core derangement pair on a middle-density binary circulant. -/
theorem abs_core_rookContraction_le {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.Nonempty)
    (hdense : (p : ℝ) ≤ 3 * S.card)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2)
    {k : ℕ} {σ τ : Equiv.Perm (Fin k)} (hp : (σ, τ) ∈ CoreDerangementPairs k) :
    |rookContraction (centeredCirculant S) σ τ| ≤
      (p : ℝ) ^ (highCycleCount σ + highCycleCount τ) /
        (p : ℝ) ^ corePathCount σ τ *
        8 ^ corePathCount σ τ * (1 / 2 : ℝ) ^ k := by
  have h := abs_rookContraction_core_le_of_chain (centeredCirculant S)
    (M := 8 / (p : ℝ)) (r := 1 / 2)
    (fun b L hL i j => abs_centeredCirculant_chainMatrix_le S hS hdense hgap b hL i j) hp
  refine h.trans_eq ?_
  rw [ZMod.card, div_pow]
  ring

end CoreContraction

end

end NemethSeberryShu
