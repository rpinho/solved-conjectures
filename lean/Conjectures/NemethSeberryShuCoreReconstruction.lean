import Conjectures.NemethSeberryShuCorePaths

/-! Recovery of the degree-two transpositions from oriented path data. -/

namespace NemethSeberryShu

private theorem pathWalk_pow_snd_eq {k : ℕ} (σ τ : Equiv.Perm (Fin k))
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

private theorem glue_step {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (x : Fin k × Bool) (r : ℕ) :
    degTwoGlue σ τ (edgeFlip (Fin k) (((pathWalk σ τ) ^ r) x)) =
      ((pathWalk σ τ) ^ (r + 1)) x := by
  rw [pow_succ', Equiv.Perm.mul_apply]
  rfl

private theorem glue_last {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (s : ↥(HighEnds σ τ)) :
    isHighEnd σ τ (edgeFlip (Fin k) (((pathWalk σ τ) ^ (pathLen σ τ s - 1)) s.1)) := by
  have hlen := pathLen_pos σ τ s
  have hflip := edgeFlip_pow_pathWalk_eq σ τ s (j := pathLen σ τ s - 1) (by omega)
  rw [hflip, show 2 * pathLen σ τ s - 1 - (pathLen σ τ s - 1) = pathLen σ τ s by omega]
  exact mem_HighEnds.mp (endPartner σ τ s).2

/-- Traversing from the other endpoint reverses the edge labels of a path. -/
theorem pathLabel_endPartner {k : ℕ} (σ τ : Equiv.Perm (Fin k))
    (s : ↥(HighEnds σ τ)) {r : ℕ} (hr : r < pathLen σ τ s) :
    (((pathWalk σ τ) ^ r) (endPartner σ τ s).1).1 =
      (((pathWalk σ τ) ^ (pathLen σ τ s - 1 - r)) s.1).1 := by
  have h := edgeFlip_pow_pathWalk_eq σ τ s (j := pathLen σ τ s + r) (by omega)
  rw [show 2 * pathLen σ τ s - 1 - (pathLen σ τ s + r) = pathLen σ τ s - 1 - r by omega] at h
  have hf := congrArg Prod.fst h
  rw [endPartner_apply_val, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm r]
  exact hf

/-- Choosing either endpoint of every path still gives a covering of the edge labels. -/
theorem orientedPathLabels_cover {k : ℕ} {σ τ : Equiv.Perm (Fin k)}
    (hp : (σ, τ) ∈ CoreDerangementPairs k) (reverse : PathSeeds σ τ → Bool)
    (t : Fin k) :
    ∃ (s : PathSeeds σ τ) (r : ℕ),
      let start := if reverse s then endPartner σ τ s.1 else s.1
      r < pathLen σ τ start ∧ (((pathWalk σ τ) ^ r) start.1).1 = t := by
  obtain ⟨⟨s, j⟩, h⟩ := (pathEdgeEquiv hp).surjective t
  have hj : (j : ℕ) < pathLen σ τ s.1 := j.isLt
  rw [pathEdgeEquiv_apply] at h
  cases hrev : reverse s
  · exact ⟨s, j, by simpa [hrev] using And.intro hj h⟩
  · let r := pathLen σ τ s.1 - 1 - (j : ℕ)
    have hr : r < pathLen σ τ s.1 := by dsimp [r]; omega
    refine ⟨s, r, ?_⟩
    have hindex : pathLen σ τ s.1 - 1 - r = (j : ℕ) := by dsimp [r]; omega
    simpa [hrev, pathLen_endPartner] using And.intro hr
      ((pathLabel_endPartner σ τ s.1 hr).trans (by rw [hindex]; exact h))

/-- The starting color and ordered edge labels of paths covering the edges determine
all degree-two transpositions. A path may be oriented from either high endpoint. -/
theorem degTwoGlue_eq_of_oriented_paths {k : ℕ} {σ₁ τ₁ σ₂ τ₂ : Equiv.Perm (Fin k)} {ι : Type*}
    (start₁ : ι → ↥(HighEnds σ₁ τ₁)) (start₂ : ι → ↥(HighEnds σ₂ τ₂))
    (hlen : ∀ s, pathLen σ₁ τ₁ (start₁ s) = pathLen σ₂ τ₂ (start₂ s))
    (hcolor : ∀ s, (start₁ s).1.2 = (start₂ s).1.2)
    (hlabels : ∀ s (r : ℕ), r < pathLen σ₁ τ₁ (start₁ s) →
      (((pathWalk σ₁ τ₁) ^ r) (start₁ s).1).1 =
        (((pathWalk σ₂ τ₂) ^ r) (start₂ s).1).1)
    (hcover : ∀ t : Fin k, ∃ (s : ι) (r : ℕ), r < pathLen σ₁ τ₁ (start₁ s) ∧
      (((pathWalk σ₁ τ₁) ^ r) (start₁ s).1).1 = t) :
    degTwoGlue σ₁ τ₁ = degTwoGlue σ₂ τ₂ := by
  apply Equiv.ext
  intro u
  obtain ⟨s, r, hr, hu⟩ := hcover u.1
  let x₁ (j : ℕ) := ((pathWalk σ₁ τ₁) ^ j) (start₁ s).1
  let x₂ (j : ℕ) := ((pathWalk σ₂ τ₂) ^ j) (start₂ s).1
  have hsame (j : ℕ) (hj : j < pathLen σ₁ τ₁ (start₁ s)) : x₁ j = x₂ j := by
    refine Prod.ext (hlabels s j hj) ?_
    dsimp only [x₁, x₂]
    rw [pathWalk_pow_snd_eq, pathWalk_pow_snd_eq, hcolor]
  have hrel : u = x₁ r ∨ u = edgeFlip (Fin k) (x₁ r) := by
    by_cases hb : u.2 = (x₁ r).2
    · exact Or.inl (Prod.ext hu.symm hb)
    · refine Or.inr (Prod.ext hu.symm ?_)
      change u.2 = !(x₁ r).2
      cases h₁ : u.2 <;> cases h₂ : (x₁ r).2 <;> simp_all
  rcases hrel with hforward | hbackward
  · rw [hforward]
    by_cases hr0 : r = 0
    · subst r
      have ha := mem_HighEnds.mp (start₁ s).2
      have hb := mem_HighEnds.mp (start₂ s).2
      change degTwoGlue σ₁ τ₁ (start₁ s).1 = degTwoGlue σ₂ τ₂ (start₁ s).1
      rw [ha, show (start₁ s).1 = (start₂ s).1 by simpa [x₁, x₂] using hsame 0 hr, hb]
    · have hpred : r - 1 + 1 = r := by omega
      have hg₁ : degTwoGlue σ₁ τ₁ (x₁ r) = edgeFlip (Fin k) (x₁ (r - 1)) := by
        have h := (glue_step σ₁ τ₁ (start₁ s).1 (r - 1)).trans (congrArg x₁ hpred)
        exact (congrArg (degTwoGlue σ₁ τ₁) h.symm).trans (degTwoGlue_involutive σ₁ τ₁ _)
      have hg₂ : degTwoGlue σ₂ τ₂ (x₂ r) = edgeFlip (Fin k) (x₂ (r - 1)) := by
        have h := (glue_step σ₂ τ₂ (start₂ s).1 (r - 1)).trans (congrArg x₂ hpred)
        exact (congrArg (degTwoGlue σ₂ τ₂) h.symm).trans (degTwoGlue_involutive σ₂ τ₂ _)
      rw [hg₁, hsame r hr, hg₂, hsame (r - 1) (by omega)]
  · rw [hbackward]
    by_cases hnext : r + 1 < pathLen σ₁ τ₁ (start₁ s)
    · calc
        _ = x₁ (r + 1) := glue_step σ₁ τ₁ _ _
        _ = x₂ (r + 1) := hsame _ hnext
        _ = degTwoGlue σ₂ τ₂ (edgeFlip (Fin k) (x₂ r)) := (glue_step σ₂ τ₂ _ _).symm
        _ = _ := by rw [← hsame r hr]
    · have hlast₁ : r = pathLen σ₁ τ₁ (start₁ s) - 1 := by omega
      have hlast₂ : r = pathLen σ₂ τ₂ (start₂ s) - 1 := by rw [← hlen]; exact hlast₁
      have ha : isHighEnd σ₁ τ₁ (edgeFlip (Fin k) (x₁ r)) := by
        rw [hlast₁]
        exact glue_last σ₁ τ₁ _
      have hb : isHighEnd σ₂ τ₂ (edgeFlip (Fin k) (x₂ r)) := by
        rw [hlast₂]
        exact glue_last σ₂ τ₂ _
      rw [ha, hsame r hr, hb]

end NemethSeberryShu
