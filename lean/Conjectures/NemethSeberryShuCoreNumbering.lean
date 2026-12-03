import Conjectures.NemethSeberryShuCoreCycleWords
import Conjectures.NemethSeberryShuCorePaths

/-! The high vertices are the cycles of the permutation of high half-edges. -/

open Finset

namespace NemethSeberryShu

noncomputable section

variable {k : ℕ} {σ τ : Equiv.Perm (Fin k)}

private def highLeft (hσ : ∀ t, σ t ≠ t) :
    ↥(highSet σ) ≃ {x : ↥(HighEnds σ τ) // x.1.2 = false} where
  toFun t := ⟨⟨(t, false), mem_HighEnds.mpr ((isHighEnd_false_iff hσ t).mpr (mem_highSet.mp t.2))⟩, rfl⟩
  invFun x := ⟨x.1.1.1, mem_highSet.mpr ((isHighEnd_false_iff (τ := τ) hσ x.1.1.1).mp (by
    exact (Prod.ext rfl x.2 : x.1.1 = (x.1.1.1, false)) ▸ mem_HighEnds.mp x.1.2))⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Subtype.ext (Prod.ext rfl x.2.symm))

private def highRight (hτ : ∀ t, τ t ≠ t) :
    ↥(highSet τ) ≃ {x : ↥(HighEnds σ τ) // x.1.2 = true} where
  toFun t := ⟨⟨(t, true), mem_HighEnds.mpr ((isHighEnd_true_iff hτ t).mpr (mem_highSet.mp t.2))⟩, rfl⟩
  invFun x := ⟨x.1.1.1, mem_highSet.mpr ((isHighEnd_true_iff (σ := σ) hτ x.1.1.1).mp (by
    exact (Prod.ext rfl x.2 : x.1.1 = (x.1.1.1, true)) ▸ mem_HighEnds.mp x.1.2))⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Subtype.ext (Prod.ext rfl x.2.symm))

/-- At each high half-edge, move one step in the order of its incident vertex. -/
def highVertexPerm (hσ : ∀ t, σ t ≠ t) (hτ : ∀ t, τ t ≠ t) : Equiv.Perm ↥(HighEnds σ τ) :=
  (restrictHigh σ).extendDomain (highLeft hσ) * (restrictHigh τ).extendDomain (highRight hτ)

private theorem highVertexPerm_left (hσ : ∀ t, σ t ≠ t) (hτ : ∀ t, τ t ≠ t)
    (x : ↥(HighEnds σ τ)) (hx : x.1.2 = false) :
    (highVertexPerm hσ hτ x).1 = (σ x.1.1, false) := by
  let t := (highLeft (τ := τ) hσ).symm ⟨x, hx⟩
  have ht : ((highLeft (τ := τ) hσ t).1 : ↥(HighEnds σ τ)) = x :=
    congrArg Subtype.val ((highLeft (τ := τ) hσ).apply_symm_apply ⟨x, hx⟩)
  rw [highVertexPerm, Equiv.Perm.mul_apply,
    Equiv.Perm.extendDomain_apply_not_subtype (restrictHigh τ) (highRight (σ := σ) hτ)
      (b := x) (by simp [hx]), ← ht,
    Equiv.Perm.extendDomain_apply_image]
  rfl

private theorem highVertexPerm_right (hσ : ∀ t, σ t ≠ t) (hτ : ∀ t, τ t ≠ t)
    (x : ↥(HighEnds σ τ)) (hx : x.1.2 = true) :
    (highVertexPerm hσ hτ x).1 = (τ x.1.1, true) := by
  let t := (highRight (σ := σ) hτ).symm ⟨x, hx⟩
  have ht : ((highRight (σ := σ) hτ t).1 : ↥(HighEnds σ τ)) = x :=
    congrArg Subtype.val ((highRight (σ := σ) hτ).apply_symm_apply ⟨x, hx⟩)
  rw [highVertexPerm, Equiv.Perm.mul_apply, ← ht, Equiv.Perm.extendDomain_apply_image,
    Equiv.Perm.extendDomain_apply_not_subtype (restrictHigh σ) (highLeft (τ := τ) hσ)
      (b := (highRight (σ := σ) hτ (restrictHigh τ t)).1) (by change true ≠ false; decide)]
  rfl

theorem highVertexPerm_apply (hσ : ∀ t, σ t ≠ t) (hτ : ∀ t, τ t ≠ t)
    (x : ↥(HighEnds σ τ)) :
    (highVertexPerm hσ hτ x).1 = ((if x.1.2 then τ else σ) x.1.1, x.1.2) := by
  cases hx : x.1.2
  · simpa [hx] using highVertexPerm_left hσ hτ x hx
  · simpa [hx] using highVertexPerm_right hσ hτ x hx

theorem highVertexPerm_ne_self (hσ : ∀ t, σ t ≠ t) (hτ : ∀ t, τ t ≠ t)
    (x : ↥(HighEnds σ τ)) : highVertexPerm hσ hτ x ≠ x := by
  intro h
  have he := congrArg (fun y : ↥(HighEnds σ τ) => y.1.1) h
  change (highVertexPerm hσ hτ x).1.1 = x.1.1 at he
  rw [highVertexPerm_apply] at he
  cases hx : x.1.2
  · exact hσ _ (by simpa [hx] using he)
  · exact hτ _ (by simpa [hx] using he)

theorem card_highVertexPerm_cycles (hσ : ∀ t, σ t ≠ t) (hτ : ∀ t, τ t ≠ t) :
    Fintype.card ↥((highVertexPerm hσ hτ).cycleFactorsFinset) =
      highCycleCount σ + highCycleCount τ := by
  classical
  have hd : ((restrictHigh σ).extendDomain (highLeft (τ := τ) hσ)).Disjoint
      ((restrictHigh τ).extendDomain (highRight (σ := σ) hτ)) := by
    intro x
    cases hx : x.1.2
    · right
      exact Equiv.Perm.extendDomain_apply_not_subtype _ _ (show x.1.2 ≠ true by simp [hx])
    · left
      exact Equiv.Perm.extendDomain_apply_not_subtype _ _ (show x.1.2 ≠ false by simp [hx])
  rw [Fintype.card_coe, ← show (highVertexPerm hσ hτ).cycleType.card =
    (highVertexPerm hσ hτ).cycleFactorsFinset.card from Multiset.card_map ..]
  rw [highVertexPerm, hd.cycleType_mul, Equiv.Perm.cycleType_extendDomain,
    Equiv.Perm.cycleType_extendDomain, Multiset.card_add]
  rfl

end

end NemethSeberryShu
