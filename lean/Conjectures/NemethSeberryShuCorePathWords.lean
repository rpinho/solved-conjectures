import Conjectures.NemethSeberryShuCoreEncoding
import Conjectures.NemethSeberryShuCoreReconstruction
import Mathlib.Data.Fin.Rev

/-! Read each path from its smaller numbered stub, in a fixed order of the matched pairs. -/

open Finset

namespace NemethSeberryShu

noncomputable section

variable {k e : ℕ} {σ τ : Equiv.Perm (Fin k)}

/-- The pairing written in stub numbers. -/
def coreStubMatching (chart : Fin (2 * e) ≃ ↥(HighEnds σ τ)) : RookPairing (Fin (2 * e)) :=
  ⟨chart.trans ((endPartner σ τ).trans chart.symm), by
    intro i
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
      congrArg chart.symm (endPartner_involutive σ τ (chart i)), by
    intro i hi
    exact endPartner_ne_self σ τ (chart i) (by
      simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using congrArg chart hi)⟩

@[simp]
theorem coreStubMatching_apply (chart : Fin (2 * e) ≃ ↥(HighEnds σ τ)) (i : Fin (2 * e)) :
    chart ((coreStubMatching chart).1 i) = endPartner σ τ (chart i) := by
  simp [coreStubMatching]

/-- The numbered stub at the start of path `i`, computable from just the matching. -/
def numberedPathStub {e : ℕ} (matching : RookPairing (Fin (2 * e))) (i : Fin e) : Fin (2 * e) :=
  (numberedPairingOrder matching i).1

/-- Traversal starts at the endpoint having smaller stub number. -/
def numberedPathStart (chart : Fin (2 * e) ≃ ↥(HighEnds σ τ)) (i : Fin e) : ↥(HighEnds σ τ) :=
  chart (numberedPathStub (coreStubMatching chart) i)

private theorem numberedPathStart_small (chart : Fin (2 * e) ≃ ↥(HighEnds σ τ)) (i : Fin e) :
    chart.symm (numberedPathStart chart i) < chart.symm (endPartner σ τ (numberedPathStart chart i)) := by
  simpa [numberedPathStart, numberedPathStub, coreStubMatching] using
    (numberedPairingOrder (coreStubMatching chart) i).2

/-- The chart entry of an endpoint determines the canonical path and its orientation. -/
def numberedPathChoice (chart : Fin (2 * e) ≃ ↥(HighEnds σ τ)) (i : Fin e) : PathSeeds σ τ × Bool :=
  (pathSeedChart σ τ).symm (numberedPathStart chart i)

theorem numberedPathChoice_start (chart : Fin (2 * e) ≃ ↥(HighEnds σ τ)) (i : Fin e) :
    numberedPathStart chart i = if (numberedPathChoice chart i).2 then
      endPartner σ τ (numberedPathChoice chart i).1.1 else (numberedPathChoice chart i).1.1 := by
  exact ((pathSeedChart σ τ).apply_symm_apply (numberedPathStart chart i)).symm

private theorem numberedPathChoice_injective (chart : Fin (2 * e) ≃ ↥(HighEnds σ τ)) :
    Function.Injective (fun i => (numberedPathChoice chart i).1) := by
  intro i j h
  change (numberedPathChoice chart i).1 = (numberedPathChoice chart j).1 at h
  have hi := numberedPathChoice_start chart i
  have hj := numberedPathChoice_start chart j
  have hends : numberedPathStart chart i = numberedPathStart chart j ∨
      numberedPathStart chart i = endPartner σ τ (numberedPathStart chart j) := by
    simp only [hi, hj, h]
    cases (numberedPathChoice chart i).2 <;> cases (numberedPathChoice chart j).2
    · exact Or.inl rfl
    · exact Or.inr (endPartner_involutive σ τ _).symm
    · exact Or.inr rfl
    · exact Or.inl rfl
  rcases hends with heq | heq
  · exact (numberedPairingOrder (coreStubMatching chart)).injective
      (Subtype.ext (chart.injective heq))
  · have hs := numberedPathStart_small chart i
    rw [heq, endPartner_involutive] at hs
    exact (asymm hs (numberedPathStart_small chart j)).elim

/-- Numbered paths are a reordering of the canonical paths. -/
def numberedPathOrder (chart : Fin (2 * e) ≃ ↥(HighEnds σ τ)) : Fin e ≃ PathSeeds σ τ := by
  refine Equiv.ofBijective (fun i => (numberedPathChoice chart i).1) ⟨numberedPathChoice_injective chart, ?_⟩
  have hc := Fintype.card_congr chart
  rw [Fintype.card_fin, Fintype.card_coe, card_HighEnds_eq_two_mul_corePathCount] at hc
  have he : Fintype.card (Fin e) = Fintype.card (PathSeeds σ τ) := by
    rw [Fintype.card_fin, ← corePathCount]
    omega
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨numberedPathChoice_injective chart, he⟩ |>.2

@[simp]
theorem numberedPathOrder_apply (chart : Fin (2 * e) ≃ ↥(HighEnds σ τ)) (i : Fin e) :
    numberedPathOrder chart i = (numberedPathChoice chart i).1 := rfl

theorem numberedPathLen_eq (chart : Fin (2 * e) ≃ ↥(HighEnds σ τ)) (i : Fin e) :
    pathLen σ τ (numberedPathStart chart i) = pathLen σ τ (numberedPathOrder chart i).1 := by
  rw [numberedPathOrder_apply, numberedPathChoice_start chart i]
  split <;> simp [pathLen_endPartner]

private def numberedPathPosition (chart : Fin (2 * e) ≃ ↥(HighEnds σ τ)) (i : Fin e) :
    Fin (pathLen σ τ (numberedPathStart chart i)) ≃ Fin (pathLen σ τ (numberedPathOrder chart i).1) :=
  (if (numberedPathChoice chart i).2 then Fin.revPerm else Equiv.refl _).trans
    (finCongr (numberedPathLen_eq chart i))

/-- The slots of the numbered, oriented paths biject with the original edge labels. -/
def numberedPathEdges (chart : Fin (2 * e) ≃ ↥(HighEnds σ τ))
    (hp : (σ, τ) ∈ CoreDerangementPairs k) :
    (Σ i : Fin e, Fin (pathLen σ τ (numberedPathStart chart i))) ≃ Fin k :=
  (Equiv.sigmaCongr (numberedPathOrder chart) (numberedPathPosition chart)).trans (pathEdgeEquiv hp)

@[simp]
theorem numberedPathEdges_apply (chart : Fin (2 * e) ≃ ↥(HighEnds σ τ))
    (hp : (σ, τ) ∈ CoreDerangementPairs k) (i : Fin e)
    (j : Fin (pathLen σ τ (numberedPathStart chart i))) :
    numberedPathEdges chart hp ⟨i, j⟩ =
      (((pathWalk σ τ) ^ j.val) (numberedPathStart chart i).1).1 := by
  change pathEdgeEquiv hp ⟨numberedPathOrder chart i, numberedPathPosition chart i j⟩ = _
  rw [pathEdgeEquiv_apply]
  have hstart := numberedPathChoice_start chart i
  have hlen := numberedPathLen_eq chart i
  have hj := j.isLt
  rw [numberedPathOrder_apply] at hlen
  cases hr : (numberedPathChoice chart i).2
  · have hs : numberedPathStart chart i = (numberedPathChoice chart i).1.1 := by
      simpa [hr] using hstart
    simp [numberedPathPosition, hr, hs]
    rfl
  · have hs : numberedPathStart chart i = endPartner σ τ (numberedPathChoice chart i).1.1 := by
      simpa [hr] using hstart
    have hr' : j.val < pathLen σ τ (numberedPathChoice chart i).1.1 := by
      rw [← hlen]
      exact hj
    have hlabel := pathLabel_endPartner σ τ (numberedPathChoice chart i).1.1 hr'
    have hpos : (numberedPathPosition chart i j).val = (j.rev : ℕ) := by
      unfold numberedPathPosition
      rw [ite_eq_left hr]
      rfl
    have hindex : (numberedPathPosition chart i j).val =
        pathLen σ τ (numberedPathChoice chart i).1.1 - 1 - j.val := by
      rw [hpos, Fin.val_rev]
      omega
    rw [hindex]
    simpa only [numberedPathOrder_apply, hs] using hlabel.symm

theorem numberedPathLen_sum (chart : Fin (2 * e) ≃ ↥(HighEnds σ τ))
    (hp : (σ, τ) ∈ CoreDerangementPairs k) :
    (∑ i : Fin e, pathLen σ τ (numberedPathStart chart i)) = k := by
  have hc := Fintype.card_congr (numberedPathEdges chart hp)
  simpa only [Fintype.card_sigma, Fintype.card_fin] using hc

end

end NemethSeberryShu
