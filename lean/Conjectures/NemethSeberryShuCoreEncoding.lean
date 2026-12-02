import Conjectures.NemethSeberryShuCoreCountBounds

/-! The finite data counted by the numbered-core bound. -/

open Finset

namespace NemethSeberryShu

/-- Degrees in vertex order, vertex colors, the matching of high stubs, path lengths,
and the permutation of the edge labels read in path order. -/
abbrev NumberedCoreCode (e v k L : ℕ) :=
  Composition (2 * e) × (Fin v → Bool) × RookPairing (Fin (2 * e)) ×
    {f : Fin e → Fin L // (∑ i, ((f i : ℕ) + 1)) = k} × Equiv.Perm (Fin k)

/-- The smaller stub in each pair gives a fixed orientation determined by the code. -/
abbrev NumberedPairingSeeds {e : ℕ} (matching : RookPairing (Fin (2 * e))) :=
  {i : Fin (2 * e) // i < matching.1 i}

private def numberedPairingChart {e : ℕ} (matching : RookPairing (Fin (2 * e))) :
    NumberedPairingSeeds matching × Bool ≃ Fin (2 * e) where
  toFun x := if x.2 then matching.1 x.1.1 else x.1.1
  invFun i := if h : i < matching.1 i then (⟨i, h⟩, false)
    else (⟨matching.1 i, by
      rw [matching.2.1 i]
      exact lt_of_le_of_ne (le_of_not_gt h) (matching.2.2 i)⟩, true)
  left_inv := by
    rintro ⟨⟨i, hi⟩, _ | _⟩
    · simp [hi]
    · have hn : ¬matching.1 i < i := not_lt_of_ge hi.le
      simp [matching.2.1 i, hn]
  right_inv := by
    intro i
    by_cases hi : i < matching.1 i
    · simp [hi]
    · simp [hi, matching.2.1 i]

/-- There is one oriented path per pair of numbered stubs. -/
noncomputable def numberedPairingOrder {e : ℕ} (matching : RookPairing (Fin (2 * e))) :
    Fin e ≃ NumberedPairingSeeds matching := by
  apply Fintype.equivOfCardEq
  have hcard := Fintype.card_congr (numberedPairingChart matching)
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  rw [Fintype.card_fin]
  omega

/-- Every stub is either the smaller stub of a numbered path or its partner. -/
theorem numberedPairingOrder_cover {e : ℕ} (matching : RookPairing (Fin (2 * e))) (j : Fin (2 * e)) :
    ∃ i : Fin e, j = (numberedPairingOrder matching i).1 ∨
      j = matching.1 (numberedPairingOrder matching i).1 := by
  obtain ⟨⟨s, b⟩, hs⟩ := (numberedPairingChart matching).surjective j
  obtain ⟨i, hi⟩ := (numberedPairingOrder matching).surjective s
  refine ⟨i, ?_⟩
  rw [hi]
  cases b
  · exact Or.inl hs.symm
  · exact Or.inr hs.symm

/-- An injective numbered encoding gives the cardinal hypothesis in
`sum_numbered_core_count_le`. The type of numberings contributes the vertex factorial. -/
theorem card_mul_factorial_le_of_core_encoding {Core : Type*} [Fintype Core]
    {HighVertices : Core → Type*} [∀ c, Fintype (HighVertices c)] {e v k L : ℕ}
    (hv : ∀ c, Fintype.card (HighVertices c) = v)
    (encode : (Σ c : Core, Fin v ≃ HighVertices c) ↪ NumberedCoreCode e v k L) :
    Fintype.card Core * v.factorial ≤
      Fintype.card (Composition (2 * e)) * 2 ^ v * Fintype.card (RookPairing (Fin (2 * e))) *
        (univ.filter fun f : Fin e → Fin L => (∑ i, ((f i : ℕ) + 1)) = k).card * k.factorial := by
  classical
  have hn : Fintype.card (Σ c : Core, Fin v ≃ HighVertices c) = Fintype.card Core * v.factorial := by
    rw [Fintype.card_sigma]
    have he (c : Core) : Fintype.card (Fin v ≃ HighVertices c) = v.factorial := by
      let equ := Fintype.equivOfCardEq (show Fintype.card (Fin v) =
        Fintype.card (HighVertices c) by simp [hv c])
      rw [Fintype.card_equiv equ, Fintype.card_fin]
    simp [he]
  let lengths := (univ.filter fun f : Fin e → Fin L => (∑ i, ((f i : ℕ) + 1)) = k)
  have hlengths : Fintype.card {f : Fin e → Fin L // (∑ i, ((f i : ℕ) + 1)) = k} = lengths.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp [lengths])
  have hc := Fintype.card_le_of_injective encode encode.injective
  rw [hn] at hc
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_perm, hlengths, mul_assoc] using hc

end NemethSeberryShu
