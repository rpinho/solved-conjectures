import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.SplitLengths
import Mathlib.Combinatorics.Enumerative.Composition

/-! Recover cyclic orders from consecutive blocks in the encoding of numbered vertices. -/

open Finset

namespace NemethSeberryShu

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem cycleFactor_isCycle {g : Equiv.Perm α} (c : g.cycleFactorsFinset) :
    (c : Equiv.Perm α).IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1

private def cycleWord {g : Equiv.Perm α} (c : g.cycleFactorsFinset) : List α :=
  (c : Equiv.Perm α).toList (cycleFactor_isCycle c).nonempty_support.choose

private theorem cycleWord_nodup {g : Equiv.Perm α} (c : g.cycleFactorsFinset) :
    (cycleWord c).Nodup := Equiv.Perm.nodup_toList _ _

private theorem cycleWord_formPerm {g : Equiv.Perm α} (c : g.cycleFactorsFinset) :
    (cycleWord c).formPerm = (c : Equiv.Perm α) := by
  rw [cycleWord, Equiv.Perm.formPerm_toList,
    (cycleFactor_isCycle c).cycleOf_eq
      (Equiv.Perm.mem_support.mp (cycleFactor_isCycle c).nonempty_support.choose_spec)]

private theorem mem_cycleWord {g : Equiv.Perm α} (c : g.cycleFactorsFinset) (x : α) :
    x ∈ cycleWord c ↔ x ∈ (c : Equiv.Perm α).support := by
  rw [cycleWord, Equiv.Perm.mem_toList_iff, ← Equiv.Perm.mem_support_cycleOf_iff,
    (cycleFactor_isCycle c).cycleOf_eq
      (Equiv.Perm.mem_support.mp (cycleFactor_isCycle c).nonempty_support.choose_spec)]

/-- Read each numbered cycle from one chosen edge, in its given cyclic order. -/
def numberedCycleWords (g : Equiv.Perm α) {v : ℕ} (order : Fin v ≃ g.cycleFactorsFinset) :
    List (List α) := List.ofFn fun i => cycleWord (order i)

theorem numberedCycleWords_length (g : Equiv.Perm α) {v : ℕ}
    (order : Fin v ≃ g.cycleFactorsFinset) : (numberedCycleWords g order).length = v := by
  simp [numberedCycleWords]

theorem numberedCycleWords_get_formPerm (g : Equiv.Perm α) {v : ℕ}
    (order : Fin v ≃ g.cycleFactorsFinset) (i : Fin v) :
    ((numberedCycleWords g order)[i.val]'(by rw [numberedCycleWords_length]; exact i.isLt)).formPerm =
      (order i : Equiv.Perm α) := by
  simpa [numberedCycleWords] using cycleWord_formPerm (order i)

theorem numberedCycleWords_flatten_nodup (g : Equiv.Perm α) {v : ℕ}
    (order : Fin v ≃ g.cycleFactorsFinset) : (numberedCycleWords g order).flatten.Nodup := by
  rw [numberedCycleWords, List.nodup_flatten, List.pairwise_ofFn]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact cycleWord_nodup (order i)
  · intro i j hij
    rw [List.disjoint_left]
    intro x hi hj
    have hc : (order i : Equiv.Perm α) ≠ (order j : Equiv.Perm α) :=
      fun h => hij.ne (order.injective (Subtype.ext h))
    have hd := Equiv.Perm.disjoint_iff_disjoint_support.mp
      (g.cycleFactorsFinset_pairwise_disjoint (order i).2 (order j).2 hc)
    exact Finset.disjoint_left.mp hd ((mem_cycleWord (order i) x).mp hi)
      ((mem_cycleWord (order j) x).mp hj)

theorem mem_numberedCycleWords_flatten (g : Equiv.Perm α) {v : ℕ}
    (order : Fin v ≃ g.cycleFactorsFinset) (x : α) :
    x ∈ (numberedCycleWords g order).flatten ↔ x ∈ g.support := by
  rw [Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset, List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hx⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact ⟨order i, (order i).2, (mem_cycleWord (order i) x).mp hx⟩
  · rintro ⟨c, hc, hx⟩
    obtain ⟨i, hi⟩ := order.surjective ⟨c, hc⟩
    exact ⟨cycleWord (order i), List.mem_ofFn.mpr ⟨i, rfl⟩,
      (mem_cycleWord (order i) x).mpr (by simpa only [hi] using hx)⟩

theorem numberedCycleWords_flatten_length (g : Equiv.Perm α) {v : ℕ}
    (order : Fin v ≃ g.cycleFactorsFinset) (hg : ∀ x, g x ≠ x) :
    (numberedCycleWords g order).flatten.length = Fintype.card α := by
  rw [← List.toFinset_card_of_nodup (numberedCycleWords_flatten_nodup g order)]
  have hall : (numberedCycleWords g order).flatten.toFinset = univ := by
    ext x
    rw [List.mem_toFinset, mem_numberedCycleWords_flatten]
    simp [Equiv.Perm.mem_support, hg x]
  rw [hall, card_univ]

/-- The cycle lengths form the composition giving the vertex blocks in stub order. -/
def numberedCycleComposition (g : Equiv.Perm α) {v : ℕ} (order : Fin v ≃ g.cycleFactorsFinset)
    (hg : ∀ x, g x ≠ x) : Composition (Fintype.card α) where
  blocks := (numberedCycleWords g order).map List.length
  blocks_pos := by
    intro n hn
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact Equiv.Perm.length_toList_pos_of_mem_support _ _
      (cycleFactor_isCycle (order i)).nonempty_support.choose_spec
  blocks_sum := by
    have hsum (words : List (List α)) : (words.map List.length).sum = words.flatten.length := by
      induction words with
      | nil => rfl
      | cons w ws ih => simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, ih]
    rw [hsum, numberedCycleWords_flatten_length g order hg]

/-- Number the stubs consecutively along the numbered cycle words. -/
def numberedCycleChart (g : Equiv.Perm α) {v : ℕ} (order : Fin v ≃ g.cycleFactorsFinset)
    (hg : ∀ x, g x ≠ x) : Fin (Fintype.card α) ≃ α := by
  let l := (numberedCycleWords g order).flatten
  have hlen : l.length = Fintype.card α := numberedCycleWords_flatten_length g order hg
  refine (finCongr hlen.symm).trans (Equiv.ofBijective l.get ⟨?_, ?_⟩)
  · exact List.nodup_iff_injective_get.mp (numberedCycleWords_flatten_nodup g order)
  · intro x
    have hm : x ∈ l := (mem_numberedCycleWords_flatten g order x).mpr
      (Equiv.Perm.mem_support.mpr (hg x))
    exact List.get_of_mem hm

@[simp]
theorem numberedCycleChart_apply (g : Equiv.Perm α) {v : ℕ}
    (order : Fin v ≃ g.cycleFactorsFinset) (hg : ∀ x, g x ≠ x) (i : Fin (Fintype.card α)) :
    numberedCycleChart g order hg i = (numberedCycleWords g order).flatten[i.val]'(by
      rw [numberedCycleWords_flatten_length g order hg]; exact i.isLt) := rfl

private theorem splitLengths_flatten_blocks {β : Type*} (words : List (List β)) :
    (words.map List.length).splitLengths words.flatten = words := by
  induction words with
  | nil => rfl
  | cons w ws ih => simp [ih]

/-- A list of words is determined by their lengths and their concatenation. -/
theorem words_eq_of_lengths_flatten {β : Type*} {ws₁ ws₂ : List (List β)}
    (hlen : ws₁.map List.length = ws₂.map List.length) (hflat : ws₁.flatten = ws₂.flatten) :
    ws₁ = ws₂ := by
  rw [← splitLengths_flatten_blocks ws₁, hlen, hflat, splitLengths_flatten_blocks]

omit [Fintype α] in
private theorem formPerm_map_apply {β : Type*} [DecidableEq β] (f : α ↪ β)
    (w : List α) (x : α) : (w.map f).formPerm (f x) = f (w.formPerm x) := by
  induction w using List.twoStepInduction generalizing x with
  | nil => simp
  | singleton => simp
  | cons_cons a b w _ ih =>
    rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, List.formPerm_cons_cons,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← List.map_cons, ih]
    by_cases h₁ : (b :: w).formPerm x = a
    · simp [h₁]
    · by_cases h₂ : (b :: w).formPerm x = b
      · simp [h₂]
      · simp [Equiv.swap_apply_def, h₁, h₂, f.injective.eq_iff]

/-- Mapped cycle words recover the permutation on the embedded support. -/
theorem numberedCycleWords_formPerm_at {β : Type*} [DecidableEq β] (f : α ↪ β)
    (g : Equiv.Perm α) {v : ℕ} (order : Fin v ≃ g.cycleFactorsFinset) (x : α)
    (hx : g x ≠ x) :
    ∃ w ∈ (numberedCycleWords g order).map (List.map f),
      f x ∈ w ∧ w.formPerm (f x) = f (g x) := by
  have hm := (mem_numberedCycleWords_flatten g order x).mpr (Equiv.Perm.mem_support.mpr hx)
  obtain ⟨w, hw, hxw⟩ := List.mem_flatten.mp hm
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  refine ⟨(cycleWord (order i)).map f, List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩,
    List.mem_map.mpr ⟨x, hxw, rfl⟩, ?_⟩
  rw [formPerm_map_apply, cycleWord_formPerm,
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (order i).2).2 x ((mem_cycleWord _ _).mp hxw)]

/-- Reading the mapped word containing a stub gives its successor whenever the words
are pairwise disjoint and cover the stubs. -/
theorem mapped_numberedCycleWords_pairwise {β : Type*} (f : α ↪ β)
    (g : Equiv.Perm α) {v : ℕ} (order : Fin v ≃ g.cycleFactorsFinset) :
    ((numberedCycleWords g order).map (List.map f)).Pairwise List.Disjoint := by
  apply (List.pairwise_map (f := List.map f)).mpr
  apply ((List.nodup_flatten.mp (numberedCycleWords_flatten_nodup g order)).2).imp
  intro a b h
  rw [List.disjoint_left] at h ⊢
  intro x hx hy
  obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hx
  obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hy
  exact h hy' (f.injective hzy ▸ hz)

omit [Fintype α] [DecidableEq α] in
private theorem pow_color {β : Type*} (color : α → β) (g : Equiv.Perm α)
    (hg : ∀ x, color (g x) = color x) (n : ℕ) (x : α) : color ((g ^ n) x) = color x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hg, ih]

/-- The color of a cycle, computed at its chosen starting point. -/
def numberedCycleColors {β : Type*} (color : α → β) (g : Equiv.Perm α) {v : ℕ}
    (order : Fin v ≃ g.cycleFactorsFinset) (i : Fin v) : β :=
  color (cycleFactor_isCycle (order i)).nonempty_support.choose

theorem numberedCycleColors_replicate {β : Type*} (color : α → β) (g : Equiv.Perm α)
    (hg : ∀ x, color (g x) = color x) {v : ℕ} (order : Fin v ≃ g.cycleFactorsFinset) (i : Fin v) :
    (cycleWord (order i)).map color = List.replicate (cycleWord (order i)).length
      (numberedCycleColors color g order i) := by
  rw [List.map_eq_replicate_iff]
  intro x hx
  have hs := (Equiv.Perm.mem_toList_iff.mp hx).1
  have hp : ∀ y, color ((order i : Equiv.Perm α) y) = color y := by
    intro y
    by_cases hy : y ∈ (order i : Equiv.Perm α).support
    · rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp (order i).2).2 y hy, hg]
    · rw [Equiv.Perm.notMem_support.mp hy]
  obtain ⟨n, _, hn⟩ := hs.exists_pow_eq'
  rw [← hn, pow_color color _ hp]
  rfl

/-- The composition and vertex colors recover the color of each numbered stub. -/
theorem numberedCycleChart_colors {β : Type*} (color : α → β) (g : Equiv.Perm α)
    (hg : ∀ x, g x ≠ x) (hc : ∀ x, color (g x) = color x) {v : ℕ}
    (order : Fin v ≃ g.cycleFactorsFinset) :
    (numberedCycleWords g order).flatten.map color =
      ((numberedCycleComposition g order hg).blocks.zipWith List.replicate
        (List.ofFn (numberedCycleColors color g order))).flatten := by
  rw [List.map_flatten, numberedCycleWords, List.map_ofFn]
  change (List.ofFn (fun i => (cycleWord (order i)).map color)).flatten = _
  congr 1
  apply List.ext_getElem
  · simp [numberedCycleComposition, numberedCycleWords]
  · intro n h₁ h₂
    rw [List.getElem_ofFn, List.getElem_zipWith]
    simpa [numberedCycleComposition, numberedCycleWords] using
      numberedCycleColors_replicate color g hc order ⟨n, by simpa using h₁⟩

end

end NemethSeberryShu
