import Conjectures.NemethSeberryShuCoreNumbering
import Conjectures.NemethSeberryShuCorePathWords
import Conjectures.NemethSeberryShuCoreMajorant
import Conjectures.NemethSeberryShuQuantitativeFourier

/-! The code of a numbered core recovers both derangements and the numbering. -/

open Finset

namespace NemethSeberryShu

noncomputable section

private abbrev Core (k e v : ℕ) := ↥(coresWithShape k e v)

private theorem core_mem {k e v : ℕ} (c : Core k e v) : c.1 ∈ CoreDerangementPairs k :=
  (mem_filter.mp c.2).1

private theorem core_left {k e v : ℕ} (c : Core k e v) (t : Fin k) : c.1.1 t ≠ t := by
  classical
  exact (mem_filter.mp (core_mem c)).2.1 t

private theorem core_right {k e v : ℕ} (c : Core k e v) (t : Fin k) : c.1.2 t ≠ t := by
  classical
  exact (mem_filter.mp (core_mem c)).2.2.1 t

private abbrev highPerm {k e v : ℕ} (c : Core k e v) :=
  highVertexPerm (core_left c) (core_right c)

private abbrev CoreNumbering (k e v : ℕ) :=
  Σ c : Core k e v, Fin v ≃ (highPerm c).cycleFactorsFinset

variable {k e v L : ℕ}

private theorem high_card (c : Core k e v) : Fintype.card ↥(HighEnds c.1.1 c.1.2) = 2 * e := by
  rw [Fintype.card_coe, card_HighEnds_eq_two_mul_corePathCount, (mem_filter.mp c.2).2.1]

private def degrees (x : CoreNumbering k e v) : Composition (2 * e) where
  blocks := (numberedCycleComposition (highPerm x.1) x.2
    (highVertexPerm_ne_self (core_left x.1) (core_right x.1))).blocks
  blocks_pos := (numberedCycleComposition (highPerm x.1) x.2
    (highVertexPerm_ne_self (core_left x.1) (core_right x.1))).blocks_pos
  blocks_sum := (numberedCycleComposition (highPerm x.1) x.2
    (highVertexPerm_ne_self (core_left x.1) (core_right x.1))).blocks_sum.trans (high_card x.1)

private def colors (x : CoreNumbering k e v) : Fin v → Bool :=
  numberedCycleColors (fun s => s.1.2) (highPerm x.1) x.2

private def stubChart (x : CoreNumbering k e v) : Fin (2 * e) ≃ ↥(HighEnds x.1.1.1 x.1.1.2) :=
  (finCongr (high_card x.1).symm).trans (numberedCycleChart (highPerm x.1) x.2
    (highVertexPerm_ne_self (core_left x.1) (core_right x.1)))

private def matching (x : CoreNumbering k e v) : RookPairing (Fin (2 * e)) :=
  coreStubMatching (stubChart x)

private def start (x : CoreNumbering k e v) (i : Fin e) := numberedPathStart (stubChart x) i

private def len (x : CoreNumbering k e v) (i : Fin e) := pathLen x.1.1.1 x.1.1.2 (start x i)

private theorem len_pos (x : CoreNumbering k e v) (i : Fin e) : 0 < len x i :=
  pathLen_pos _ _ _

private theorem len_sum (x : CoreNumbering k e v) : ∑ i, len x i = k :=
  numberedPathLen_sum (stubChart x) (core_mem x.1)

private def lengths (hk : k ≤ L) (x : CoreNumbering k e v) :
    {f : Fin e → Fin L // (∑ i, ((f i : ℕ) + 1)) = k} := by
  have hval (i : Fin e) : len x i - 1 < L := by
    have hle := single_le_sum (f := len x) (fun j _ => Nat.zero_le (len x j)) (mem_univ i)
    rw [len_sum] at hle
    have := len_pos x i
    omega
  refine ⟨fun i => ⟨len x i - 1, hval i⟩, ?_⟩
  change ∑ i, (len x i - 1 + 1) = k
  simpa only [Nat.sub_add_cancel (Nat.succ_le_of_lt (len_pos x _))] using len_sum x

private def slots (x : CoreNumbering k e v) : (Σ i : Fin e, Fin (len x i)) ≃ Fin k :=
  finSigmaFinEquiv.trans (finCongr (len_sum x))

private def edgeOrder (x : CoreNumbering k e v) : Equiv.Perm (Fin k) :=
  (slots x).symm.trans (numberedPathEdges (stubChart x) (core_mem x.1))

private def encode (hk : k ≤ L) (x : CoreNumbering k e v) : NumberedCoreCode e v k L :=
  (degrees x, colors x, matching x, lengths hk x, edgeOrder x)

private theorem chart_get {x : CoreNumbering k e v} (j : Fin (2 * e)) :
    stubChart x j = (numberedCycleWords (highPerm x.1) x.2).flatten[j.val]'(by
      rw [numberedCycleWords_flatten_length _ _
        (highVertexPerm_ne_self (core_left x.1) (core_right x.1)), high_card]
      exact j.isLt) := by
  simp [stubChart]

private theorem chart_color (x : CoreNumbering k e v) (j : Fin (2 * e)) :
    (stubChart x j).1.2 = ((degrees x).blocks.zipWith List.replicate (List.ofFn (colors x))).flatten[j.val]?.getD false := by
  have h := numberedCycleChart_colors (fun s => s.1.2) (highPerm x.1)
    (highVertexPerm_ne_self (core_left x.1) (core_right x.1))
    (fun s => congrArg Prod.snd (highVertexPerm_apply (core_left x.1) (core_right x.1) s)) x.2
  change _ = (((degrees x).blocks.zipWith List.replicate (List.ofFn (colors x))).flatten) at h
  rw [← h, chart_get, List.getElem?_map, List.getElem?_eq_getElem]
  rfl

private def walkLabel (x : CoreNumbering k e v) (i : Fin e) (r : ℕ) : Fin k :=
  (((pathWalk x.1.1.1 x.1.1.2) ^ r) (start x i).1).1

private theorem edgeOrder_slot (x : CoreNumbering k e v) (i : Fin e) (j : Fin (len x i)) :
    edgeOrder x (slots x ⟨i, j⟩) = walkLabel x i j := by
  change numberedPathEdges (stubChart x) (core_mem x.1) ((slots x).symm (slots x ⟨i, j⟩)) = _
  rw [Equiv.symm_apply_apply]
  exact numberedPathEdges_apply _ _ _ _

private theorem walkLabel_last (x : CoreNumbering k e v) (i : Fin e) :
    walkLabel x i (len x i - 1) = (endPartner x.1.1.1 x.1.1.2 (start x i)).1.1 := by
  have h := pathLabel_endPartner x.1.1.1 x.1.1.2 (start x i) (r := 0) (len_pos x i)
  simpa [walkLabel, len] using h.symm

private theorem walkLabel_eq {x y : CoreNumbering k e v}
    (hlen : len x = len y) (hedge : edgeOrder x = edgeOrder y)
    (i : Fin e) (r : ℕ) (hr : r < len x i) : walkLabel x i r = walkLabel y i r := by
  have hr' : r < len y i := hlen ▸ hr
  have he : slots x ⟨i, ⟨r, hr⟩⟩ = slots y ⟨i, ⟨r, hr'⟩⟩ := by
    apply Fin.ext
    simp only [slots, Equiv.trans_apply, finCongr_apply_coe, finSigmaFinEquiv_apply, hlen]
  rw [← edgeOrder_slot x i ⟨r, hr⟩, ← edgeOrder_slot y i ⟨r, hr'⟩, he, hedge]

private theorem chart_values_eq {x y : CoreNumbering k e v}
    (hdeg : degrees x = degrees y) (hcolor : colors x = colors y)
    (hm : matching x = matching y) (hlen : len x = len y) (hedge : edgeOrder x = edgeOrder y) :
    ∀ j, (stubChart x j).1 = (stubChart y j).1 := by
  have hc (j : Fin (2 * e)) : (stubChart x j).1.2 = (stubChart y j).1.2 := by
    rw [chart_color, chart_color, hdeg, hcolor]
  have hs (i : Fin e) : numberedPathStub (matching x) i = numberedPathStub (matching y) i := by rw [hm]
  intro j
  refine Prod.ext ?_ (hc j)
  obtain ⟨i, hi | hi⟩ := numberedPairingOrder_cover (matching x) j
  · change j = numberedPathStub (matching x) i at hi
    rw [hi]
    have h := walkLabel_eq hlen hedge i 0 (len_pos x i)
    have hzero (w : CoreNumbering k e v) : walkLabel w i 0 =
        (stubChart w (numberedPathStub (matching w) i)).1.1 := rfl
    rw [hzero, hzero, ← hs i] at h
    exact h
  · change j = (matching x).1 (numberedPathStub (matching x) i) at hi
    have h := walkLabel_eq hlen hedge i (len x i - 1) (by have := len_pos x i; omega)
    have hlast : len x i - 1 = len y i - 1 := by rw [hlen]
    have h' := h.trans (congrArg (walkLabel y i) hlast)
    have hpart (w : CoreNumbering k e v) : walkLabel w i (len w i - 1) =
        (stubChart w ((matching w).1 (numberedPathStub (matching w) i))).1.1 := by
      rw [walkLabel_last]
      exact congrArg (fun t : ↥(HighEnds w.1.1.1 w.1.1.2) => t.1.1)
        (coreStubMatching_apply (stubChart w) (numberedPathStub (matching w) i)).symm
    rw [hpart, hpart, ← hm] at h'
    exact hi ▸ h'

private def ambientWords (x : CoreNumbering k e v) : List (List (Fin k × Bool)) :=
  (numberedCycleWords (highPerm x.1) x.2).map (List.map (↑))

private theorem ambientWords_eq {x y : CoreNumbering k e v} (hdeg : degrees x = degrees y)
    (hchart : ∀ j, (stubChart x j).1 = (stubChart y j).1) : ambientWords x = ambientWords y := by
  apply words_eq_of_lengths_flatten
  · simpa [ambientWords, List.map_map, Function.comp_def, degrees, numberedCycleComposition] using congrArg Composition.blocks hdeg
  · simp only [ambientWords, ← List.map_flatten]
    have hlen (w : CoreNumbering k e v) : (numberedCycleWords (highPerm w.1) w.2).flatten.length = 2 * e :=
      (numberedCycleWords_flatten_length _ _
        (highVertexPerm_ne_self (core_left w.1) (core_right w.1))).trans (high_card w.1)
    apply List.ext_getElem
    · rw [List.length_map, List.length_map, hlen, hlen]
    · intro n hn hn'
      have hj : n < 2 * e := by simpa only [List.length_map, hlen] using hn
      simpa only [chart_get, List.getElem_map] using hchart ⟨n, hj⟩

private theorem word_eq_of_common_stub {w : List (List (Fin k × Bool))}
    (hd : w.Pairwise List.Disjoint) {a b : List (Fin k × Bool)} (ha : a ∈ w) (hb : b ∈ w)
    {z : Fin k × Bool} (hza : z ∈ a) (hzb : z ∈ b) : a = b := by
  induction w with
  | nil => simp at ha
  | cons u us ih =>
    obtain ⟨hu, ht⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp ha with h | ha'
    · subst a
      rcases List.mem_cons.mp hb with h | hb'
      · exact h.symm
      · exact (List.disjoint_left.mp (hu b hb') hza hzb).elim
    · rcases List.mem_cons.mp hb with h | hb'
      · subst b
        exact (List.disjoint_left.mp (hu a ha') hzb hza).elim
      · exact ih ht ha' hb'

private theorem highSuccessor_eq {x y : CoreNumbering k e v} (hwords : ambientWords x = ambientWords y)
    (a : ↥(HighEnds x.1.1.1 x.1.1.2)) (b : ↥(HighEnds y.1.1.1 y.1.1.2)) (hab : a.1 = b.1) :
    (highPerm x.1 a).1 = (highPerm y.1 b).1 := by
  obtain ⟨u, hu, hza, hfa⟩ := numberedCycleWords_formPerm_at (Function.Embedding.subtype _)
    (highPerm x.1) x.2 a (highVertexPerm_ne_self (core_left x.1) (core_right x.1) a)
  obtain ⟨w, hw, hzb, hfb⟩ := numberedCycleWords_formPerm_at (Function.Embedding.subtype _)
    (highPerm y.1) y.2 b (highVertexPerm_ne_self (core_left y.1) (core_right y.1) b)
  change u ∈ ambientWords x at hu
  change w ∈ ambientWords y at hw
  have hd : (ambientWords x).Pairwise List.Disjoint :=
    mapped_numberedCycleWords_pairwise (Function.Embedding.subtype _) (highPerm x.1) x.2
  change a.1 ∈ u at hza
  change b.1 ∈ w at hzb
  have heq := word_eq_of_common_stub hd hu (hwords.symm ▸ hw) hza (hab.symm ▸ hzb)
  change u.formPerm a.1 = (highPerm x.1 a).1 at hfa
  change w.formPerm b.1 = (highPerm y.1 b).1 at hfb
  rw [← hfa, ← hfb, heq, hab]

private theorem glue_eq {x y : CoreNumbering k e v}
    (hm : matching x = matching y) (hlen : len x = len y) (hedge : edgeOrder x = edgeOrder y)
    (hchart : ∀ j, (stubChart x j).1 = (stubChart y j).1) :
    degTwoGlue x.1.1.1 x.1.1.2 = degTwoGlue y.1.1.1 y.1.1.2 := by
  apply degTwoGlue_eq_of_oriented_paths (start x) (start y)
  · exact congrFun hlen
  · intro i
    change (stubChart x (numberedPathStub (matching x) i)).1.2 =
      (stubChart y (numberedPathStub (matching y) i)).1.2
    rw [← hm, hchart]
  · exact walkLabel_eq hlen hedge
  · intro t
    obtain ⟨⟨i, r⟩, hr⟩ := (numberedPathEdges (stubChart x) (core_mem x.1)).surjective t
    exact ⟨i, r, r.isLt, (numberedPathEdges_apply _ _ i r).symm.trans hr⟩

private theorem core_eq {x y : CoreNumbering k e v} (hwords : ambientWords x = ambientWords y)
    (hg : degTwoGlue x.1.1.1 x.1.1.2 = degTwoGlue y.1.1.1 y.1.1.2) : x.1 = y.1 := by
  have he : HighEnds x.1.1.1 x.1.1.2 = HighEnds y.1.1.1 y.1.1.2 := by
    ext z
    simp only [mem_HighEnds, isHighEnd, hg]
  apply Subtype.ext
  apply corePair_eq_of_glue_and_high hg
  · ext t
    rw [mem_highSet, mem_highSet, ← isHighEnd_false_iff (τ := x.1.1.2) (core_left x.1) t,
      ← isHighEnd_false_iff (τ := y.1.1.2) (core_left y.1) t, ← mem_HighEnds, ← mem_HighEnds, he]
  · intro t ht
    let a : ↥(HighEnds x.1.1.1 x.1.1.2) := ⟨(t, false), mem_HighEnds.mpr
      ((isHighEnd_false_iff (core_left x.1) t).mpr (mem_highSet.mp ht))⟩
    let b : ↥(HighEnds y.1.1.1 y.1.1.2) := ⟨(t, false), he ▸ a.2⟩
    have h := congrArg Prod.fst (highSuccessor_eq hwords a b rfl)
    simpa [highVertexPerm_apply, a, b] using h
  · ext t
    rw [mem_highSet, mem_highSet, ← isHighEnd_true_iff (σ := x.1.1.1) (core_right x.1) t,
      ← isHighEnd_true_iff (σ := y.1.1.1) (core_right y.1) t, ← mem_HighEnds, ← mem_HighEnds, he]
  · intro t ht
    let a : ↥(HighEnds x.1.1.1 x.1.1.2) := ⟨(t, true), mem_HighEnds.mpr
      ((isHighEnd_true_iff (core_right x.1) t).mpr (mem_highSet.mp ht))⟩
    let b : ↥(HighEnds y.1.1.1 y.1.1.2) := ⟨(t, true), he ▸ a.2⟩
    have h := congrArg Prod.fst (highSuccessor_eq hwords a b rfl)
    simpa [highVertexPerm_apply, a, b] using h

private theorem numbering_eq {x y : CoreNumbering k e v} (hcore : x.1 = y.1)
    (hwords : ambientWords x = ambientWords y) : x = y := by
  rcases x with ⟨c, a⟩
  rcases y with ⟨d, b⟩
  change c = d at hcore
  subst d
  congr 1
  apply Equiv.ext
  intro i
  apply Subtype.ext
  have hw := (List.map_injective_iff.mpr (List.map_injective_iff.mpr Subtype.val_injective)) hwords
  simpa only [numberedCycleWords_get_formPerm] using congrArg List.formPerm
    (List.getElem_of_eq hw (i := i.val) (by simp [numberedCycleWords_length]))

private theorem encode_injective (hk : k ≤ L) : Function.Injective (encode (e := e) (v := v) hk) := by
  intro x y h
  have hd : degrees x = degrees y := congrArg Prod.fst h
  have hc : colors x = colors y := congrArg (fun c => c.2.1) h
  have hm : matching x = matching y := congrArg (fun c => c.2.2.1) h
  have hℓ : lengths hk x = lengths hk y := congrArg (fun c => c.2.2.2.1) h
  have hlen : len x = len y := by
    funext i
    have hi : len x i - 1 = len y i - 1 := congrArg (fun z => (z.1 i).val) hℓ
    have := len_pos x i
    have := len_pos y i
    omega
  have hp : edgeOrder x = edgeOrder y := congrArg (fun c => c.2.2.2.2) h
  have hchart := chart_values_eq hd hc hm hlen hp
  have hwords := ambientWords_eq hd hchart
  exact numbering_eq (core_eq hwords (glue_eq hm hlen hp hchart)) hwords

/-- The numbered core count holds at every cutoff. -/
theorem numberedCoreCardinalityBound (L : ℕ) : NumberedCoreCardinalityBound L := by
  intro e _ v _ k hk
  have h := card_mul_factorial_le_of_core_encoding
    (fun c : Core k e v => (card_highVertexPerm_cycles (core_left c) (core_right c)).trans (mem_filter.mp c.2).2.2)
    ⟨encode (mem_Icc.mp hk).2, encode_injective (mem_Icc.mp hk).2⟩
  simpa only [Fintype.card_coe] using h

/-- The inverse-prime log permanent estimate for middle-density circulants. -/
theorem quantitativeLogPermanentDeterminant : QuantitativeLogPermanentDeterminant :=
  quantitativeLogPermanentDeterminant_of_numbered_core_count numberedCoreCardinalityBound

/-- The uniform estimate used in the middle-density disproof. -/
theorem uniformLogPermanentDeterminant : UniformLogPermanentDeterminant :=
  uniformLogPermanentDeterminant_of_quantitative quantitativeLogPermanentDeterminant

/-- Every middle-density row sum contributes linearly many permanent values. -/
theorem dense_permanent_families :
    ∃ W : ℕ, 0 < W ∧ ∃ N : ℕ, W ≤ N ∧ ∀ q : Nat.Primes, N ≤ q.val →
      HasDensePermanentFamilies q (q.val / W) :=
  dense_families_of_quantitative_permanentDeterminant quantitativeLogPermanentDeterminant

end

end NemethSeberryShu
