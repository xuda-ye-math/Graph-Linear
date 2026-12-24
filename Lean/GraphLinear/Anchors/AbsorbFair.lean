import GraphLinear.Anchors.Absorb

/-!
# Absorption for the elementary outcomes (`anchors lem::tree`, part 2)

Let `H` be a connected graph of masked pairs on `τ ⊆ S`. The outcomes that agree with `y`
outside the fair bits of `H` are the outcomes `flipFair y F` for the sets `F` of pairs of `H`:
on a masked pair the fair bit flips the edge, so the graph of `flipFair y F` is the graph of `y`
with the pairs of `F` flipped (`adj_flipFair`). For `v ∈ S` the parity of the number of
neighbours in `S` changes by the number of the pairs of `F` at `v`, so the parities `(S, A)` hold
exactly when the boundary of `F` is the set of the vertices of `S` whose parity is wrong at `y`
(`flipFair_mem_parEv`). By the counting form of the absorption the number of such `F` is
`absorbConst` if the constraints outside `τ` hold at `y`, and `0` otherwise (`fibreSum_fair`);
the weight form follows (`absorb_weight`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical symmDiff

variable {n : ℕ}

namespace AbsorbFair

open Absorb

/-- The outcome `y` with the fair bits of the pairs of `F` flipped. -/
def flipFair (y : Bits n) (F : Finset (Sym2 (Fin n))) : Bits n := fun z =>
  if z.1 = Layer.fair ∧ z.2.1 ∈ F then !y z else y z

/-- The pairs of `H` whose fair bits differ between `y'` and `y`. -/
noncomputable def diffSet (H : Graph n) (y y' : Bits n) : Finset (Sym2 (Fin n)) :=
  (edgesOf H).filter fun e => ∃ h : ¬ e.IsDiag, y' (Layer.fair, ⟨e, h⟩) ≠ y (Layer.fair, ⟨e, h⟩)

/-- The vertices of `S` whose parity in `G` misses the prescription `A`. -/
noncomputable def badSet (G : Graph n) (S A : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun v => ¬ (Even (nbrCount G S v) ↔ v ∈ A)

/-- On a masked pair, flipping the fair bit flips the combined bit. -/
theorem combine_flipFair {H : Graph n} {y : Bits n} (hy : y ∈ MaskEv H)
    {F : Finset (Sym2 (Fin n))} (hF : F ⊆ edgesOf H) (e : Pair n) :
    combine (flipFair y F) e = xor (combine y e) (decide (e.1 ∈ F)) := by
  unfold combine flipFair
  by_cases he : e.1 ∈ F
  · have hm : y (Layer.mask, e) = true := by
      have h1 : e.1 ∈ (layerGraph Layer.mask y).edgeSet :=
        SimpleGraph.edgeSet_mono hy (mem_edgesOf.1 (hF he))
      exact (mem_edgeSet_ofBits _ e).1 h1
    simp only [he, and_true, hm, decide_true, reduceCtorEq, ↓reduceIte,
      Bool.true_and]
    cases y (Layer.aux, e) <;> cases y (Layer.fair, e) <;> cases y (Layer.rest, e) <;> rfl
  · simp [he]

/-- The graph of `flipFair y F` is the graph of `y` with the pairs of `F` flipped. -/
theorem adj_flipFair {H : Graph n} {y : Bits n} (hy : y ∈ MaskEv H)
    {F : Finset (Sym2 (Fin n))} (hF : F ⊆ edgesOf H) (u v : Fin n) :
    (graphOf (flipFair y F)).Adj u v ↔ ((graphOf y).Adj u v ↔ s(u, v) ∉ F) := by
  by_cases huv : u = v
  · subst huv
    have h : s(u, u) ∉ F := fun h => not_isDiag_of_mem_edgesOf (hF h) (Sym2.mk_isDiag_iff.2 rfl)
    simp [h]
  · have hd : ¬ (s(u, v)).IsDiag := by simpa using huv
    have h1 := mem_edgeSet_ofBits (combine (flipFair y F)) ⟨s(u, v), hd⟩
    have h2 := mem_edgeSet_ofBits (combine y) ⟨s(u, v), hd⟩
    simp only [SimpleGraph.mem_edgeSet] at h1 h2
    rw [graphOf, graphOf, h1, h2, combine_flipFair hy hF]
    cases combine y ⟨s(u, v), hd⟩ <;> by_cases h : s(u, v) ∈ F <;> simp [h]

/-- For `v ∈ S`, the number of the vertices `w ∈ S` with `s(v, w) ∈ F` is the number of the
pairs of `F` at `v`, when every pair of `F` has two distinct ends in `S`. -/
theorem card_filter_mem_eq_inc {S : Finset (Fin n)} {F : Finset (Sym2 (Fin n))}
    (hdiag : ∀ e ∈ F, ¬ e.IsDiag) (hS : ∀ e ∈ F, ∀ w ∈ e, w ∈ S) {v : Fin n} (hv : v ∈ S) :
    #(S.filter fun w => s(v, w) ∈ F) = inc F v := by
  have h := nbrCount_eq_inc (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 (Fin n)))) hv
  rw [edgesOf_fromEdgeSet hdiag, filter_true_of_mem hS] at h
  rw [← h]
  unfold nbrCount
  congr 1
  ext w
  simp only [mem_filter, SimpleGraph.fromEdgeSet_adj, mem_coe]
  refine ⟨fun h' => ⟨h'.1, h'.2, fun hvw => ?_⟩, fun h' => ⟨h'.1, h'.2.1⟩⟩
  subst hvw
  exact hdiag _ h'.2 (Sym2.mk_isDiag_iff.2 rfl)

/-- For `v ∈ S`, flipping the pairs of `F` changes the parity of the number of neighbours in
`S` by the number of the pairs of `F` at `v`. -/
theorem even_nbrCount_flipFair {H : Graph n} {τ S : Finset (Fin n)} (hH : ConnectedOn H τ)
    (hτ : τ ⊆ S) {y : Bits n} (hy : y ∈ MaskEv H) {F : Finset (Sym2 (Fin n))}
    (hF : F ⊆ edgesOf H) {v : Fin n} (hv : v ∈ S) :
    Even (nbrCount (graphOf (flipFair y F)) S v) ↔
      (Even (nbrCount (graphOf y) S v) ↔ Even (inc F v)) := by
  have hdiag : ∀ e ∈ F, ¬ e.IsDiag := fun e he => not_isDiag_of_mem_edgesOf (hF he)
  have hS : ∀ e ∈ F, ∀ w ∈ e, w ∈ S := fun e he w hw =>
    hτ (hH.mem_of_mem_edgeSet (mem_edgesOf.1 (hF he)) w hw)
  have e1 : S.filter ((graphOf (flipFair y F)).Adj v) =
      S.filter ((graphOf y).Adj v) ∆ S.filter (fun w => s(v, w) ∈ F) := by
    ext w
    simp only [mem_filter, mem_symmDiff, adj_flipFair hy hF]
    tauto
  unfold nbrCount
  rw [e1, even_card_symmDiff, card_filter_mem_eq_inc hdiag hS hv]

/-- The parities `(S, A)` hold at `flipFair y F` exactly when the boundary of `F` is the set of
the vertices whose parity is wrong at `y`. -/
theorem flipFair_mem_parEv {H : Graph n} {τ S : Finset (Fin n)} (hH : ConnectedOn H τ)
    (hτ : τ ⊆ S) {y : Bits n} (hy : y ∈ MaskEv H) {F : Finset (Sym2 (Fin n))}
    (hF : F ⊆ edgesOf H) (A : Finset (Fin n)) :
    flipFair y F ∈ ParEv S A ↔ bd F = badSet (graphOf y) S A := by
  have hbdS : bd F ⊆ S := (bd_subset hH hF).trans hτ
  change (∀ v ∈ S, (Even (nbrCount (graphOf (flipFair y F)) S v) ↔ v ∈ A)) ↔ _
  constructor
  · intro h
    ext v
    by_cases hv : v ∈ S
    · have h1 := h v hv
      rw [even_nbrCount_flipFair hH hτ hy hF hv] at h1
      rw [mem_bd, badSet, mem_filter, ← Nat.not_even_iff_odd]
      tauto
    · simp only [badSet, mem_filter, hv, false_and, iff_false]
      exact fun h' => hv (hbdS h')
  · intro h v hv
    rw [even_nbrCount_flipFair hH hτ hy hF hv]
    have h1 : v ∈ bd F ↔ v ∈ badSet (graphOf y) S A := by rw [h]
    rw [mem_bd, badSet, mem_filter, ← Nat.not_even_iff_odd] at h1
    tauto

/-- Flipping the fair bits changes only the fair bits of `H`. -/
theorem flipFair_agree {H : Graph n} {y : Bits n} {F : Finset (Sym2 (Fin n))}
    (hF : F ⊆ edgesOf H) : ∀ z, z ∉ layerPos Layer.fair H → flipFair y F z = y z := by
  rintro ⟨l, e⟩ hz
  have h : ¬ (l = Layer.fair ∧ e.1 ∈ F) := fun h =>
    hz (mem_layerPos.2 ⟨h.1, mem_edgesOf.1 (hF h.2)⟩)
  simp only [flipFair, h, ↓reduceIte]

/-- An outcome that agrees with `y` outside the fair bits of `H` is `y` with the pairs of its
difference set flipped. -/
theorem flipFair_diffSet {H : Graph n} {y y' : Bits n}
    (h : ∀ z, z ∉ layerPos Layer.fair H → y' z = y z) : flipFair y (diffSet H y y') = y' := by
  funext ⟨l, e⟩
  by_cases hl : l = Layer.fair
  · subst hl
    by_cases hE : e.1 ∈ edgesOf H
    · by_cases hne : y' (Layer.fair, e) = y (Layer.fair, e)
      · have hd : e.1 ∉ diffSet H y y' := fun h' =>
          (mem_filter.1 h').2.elim fun _ hh => hh hne
        simp only [flipFair, hd, and_false, ↓reduceIte]
        exact hne.symm
      · have hd : e.1 ∈ diffSet H y y' := mem_filter.2 ⟨hE, e.2, hne⟩
        simp only [flipFair, hd, and_self, ↓reduceIte]
        revert hne
        cases y' (Layer.fair, e) <;> cases y (Layer.fair, e) <;> simp
    · have hz : (Layer.fair, e) ∉ layerPos Layer.fair H := fun h' =>
        hE (mem_edgesOf.2 (mem_layerPos.1 h').2)
      have hd : e.1 ∉ diffSet H y y' := fun h' => hE (mem_filter.1 h').1
      simp only [flipFair, hd, and_false, ↓reduceIte]
      exact (h _ hz).symm
  · have hz : (l, e) ∉ layerPos Layer.fair H := fun h' => hl (mem_layerPos.1 h').1
    simp only [flipFair, hl, false_and, ↓reduceIte]
    exact (h _ hz).symm

/-- The difference set of `flipFair y F` is `F`. -/
theorem diffSet_flipFair {H : Graph n} {y : Bits n} {F : Finset (Sym2 (Fin n))}
    (hF : F ⊆ edgesOf H) : diffSet H y (flipFair y F) = F := by
  ext e
  simp only [diffSet, mem_filter, flipFair]
  constructor
  · rintro ⟨-, h, hne⟩
    by_contra heF
    simp [heF] at hne
  · intro heF
    refine ⟨hF heF, not_isDiag_of_mem_edgesOf (hF heF), ?_⟩
    simp [heF]

/-- The parities that are wrong at `y`, as a symmetric difference: the vertices of `S` of odd
degree in `G[S]`, and `S ∖ A`. -/
theorem badSet_eq (G : Graph n) (S A : Finset (Fin n)) :
    badSet G S A = bd ((edgesOf G).filter fun e => ∀ w ∈ e, w ∈ S) ∆ (S \ A) := by
  ext v
  by_cases hv : v ∈ S
  · rw [mem_symmDiff, mem_bd, ← nbrCount_eq_inc G hv, badSet, mem_filter, mem_sdiff,
      ← Nat.not_even_iff_odd]
    tauto
  · have h0 : v ∉ bd ((edgesOf G).filter fun e => ∀ w ∈ e, w ∈ S) := by
      rw [mem_bd, inc]
      intro h
      obtain ⟨e, he⟩ := card_pos.1 h.pos
      rw [mem_filter, mem_filter] at he
      exact hv (he.1.2 v he.2)
    simp only [badSet, mem_filter, mem_symmDiff, mem_sdiff, hv, false_and,
      or_false, h0]

/-- The number of the wrong parities has the parity of `|S ∖ A|` (the handshake lemma for
`G[S]`). -/
theorem even_card_badSet (G : Graph n) (S A : Finset (Fin n)) :
    Even #(badSet G S A) ↔ Even #(S \ A) := by
  have h := even_card_bd (F := (edgesOf G).filter fun e => ∀ w ∈ e, w ∈ S)
    fun e he => not_isDiag_of_mem_edgesOf (mem_filter.1 he).1
  rw [badSet_eq, even_card_symmDiff]
  tauto

end AbsorbFair

open Absorb AbsorbFair

/-- **Absorption for the elementary outcomes** (`lem::tree` part 2, steps T3-T5): for a
connected graph `H` of masked pairs with vertex set `τ ⊆ S` and every state `y` of the bits,
the number of states of the fair bits of `H` that meet the parities `(S, A)` is the constant
`absorbConst` if the constraints outside `τ` hold at `y`, and `0` otherwise. -/
theorem fibreSum_fair {H : Graph n} {τ S : Finset (Fin n)} (hH : ConnectedOn H τ) (hτ : τ ⊆ S)
    (A : Finset (Fin n)) (y : Bits n) (hy : y ∈ MaskEv H) :
    fibreSum (layerPos Layer.fair H) ((ParEv S A).indicator 1) y =
      absorbConst H τ S A * (ExtEv S A τ).indicator 1 y := by
  have e1 : fibreSum (layerPos Layer.fair H) ((ParEv S A).indicator 1) y =
      (#(univ.filter fun y' : Bits n =>
        (∀ z, z ∉ layerPos Layer.fair H → y' z = y z) ∧ y' ∈ ParEv S A) : ℝ) := by
    unfold fibreSum
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun y' _ => ?_
    by_cases h1 : ∀ z, z ∉ layerPos Layer.fair H → y' z = y z
    · by_cases h2 : y' ∈ ParEv S A
      · simp [h2]
      · simp [h2]
    · simp only [h1, false_and, ↓reduceIte, Nat.cast_zero]
  have e2 : #(univ.filter fun y' : Bits n =>
      (∀ z, z ∉ layerPos Layer.fair H → y' z = y z) ∧ y' ∈ ParEv S A) =
      #(fib H (badSet (graphOf y) S A)) := by
    refine card_nbij' (diffSet H y) (flipFair y) ?_ ?_ ?_ ?_
    · intro y' hy'
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy'
      simp only [fib, coe_filter, mem_powerset, Set.mem_ofPred_eq]
      have hsub : diffSet H y y' ⊆ edgesOf H := filter_subset _ _
      refine ⟨hsub, ?_⟩
      rw [← flipFair_mem_parEv hH hτ hy hsub A, flipFair_diffSet hy'.1]
      exact hy'.2
    · intro F hF
      simp only [fib, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hF
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨flipFair_agree hF.1, (flipFair_mem_parEv hH hτ hy hF.1 A).2 hF.2⟩
    · intro y' hy'
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy'
      exact flipFair_diffSet hy'.1
    · intro F hF
      simp only [fib, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hF
      exact diffSet_flipFair hF.1
  rw [e1, e2, card_fib hH, absorbConst, ncard_edgeSet_eq]
  by_cases hext : y ∈ ExtEv S A τ
  · have hsub : badSet (graphOf y) S A ⊆ τ := by
      intro v hv
      rw [badSet, mem_filter] at hv
      by_contra hvτ
      exact hv.2 (hext v (mem_sdiff.2 ⟨hv.1, hvτ⟩))
    rw [Set.indicator_of_mem hext, Pi.one_apply, mul_one]
    simp only [hsub, true_and, even_card_badSet]
    split_ifs <;> simp
  · rw [Set.indicator_of_notMem hext, mul_zero]
    have hns : ¬ badSet (graphOf y) S A ⊆ τ := by
      intro hsub
      apply hext
      intro v hv
      rw [mem_sdiff] at hv
      by_contra hpar
      exact hv.2 (hsub (mem_filter.2 ⟨hv.1, hpar⟩))
    simp [hns]

/-- **Absorption, the weight form**: summing out the fair bits of `H` turns the parity event
into the constraints outside `τ`, for every factor `g` that does not depend on these fair bits:
the further free bits have, given all parities, their law given the parities outside `τ`. -/
theorem absorb_weight (α β : ℝ) (pe : Sym2 (Fin n) → ℝ) {H : Graph n} {τ S : Finset (Fin n)}
    (hH : ConnectedOn H τ) (hτ : τ ⊆ S) (A : Finset (Fin n)) {g : Bits n → ℝ}
    (hg : DetBy (↑(layerPos Layer.fair H) : Set (Layer × Pair n))ᶜ g) (y : Bits n)
    (hy : y ∈ MaskEv H) :
    fibreSum (layerPos Layer.fair H)
        (fun y' => Trials.weight (rates α β pe) y' * (ParEv S A).indicator 1 y' * g y') y =
      absorbConst H τ S A *
        (Trials.weight (rates α β pe) y * (ExtEv S A τ).indicator 1 y * g y) := by
  have hf : DetBy (↑(layerPos Layer.fair H) : Set (Layer × Pair n))ᶜ
      (fun y' => Trials.weight (rates α β pe) y' * g y') := by
    intro x x' hx
    show Trials.weight (rates α β pe) x * g x = Trials.weight (rates α β pe) x' * g x'
    rw [weight_fair_eq α β pe H x x' hx, hg x x' hx]
  have e : (fun y' => Trials.weight (rates α β pe) y' * (ParEv S A).indicator 1 y' * g y') =
      fun y' => (ParEv S A).indicator 1 y' * (Trials.weight (rates α β pe) y' * g y') := by
    funext y'
    ring
  rw [e, fibreSum_mul_of_detBy _ hf, fibreSum_fair hH hτ A y hy]
  ring

end Anchors

end GraphLinear
