import GraphLinear.Propagation.Steps
import GraphLinear.Refine.SelectIso
import GraphLinear.Residual.LocalCanon

/-!
# Row agreement and invariance of the propagation phase

propagation lem::active. Two active vertices of the same current colour have the same adjacency
to every vertex that is no longer active (`rows_agree`); in the form of the outline, two vertices
in the same cell of `S_{i+1}` have equal rows outside `S_i` (`rows_agree_step`).

The phase commutes with isomorphisms: an isomorphism `G ≃g H` that carries the start colouring
carries every state (the names are mapped in order, the active sets are mapped and the colours
are carried along). Hence the residual input of the second procedure is equivariant, and the
record of ordered cell sizes, the active sum, the component histogram and the component cost
are isomorphism invariants.

The second procedure hands the permanent names and the current colours on `S` to the residual
completion (records prop::residual), with the local canonization of model lem::relations on each
component, when the selection succeeds, and canonizes the whole graph otherwise. Its admissible
outputs form a canonical labelling relation (`secondOutput_isCanonicalRel`), and an admissible
output exists on every graph (`exists_secondOutput`).
-/

namespace GraphLinear.Propagation

open Finset Scales GraphLinear.Refine
open scoped Classical

variable {n : ℕ} {G H : Graph n} {c c' : Fin n → ℕ}

/-! ### Row agreement -/

/-- lem::active, the row assertion in its inductive form: two active vertices of the same
current colour have the same adjacency to every vertex that is no longer active. -/
theorem rows_agree (G : Graph n) (c : Fin n → ℕ) : ∀ k, ∀ x ∈ Sset G c k, ∀ y ∈ Sset G c k,
    colAt G c k x = colAt G c k y → ∀ w ∉ Sset G c k, (G.Adj x w ↔ G.Adj y w)
  | 0 => fun _ _ _ _ _ w hw => absurd (mem_univ w) hw
  | k + 1 => by
    intro x hx y hy hxy w hw
    set s := stateAt G c k with hs
    have hS : Sset G c (k + 1) = s.kept := by rw [Sset, stateAt_succ]; rfl
    rw [hS] at hx hy hw
    rw [colAt_succ, colAt_succ] at hxy
    have hsig : stepSig G s.col s.batch x = stepSig G s.col s.batch y :=
      (Rank.rankIn_inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)).1 hxy
    simp only [stepSig, toLex_inj, Prod.mk.injEq] at hsig
    have hpos := Lists.shortlexKey_injective hsig.2
    have hkept : s.kept ⊆ Sset G c k := filter_subset _ _
    by_cases hwk : w ∈ Sset G c k
    · have hwb : w ∈ s.batch := mem_sortByColour.2 (mem_sdiff.2 ⟨hwk, hw⟩)
      exact (positionsIn_eq_iff G s.batch x y).1 hpos w hwb
    · exact rows_agree G c k x (hkept hx) y (hkept hy) hsig.1 w hwk

/-- lem::active, the row assertion: if `x, y` lie in the same cell of `S_{i+1}`, their adjacency
bits agree at every vertex outside `S_i` (here `S_i = Sset G c (i + 1)`). -/
theorem rows_agree_step (G : Graph n) (c : Fin n → ℕ) (i : ℕ) {x y : Fin n}
    (hx : x ∈ Sset G c (i + 2)) (hy : y ∈ Sset G c (i + 2))
    (hxy : colAt G c (i + 1) x = colAt G c (i + 1) y) (w : Fin n) (hw : w ∉ Sset G c (i + 1)) :
    G.Adj x w ↔ G.Adj y w :=
  rows_agree G c (i + 1) x (Sset_succ_subset G c _ hx) y (Sset_succ_subset G c _ hy) hxy w hw

/-! ### Invariance -/

/-- The bijection `e` carries the state `s` to `s'`: names and active set are mapped by `e`, the
colours are carried along. -/
def Carries (e : Fin n ≃ Fin n) (s s' : State n) : Prop :=
  s'.names = s.names.map e ∧ s'.active = s.active.map e.toEmbedding ∧ ∀ v, s'.col (e v) = s.col v

/-- `nonsingletonsIn` commutes with a bijection that carries the colours. -/
theorem nonsingletonsIn_map (e : Fin n ≃ Fin n) (S : Finset (Fin n)) {d d' : Fin n → ℕ}
    (hd : ∀ v, d' (e v) = d v) :
    nonsingletonsIn (S.map e.toEmbedding) d' = (nonsingletonsIn S d).map e.toEmbedding := by
  unfold nonsingletonsIn
  rw [filter_map]
  congr 1
  refine filter_congr fun v _ => ?_
  rw [Function.comp_apply, filter_map, card_map]
  simp only [Function.comp_def, Equiv.toEmbedding_apply, hd]

/-- The vertices of a batch have distinct colours (they are singletons of the active set). -/
theorem State.batch_colour_inj (s : State n) {v w : Fin n} (hv : v ∈ s.active \ s.kept)
    (hw : w ∈ s.active \ s.kept) (h : s.col v = s.col w) : v = w := by
  by_contra hne
  rw [mem_sdiff] at hv hw
  apply hv.2
  refine mem_filter.2 ⟨hv.1, ?_⟩
  exact one_lt_card.2 ⟨v, mem_filter.2 ⟨hv.1, rfl⟩, w, mem_filter.2 ⟨hw.1, h.symm⟩, hne⟩

/-- Sorting a set of vertices of distinct colours commutes with a bijection that carries the
colours (the index tie-break never acts). -/
theorem sortByColour_map (e : Fin n ≃ Fin n) (A : Finset (Fin n)) {d d' : Fin n → ℕ}
    (hd : ∀ v, d' (e v) = d v) (hA : ∀ v ∈ A, ∀ w ∈ A, d v = d w → v = w) :
    sortByColour d' (A.map e.toEmbedding) = (sortByColour d A).map e := by
  have hmem : ∀ x, x ∈ (sortByColour d A).map e ↔ x ∈ A.map e.toEmbedding := fun x => by
    simp only [List.mem_map, mem_sortByColour, mem_map, Equiv.toEmbedding_apply]
  refine List.Perm.eq_of_pairwise (le := fun x y => d' x ≤ d' y) ?_
    (pairwise_sortByColour _ _) ?_ ?_
  · intro x y hx hy hxy hyx
    rw [mem_sortByColour, mem_map] at hx
    have hy' : y ∈ A.map e.toEmbedding := by rwa [← hmem]
    rw [mem_map] at hy'
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy'
    simp only [Equiv.toEmbedding_apply, hd] at hxy hyx ⊢
    rw [hA v hv w hw (le_antisymm hxy hyx)]
  · rw [List.pairwise_map]
    refine (pairwise_sortByColour d A).imp fun {x y} h => ?_
    simpa only [hd] using h
  · refine List.perm_of_nodup_nodup_toFinset_eq (sortByColour_nodup _ _)
      ((sortByColour_nodup _ _).map e.injective) ?_
    ext x
    rw [List.mem_toFinset, List.mem_toFinset, mem_sortByColour, hmem]

/-- A bijection that carries a state carries its kept set and its batch. -/
theorem batch_carries {e : Fin n ≃ Fin n} {s s' : State n} (h : Carries e s s') :
    s'.kept = s.kept.map e.toEmbedding ∧ s'.batch = s.batch.map e := by
  have hk : s'.kept = s.kept.map e.toEmbedding := by
    rw [State.kept, State.kept, h.2.1]
    exact nonsingletonsIn_map e _ h.2.2
  refine ⟨hk, ?_⟩
  rw [State.batch, State.batch, h.2.1, hk, ← Finset.map_sdiff]
  exact sortByColour_map e _ h.2.2 fun v hv w hw => s.batch_colour_inj hv hw

/-- `positionsIn` is carried by an isomorphism. -/
theorem positionsIn_iso (φ : G ≃g H) (W : List (Fin n)) (v : Fin n) :
    positionsIn H (W.map φ) (φ v) = positionsIn G W v := by
  unfold positionsIn
  rw [List.length_map]
  refine List.filter_congr fun i _ => ?_
  rw [List.getElem?_map]
  cases W[i]? with
  | none => rfl
  | some w => simp [φ.map_adj_iff]

/-- lem::active, invariance of one step: an isomorphism that carries a state carries the next
state. -/
theorem step_iso (φ : G ≃g H) {s s' : State n} (h : Carries φ.toEquiv s s') :
    Carries φ.toEquiv (step G s) (step H s') := by
  obtain ⟨hk, hb⟩ := batch_carries h
  have hsig : ∀ w, stepSig H s'.col s'.batch (φ w) = stepSig G s.col s.batch w := by
    intro w
    simp only [stepSig, hb]
    rw [show (s.batch.map φ.toEquiv) = s.batch.map φ from rfl, positionsIn_iso,
      show s'.col (φ w) = s.col w from h.2.2 w]
  refine ⟨?_, hk, fun v => ?_⟩
  · show s'.names ++ s'.batch = (s.names ++ s.batch).map φ.toEquiv
    rw [h.1, hb, List.map_append]
  · show Rank.rankIn (s'.kept.image (stepSig H s'.col s'.batch)) (stepSig H s'.col s'.batch (φ v))
      = Rank.rankIn (s.kept.image (stepSig G s.col s.batch)) (stepSig G s.col s.batch v)
    rw [hsig v, hk, map_eq_image, image_image]
    congr 1
    exact image_congr fun w _ => hsig w

/-- Invariance of the final naming. -/
theorem finish_carries {e : Fin n ≃ Fin n} {s s' : State n} (h : Carries e s s') :
    Carries e (finish s) (finish s') := by
  obtain ⟨hk, hb⟩ := batch_carries h
  refine ⟨?_, hk, h.2.2⟩
  show s'.names ++ s'.batch = (s.names ++ s.batch).map e
  rw [h.1, hb, List.map_append]

theorem stateAt_iso (φ : G ≃g H) (hc : ∀ v, c' (φ v) = c v) :
    ∀ k, Carries φ.toEquiv (stateAt G c k) (stateAt H c' k)
  | 0 => ⟨rfl, by ext v; simp [stateAt_zero, init], hc⟩
  | k + 1 => by
    rw [stateAt_succ, stateAt_succ]
    exact step_iso φ (stateAt_iso φ hc k)

/-- lem::active: the whole phase is invariant. -/
theorem final_iso (φ : G ≃g H) (hc : ∀ v, c' (φ v) = c v) :
    Carries φ.toEquiv (final G c) (final H c') :=
  finish_carries (stateAt_iso φ hc (b n))

theorem Sset_iso (φ : G ≃g H) (hc : ∀ v, c' (φ v) = c v) (k : ℕ) :
    Sset H c' k = (Sset G c k).map φ.toEquiv.toEmbedding :=
  (stateAt_iso φ hc k).2.1

theorem activeSum_iso (φ : G ≃g H) (hc : ∀ v, c' (φ v) = c v) :
    activeSum H c' = activeSum G c := by
  unfold activeSum
  refine sum_congr rfl fun k _ => ?_
  rw [Sset_iso φ hc k, card_map]

/-- The ordered cell sizes are carried by a bijection that carries the colours. -/
theorem cellSizesOn_map (e : Fin n ≃ Fin n) (S : Finset (Fin n)) {d d' : Fin n → ℕ}
    (hd : ∀ v, d' (e v) = d v) : cellSizesOn (S.map e.toEmbedding) d' = cellSizesOn S d := by
  have himg : (S.map e.toEmbedding).image d' = S.image d := by
    rw [map_eq_image, image_image]
    exact image_congr fun v _ => hd v
  unfold cellSizesOn
  rw [himg]
  refine List.map_congr_left fun k _ => ?_
  rw [filter_map, card_map]
  simp only [Function.comp_def, Equiv.toEmbedding_apply, hd]

/-- lem::active: the record compared with a second graph is an isomorphism invariant. -/
theorem propRecord_iso (φ : G ≃g H) (hc : ∀ v, c' (φ v) = c v) :
    propRecord H c' = propRecord G c := by
  unfold propRecord
  refine List.map_congr_left fun k _ => ?_
  have h := stateAt_iso φ hc k
  rw [Sset, colAt, h.2.1]
  exact cellSizesOn_map φ.toEquiv _ h.2.2

/-- The colouring handed to the propagation phase is carried by relabelling. -/
theorem colOrZero_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (v : Fin n) :
    colOrZero (σ • G) (σ v) = colOrZero G v := by
  unfold colOrZero
  rw [selection_iso (smulIso σ G)]
  cases selection G with
  | none => rfl
  | some d =>
    show d ((smulIso σ G).symm (smulIso σ G v)) = d v
    rw [RelIso.symm_apply_apply]

/-- The record of the second procedure is an isomorphism invariant (the check-protocol form). -/
theorem isInvariant_propRecord :
    IsInvariant n fun G : Graph n => propRecord G (colOrZero G) :=
  fun σ G => propRecord_iso (smulIso σ G) (colOrZero_smul σ G)

/-- The active sum of the second procedure is an isomorphism invariant (the check-protocol
form). -/
theorem isInvariant_activeSum :
    IsInvariant n fun G : Graph n => activeSum G (colOrZero G) :=
  fun σ G => activeSum_iso (smulIso σ G) (colOrZero_smul σ G)

/-- lem::active, invariance of the names (the order of the named vertices is equivariant). -/
theorem propInput_names_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    (propInput (σ • G)).names = (propInput G).names.map σ :=
  (final_iso (smulIso σ G) (colOrZero_smul σ G)).1

/-- lem::active, invariance of the colours handed to the completion. -/
theorem propInput_col_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (v : Fin n) :
    (propInput (σ • G)).col (σ v) = (propInput G).col v :=
  (final_iso (smulIso σ G) (colOrZero_smul σ G)).2.2 v

/-- The order histogram of the components of `G[S]` is invariant. -/
theorem histogram_propInput_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    Residual.histogram (σ • G) (propInput (σ • G)) = Residual.histogram G (propInput G) := by
  have h : Residual.components (σ • G) (propInput (σ • G)) =
      Residual.components (σ • G) (σ • propInput G) :=
    Residual.components_congr _ (propInput_names_smul σ G)
  rw [Residual.histogram, h, ← Residual.histogram, Residual.histogram_smul]

/-- The component cost is invariant. -/
theorem componentCost_propInput_smul (f : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    Residual.componentCost f (σ • G) (propInput (σ • G)) =
      Residual.componentCost f G (propInput G) := by
  have h : Residual.components (σ • G) (propInput (σ • G)) =
      Residual.components (σ • G) (σ • propInput G) :=
    Residual.components_congr _ (propInput_names_smul σ G)
  rw [Residual.componentCost, h, ← Residual.componentCost, Residual.componentCost_smul]

/-! ### Canonicity of the second procedure -/

/-- def::steps and lem::active: the admissible outputs of the second procedure. On success of
the selection, the residual completion (records prop::residual) of the permanent names and the
current colours on `S`, with the local canonization `C` on each component; on failure, the
canonization of the whole graph (model lem::relations). -/
def SecondOutput (C : Relations.GraphCanonizer) (G : Graph n) (τ : Equiv.Perm (Fin n)) : Prop :=
  ((selection G).isSome ∧
      Residual.IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y) G (propInput G) τ) ∨
    (¬ (selection G).isSome ∧ τ = C.canon n G)

/-- lem::active: the second procedure is a canonical labelling relation: all its admissible
outputs on isomorphic graphs give the same labelled graph. -/
theorem secondOutput_isCanonicalRel (C : Relations.GraphCanonizer) :
    IsCanonicalRel (SecondOutput (n := n) C) := by
  have hR := Residual.isCanonicalRel_of_rule (n := n)
    (fun k => Residual.localCanon_isCanonicalRel C k) propInput propInput_names_smul
    (fun σ G v _ => propInput_col_smul σ G v)
    (fun G => names_nodup G _)
  have hW := (isCanonical_iff_rel _).1 (C.isCanonical n)
  refine IsCanonicalRel.ite (p := fun G => (selection G).isSome) ?_
    (hR.mono fun _ _ h => h.2) (hW.mono fun _ _ h => h.2)
  intro σ G
  rw [selection_iso (smulIso σ G)]
  cases selection G <;> simp

/-- An admissible output of the second procedure exists on every graph. -/
theorem exists_secondOutput (C : Relations.GraphCanonizer) (G : Graph n) :
    ∃ τ, SecondOutput C G τ := by
  by_cases h : (selection G).isSome
  · obtain ⟨τ, hτ⟩ := Residual.exists_isOutput_localCanon C G (I := propInput G)
      (names_nodup G (colOrZero G))
    exact ⟨τ, Or.inl ⟨h, hτ⟩⟩
  · exact ⟨_, Or.inr ⟨h, rfl⟩⟩

end GraphLinear.Propagation
