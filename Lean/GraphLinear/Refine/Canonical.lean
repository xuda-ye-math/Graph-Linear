import GraphLinear.Refine.Basic

/-!
# Canonical labelling from a discrete invariant colouring

Listing the vertices in increasing order of colour, with ties broken by the index, numbers them
by a permutation `labelling c` of `[n]`. Relabelling `G` by it gives the graph `canonForm G c`.
When the colouring is discrete the numbering is the dense rank of the colour, so it depends only
on the colours. For an invariant colouring rule `χ` (every isomorphism carries `χ G` to `χ H`)
the canonical forms of graphs with discrete colourings are equal iff the graphs are isomorphic.
With `χ G = rounds G k` this is the correctness of the procedure that refines, checks that the
colouring is discrete and orders the vertices by colour.
-/

namespace GraphLinear.Refine

open Finset

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-! ### The labelling by colour order -/

/-- The position of `v` when the vertices are listed in increasing order of colour, ties broken by
the index. -/
noncomputable def position (c : Fin n → α) (v : Fin n) : ℕ :=
  Rank.denseRank (fun w => toLex (c w, w)) v

theorem position_lt (c : Fin n → α) (v : Fin n) : position c v < n :=
  (Rank.denseRank_lt_card _ v).trans_eq (Fintype.card_fin n)

theorem position_injective (c : Fin n → α) : Function.Injective (position c) := by
  intro v w h
  have := (Rank.denseRank_eq_iff _ v w).mp h
  rw [toLex_inj, Prod.mk.injEq] at this
  exact this.2

/-- The numbering of the vertices in increasing order of colour, ties broken by the index. -/
noncomputable def labelling (c : Fin n → α) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun v => ⟨position c v, position_lt c v⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h =>
      position_injective c (congrArg Fin.val h))

@[simp] theorem labelling_val (c : Fin n → α) (v : Fin n) :
    (labelling c v : ℕ) = position c v := rfl

/-- The labelling lists the vertices in the lexicographic order of colour and index. -/
theorem labelling_lt_iff (c : Fin n → α) (v w : Fin n) :
    labelling c v < labelling c w ↔ toLex (c v, v) < toLex (c w, w) := by
  rw [Fin.lt_def, labelling_val, labelling_val, position, position, Rank.denseRank_lt_iff]

/-- For a discrete colouring the labelling is the dense rank of the colour. -/
theorem labelling_of_isDiscrete {c : Fin n → α} (hc : IsDiscrete c) (v : Fin n) :
    (labelling c v : ℕ) = Rank.denseRank c v := by
  have hkey : Function.Injective fun w => toLex (c w, w) := fun v w h => by
    rw [toLex_inj, Prod.mk.injEq] at h
    exact h.2
  rw [labelling_val, position, Rank.denseRank_of_injective hkey, Rank.denseRank_of_injective hc]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, Prod.Lex.toLex_lt_toLex]
  refine ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩
  exact (h'.2.ne (hc h'.1)).elim

/-- For a discrete colouring the labelling lists the vertices in increasing order of colour. -/
theorem labelling_lt_iff_of_isDiscrete {c : Fin n → α} (hc : IsDiscrete c) (v w : Fin n) :
    labelling c v < labelling c w ↔ c v < c w := by
  rw [Fin.lt_def, labelling_of_isDiscrete hc, labelling_of_isDiscrete hc, Rank.denseRank_lt_iff]

/-! ### Canonical forms -/

/-- The permutation `σ` is an isomorphism from `G` onto `G` relabelled by `σ`. -/
def isoPerm (σ : Equiv.Perm (Fin n)) (G : Graph n) : G ≃g σ.simpleGraph G where
  toEquiv := σ
  map_rel_iff' := by
    intro a b
    simp

/-- The canonical form of `G` for the colouring `c`: `G` relabelled by `labelling c`. -/
noncomputable def canonForm (G : Graph n) (c : Fin n → α) : Graph n := (labelling c).simpleGraph G

/-- The labelling is an isomorphism from `G` onto its canonical form. -/
noncomputable def isoCanonForm (G : Graph n) (c : Fin n → α) : G ≃g canonForm G c :=
  isoPerm (labelling c) G

variable {G H : Graph n}

/-- An isomorphism that carries a discrete colouring `c` of `G` to the colouring `c'` of `H`
carries the labelling of `c` to that of `c'`. -/
theorem labelling_iso (φ : G ≃g H) {c c' : Fin n → α} (hc : ∀ v, c' (φ v) = c v)
    (hd : IsDiscrete c) (v : Fin n) : labelling c' (φ v) = labelling c v := by
  have hd' : IsDiscrete c' := by
    intro a b hab
    rw [← φ.apply_symm_apply a, ← φ.apply_symm_apply b, hc, hc] at hab
    simpa using congrArg φ (hd hab)
  have h := Rank.denseRank_comp_equiv c' φ.toEquiv v
  simp only [RelIso.coe_fn_toEquiv] at h
  refine Fin.ext ?_
  rw [labelling_of_isDiscrete hd', labelling_of_isDiscrete hd, ← h]
  congr 1
  funext u
  exact hc u

/-- Isomorphic graphs with corresponding discrete colourings have the same canonical form. -/
theorem canonForm_iso (φ : G ≃g H) {c c' : Fin n → α} (hc : ∀ v, c' (φ v) = c v)
    (hd : IsDiscrete c) : canonForm H c' = canonForm G c := by
  ext a b
  simp only [canonForm, Equiv.simpleGraph_apply, SimpleGraph.comap_adj]
  have hs : ∀ i, (labelling c').symm i = φ ((labelling c).symm i) := fun i => by
    rw [Equiv.symm_apply_eq, labelling_iso φ hc hd, Equiv.apply_symm_apply]
  rw [hs, hs, φ.map_adj_iff]

/-- A colouring rule is invariant when every isomorphism carries the colouring of its source to
the colouring of its target. -/
def IsInvariantColouring (χ : Graph n → Fin n → α) : Prop :=
  ∀ (G H : Graph n) (φ : G ≃g H) (v : Fin n), χ H (φ v) = χ G v

/-- The colouring after `k` rounds of refinement is an invariant colouring rule. -/
theorem isInvariantColouring_rounds (k : ℕ) :
    IsInvariantColouring (fun G : Graph n => rounds G k) :=
  fun _ _ φ v => rounds_iso φ k v

omit [LinearOrder α] in
/-- Discreteness of an invariant colouring is an isomorphism invariant. -/
theorem IsInvariantColouring.isDiscrete_iff {χ : Graph n → Fin n → α}
    (hχ : IsInvariantColouring χ) (φ : G ≃g H) : IsDiscrete (χ H) ↔ IsDiscrete (χ G) := by
  constructor
  · intro h a b hab
    rw [← hχ G H φ a, ← hχ G H φ b] at hab
    exact φ.injective (h hab)
  · intro h a b hab
    obtain ⟨a, rfl⟩ := φ.surjective a
    obtain ⟨b, rfl⟩ := φ.surjective b
    rw [hχ G H φ a, hχ G H φ b] at hab
    exact congrArg φ (h hab)

/-- Canonical labelling from a discrete invariant colouring: if `χ G` and `χ H` are discrete,
the canonical forms of `G` and `H` are equal iff `G` and `H` are isomorphic. -/
theorem canonForm_eq_iff {χ : Graph n → Fin n → α} (hχ : IsInvariantColouring χ)
    (hG : IsDiscrete (χ G)) : canonForm G (χ G) = canonForm H (χ H) ↔ Nonempty (G ≃g H) := by
  constructor
  · intro h
    refine ⟨(isoCanonForm G (χ G)).trans ?_⟩
    rw [h]
    exact (isoCanonForm H (χ H)).symm
  · rintro ⟨φ⟩
    exact (canonForm_iso φ (hχ G H φ) hG).symm

/-- The canonical form of an invariant discrete colouring is invariant under relabelling. -/
theorem canonForm_perm {χ : Graph n → Fin n → α} (hχ : IsInvariantColouring χ)
    (hG : IsDiscrete (χ G)) (σ : Equiv.Perm (Fin n)) :
    canonForm (σ.simpleGraph G) (χ (σ.simpleGraph G)) = canonForm G (χ G) :=
  canonForm_iso (H := σ.simpleGraph G) (isoPerm σ G)
    (fun v => hχ G (σ.simpleGraph G) (isoPerm σ G) v) hG

/-- The canonical labelling of the pilot: if `k` rounds of refinement give a discrete colouring
of `G`, then the canonical forms of `G` and `H` by the colours after `k` rounds are equal iff
`G` and `H` are isomorphic. -/
theorem canonForm_rounds_eq_iff (k : ℕ) (hG : IsDiscrete (rounds G k)) :
    canonForm G (rounds G k) = canonForm H (rounds H k) ↔ Nonempty (G ≃g H) :=
  canonForm_eq_iff (χ := fun G : Graph n => rounds G k) (isInvariantColouring_rounds k) hG

end GraphLinear.Refine
