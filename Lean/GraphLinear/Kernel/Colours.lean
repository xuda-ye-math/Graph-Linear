import GraphLinear.Kernel.Accept
import GraphLinear.Lists.Shortlex

/-!
# Ranks of the colours and the named order

The colours `χ` are ordered as the queue of `kernel lem::queue` ranks them: a separate flag for
the seed colours first, then the length and the lexicographic order of the list of the colour
(records lem::lists). `chiRank` is the dense rank of the colour among the colours of all kernel
vertices. The named vertices (outside `Q`) have pairwise distinct colours; `namedPos` is the
position of a named vertex in the colour order and `IsNamedList` the list of the named vertices
in that order, which is unique and carried along by isomorphisms.

Under a change of the naming of the seeds that keeps the order of the names (the naming computed
by a machine may differ from `seedName` by such a change) the order of the colour keys is
preserved (`NamingSteps`); then `Q`, the ranks of the colours and the positions of the named
vertices do not change (`NamingSteps.ambiguousWith_eq`, `chiRank_eq`, `namedPos_eq`).
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

/-- The flag of a colour: `0` for a seed, `1` for any other vertex (`kernel def::messages`: a
separate flag for seed colours). -/
def colourFlag : Colour → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The list of a colour: the name of a seed; the entries of the at most two pairs (length, name)
of any other vertex, in order. -/
def colourList : Colour → List ℕ
  | .inl a => [a]
  | .inr ps => ps.flatMap fun p => [p.1, p.2]

/-- The key of a colour in the order in which the queue ranks the colours (`kernel lem::queue`
with records lem::lists): the flag first, then the length and the lexicographic order of the
list. -/
def colourKey (c : Colour) : ℕ ×ₗ (ℕ ×ₗ List ℕ) :=
  toLex (colourFlag c, Lists.shortlexKey (colourList c))

/-- Colours are determined by their keys. -/
theorem colourKey_injective : Function.Injective colourKey := by
  have hpairs : Function.Injective fun ps : List (ℕ × ℕ) => ps.flatMap fun p => [p.1, p.2] := by
    intro ps qs h
    induction ps generalizing qs with
    | nil =>
      cases qs with
      | nil => rfl
      | cons q qs => simp at h
    | cons p ps ih =>
      cases qs with
      | nil => simp at h
      | cons q qs =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        rw [ih h3, Prod.ext h1 h2]
  intro c d h
  have h' : (colourFlag c, Lists.shortlexKey (colourList c)) =
      (colourFlag d, Lists.shortlexKey (colourList d)) := toLex.injective h
  obtain ⟨hf, hl⟩ := Prod.mk.inj h'
  have hl' := Lists.shortlexKey_injective hl
  cases c with
  | inl a =>
    cases d with
    | inl b => simpa [colourList] using hl'
    | inr qs => simp [colourFlag] at hf
  | inr ps =>
    cases d with
    | inl b => simp [colourFlag] at hf
    | inr qs => exact congrArg Sum.inr (hpairs hl')

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The rank of the colour `χ` of a kernel vertex among the colours of all kernel vertices (the
global colour of `kernel lem::queue`). -/
noncomputable def chiRank (ℓ : ℕ) (x : KVert G) : ℕ :=
  Rank.denseRank (fun y => colourKey (chi G ℓ y)) x

/-- The named kernel vertices: those outside `Q`. -/
noncomputable def named (ℓ : ℕ) : Finset (KVert G) := univ \ ambiguousSet G ℓ

theorem mem_named {ℓ : ℕ} {x : KVert G} : x ∈ named G ℓ ↔ x ∉ ambiguousSet G ℓ := by
  simp [named]

/-- The colours of the named vertices are pairwise distinct. -/
theorem chi_injOn_named (ℓ : ℕ) : Set.InjOn (chi G ℓ) (named G ℓ) := by
  intro x hx y hy hxy
  by_contra hne
  have hx' : x ∉ ambiguousSet G ℓ := (mem_sdiff.mp (mem_coe.mp hx)).2
  exact hx' ((mem_ambiguousSet G).mpr ⟨y, Ne.symm hne, hxy.symm⟩)

/-- The position of a named vertex in the colour order: its permanent name in the small relation
and its label in the output (`kernel def::trial`: the branch vertices outside `Q` ordered by their
distinct colours). -/
noncomputable def namedPos (ℓ : ℕ) (x : KVert G) : ℕ :=
  Rank.rankIn ((named G ℓ).image fun y => colourKey (chi G ℓ y)) (colourKey (chi G ℓ x))

/-- `LN` lists the named vertices in increasing colour order. -/
def IsNamedList (ℓ : ℕ) (LN : List (KVert G)) : Prop :=
  LN.Nodup ∧ (∀ x, x ∈ LN ↔ x ∈ named G ℓ) ∧
    (LN.map fun x => colourKey (chi G ℓ x)).Pairwise (· < ·)

/-- The named list exists (sort the named vertices by their colour keys). -/
theorem exists_isNamedList (ℓ : ℕ) : ∃ LN, IsNamedList G ℓ LN := by
  classical
  let key := fun x : KVert G => colourKey (chi G ℓ x)
  let L := (named G ℓ).toList.mergeSort fun x y => decide (key x ≤ key y)
  have hperm : L.Perm (named G ℓ).toList := List.mergeSort_perm _ _
  have hnd : L.Nodup := hperm.nodup_iff.2 (named G ℓ).nodup_toList
  have hmem : ∀ x, x ∈ L ↔ x ∈ named G ℓ := fun x => by rw [hperm.mem_iff, mem_toList]
  have hs : L.Pairwise fun x y => decide (key x ≤ key y) = true :=
    List.pairwise_mergeSort (le := fun x y => decide (key x ≤ key y))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
      (fun a b => by simpa using le_total (key a) (key b)) _
  refine ⟨L, hnd, hmem, ?_⟩
  rw [List.pairwise_map]
  refine (hs.and hnd).imp_of_mem fun {a b} ha hb hab => ?_
  refine lt_of_le_of_ne (by simpa using hab.1) fun heq => hab.2 ?_
  exact chi_injOn_named G ℓ ((hmem a).1 ha) ((hmem b).1 hb) (colourKey_injective heq)

variable {G} in
/-- The named list is unique. -/
theorem IsNamedList.unique {ℓ : ℕ} {LN LN' : List (KVert G)} (h : IsNamedList G ℓ LN)
    (h' : IsNamedList G ℓ LN') : LN' = LN := by
  have hp : LN'.Perm LN := (List.perm_ext_iff_of_nodup h'.1 h.1).2 fun x => by
    rw [h.2.1, h'.2.1]
  exact List.Perm.eq_of_pairwise (le := fun x y => colourKey (chi G ℓ x) < colourKey (chi G ℓ y))
    (fun _ _ _ _ hab hba => absurd (hab.trans hba) (lt_irrefl _))
    (List.pairwise_map.1 h'.2.2) (List.pairwise_map.1 h.2.2) hp

section Iso

variable {W : Type*} [Fintype W] [DecidableEq W] {G} {G' : SimpleGraph W} [DecidableRel G'.Adj]
variable (e : G ≃g G')

/-- The ranks of the colours are invariant. -/
theorem chiRank_iso (ℓ : ℕ) (x : KVert G) :
    chiRank G' ℓ ((kernelIso e).vmap x) = chiRank G ℓ x := by
  have h := Rank.denseRank_comp_equiv (fun y => colourKey (chi G' ℓ y)) (kernelIso e).vmap x
  simp only [chi_iso] at h
  exact h.symm

/-- Membership in the named set is invariant. -/
theorem mem_named_iso (ℓ : ℕ) (x : KVert G) :
    (kernelIso e).vmap x ∈ named G' ℓ ↔ x ∈ named G ℓ := by
  simp only [named, mem_sdiff, mem_univ, true_and, mem_ambiguousSet_iso]

/-- The positions of the named vertices are invariant. -/
theorem namedPos_iso (ℓ : ℕ) (x : KVert G) :
    namedPos G' ℓ ((kernelIso e).vmap x) = namedPos G ℓ x := by
  have himg : (named G' ℓ).image (fun y => colourKey (chi G' ℓ y)) =
      (named G ℓ).image (fun y => colourKey (chi G ℓ y)) := by
    ext c
    simp only [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(kernelIso e).vmap.symm y, ?_, ?_⟩
      · rw [← mem_named_iso e ℓ, Equiv.apply_symm_apply]
        exact hy
      · rw [← chi_iso e ℓ, Equiv.apply_symm_apply]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(kernelIso e).vmap y, (mem_named_iso e ℓ y).mpr hy, by rw [chi_iso]⟩
  unfold namedPos
  rw [himg, chi_iso]

/-- The isomorphism carries the named list to the named list. -/
theorem IsNamedList.map_iso {ℓ : ℕ} {LN : List (KVert G)} (h : IsNamedList G ℓ LN) :
    IsNamedList G' ℓ (LN.map (kernelIso e).vmap) := by
  refine ⟨h.1.map (kernelIso e).vmap.injective, fun x => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := (kernelIso e).vmap.surjective x
    rw [List.mem_map_of_injective (kernelIso e).vmap.injective, h.2.1, mem_named_iso]
  · rw [List.map_map]
    have hk : ((fun x => colourKey (chi G' ℓ x)) ∘ (kernelIso e).vmap) =
        fun x => colourKey (chi G ℓ x) := funext fun x => by simp [chi_iso]
    rw [hk]
    exact h.2.2

/-- The named order is canonical: an isomorphism carries the named list of `G` to that of
`G'`. -/
theorem named_order_iso {ℓ : ℕ} {LN : List (KVert G)} {LN' : List (KVert G')}
    (h : IsNamedList G ℓ LN) (h' : IsNamedList G' ℓ LN') : LN' = LN.map (kernelIso e).vmap :=
  (h.map_iso e).unique h'

end Iso

/-- Robustness under a change of the names of the seeds that keeps their order
(`kernel def::seeds`, "consecutive names by the order of their types"). -/
structure NamingSteps : Prop where
  /-- For a naming `nm` whose values on the seeds are ordered like those of `seedName` (for
  instance the depth-`0` ranks of the types among all retained candidates, or names shifted to
  start at `1`), messages and colours change by the order isomorphism of the names, which
  preserves the order of the colour keys: the flag separates seeds from the other vertices, seeds
  compare by their names, and the lists of the other vertices compare position by position, the
  lengths unchanged and the names through the order isomorphism. -/
  colourKey_lt_iff : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ℓ : ℕ} {nm : KVert G → ℕ},
    (∀ x ∈ seeds G ℓ, ∀ y ∈ seeds G ℓ, nm x < nm y ↔ seedName G ℓ x < seedName G ℓ y) →
      ∀ x y, colourKey (chiWith G ℓ nm x) < colourKey (chiWith G ℓ nm y) ↔
        colourKey (chi G ℓ x) < colourKey (chi G ℓ y)

/-- Adding the value itself does not change its rank. -/
theorem rankIn_insert_self {β : Type*} [LinearOrder β] (s : Finset β) (b : β) :
    Rank.rankIn (insert b s) b = Rank.rankIn s b := by
  unfold Rank.rankIn
  rw [filter_insert]
  simp

/-- Two keys that induce the same strict order on `S` and the vertex `v` give the same rank of
`v` among the values on `S`. -/
theorem rankIn_image_eq_of_lt_iff_insert {ι β γ : Type*} [DecidableEq ι] [LinearOrder β]
    [LinearOrder γ] {S : Finset ι} {f : ι → β} {g : ι → γ} {v : ι}
    (h : ∀ a ∈ insert v S, ∀ b ∈ insert v S, f a < f b ↔ g a < g b) :
    Rank.rankIn (S.image f) (f v) = Rank.rankIn (S.image g) (g v) := by
  have key := Rank.rankIn_image_eq_of_lt_iff h (mem_insert_self v S)
  rwa [image_insert, image_insert, rankIn_insert_self, rankIn_insert_self] at key

namespace NamingSteps

variable (hN : NamingSteps) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] {ℓ : ℕ} {nm : KVert G → ℕ}
  (h : ∀ x ∈ seeds G ℓ, ∀ y ∈ seeds G ℓ, nm x < nm y ↔ seedName G ℓ x < seedName G ℓ y)
include hN h

/-- The colour partition does not change. -/
theorem chiWith_eq_iff (x y : KVert G) :
    chiWith G ℓ nm x = chiWith G ℓ nm y ↔ chi G ℓ x = chi G ℓ y := by
  rw [← colourKey_injective.eq_iff, ← colourKey_injective.eq_iff (a := chi G ℓ x), ← not_iff_not]
  change _ ≠ _ ↔ _ ≠ _
  rw [ne_iff_lt_or_gt, ne_iff_lt_or_gt, hN.colourKey_lt_iff G h x y, hN.colourKey_lt_iff G h y x]

/-- The set `Q` does not change. -/
theorem ambiguousWith_eq : ambiguousWith G ℓ nm = ambiguousSet G ℓ := by
  ext x
  rw [ambiguousSet, ambiguousWith, ambiguousWith, (kernel G).mem_ambiguous,
    (kernel G).mem_ambiguous]
  exact exists_congr fun y => and_congr Iff.rfl (hN.chiWith_eq_iff G h y x)

/-- The ranks of the colours do not change. -/
theorem chiRank_eq (x : KVert G) :
    Rank.denseRank (fun y => colourKey (chiWith G ℓ nm y)) x = chiRank G ℓ x :=
  Rank.rankIn_image_eq_of_lt_iff (S := univ) (fun v _ w _ => hN.colourKey_lt_iff G h v w)
    (mem_univ x)

/-- The positions of the named vertices do not change (also the rank of the colour of a vertex
of `Q` among the colours of the named vertices). -/
theorem namedPos_eq (x : KVert G) :
    Rank.rankIn ((univ \ ambiguousWith G ℓ nm).image fun y => colourKey (chiWith G ℓ nm y))
      (colourKey (chiWith G ℓ nm x)) = namedPos G ℓ x := by
  rw [hN.ambiguousWith_eq G h, namedPos, named]
  convert rankIn_image_eq_of_lt_iff_insert (S := univ \ ambiguousSet G ℓ) (v := x)
    (f := fun y => colourKey (chiWith G ℓ nm y)) (g := fun y => colourKey (chi G ℓ y))
    (fun a _ b _ => hN.colourKey_lt_iff G h a b) using 3

end NamingSteps

end GraphLinear.Kernel
