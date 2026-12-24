import GraphLinear.Refine.ClassSize

/-!
# Refinement by a set of vertices

refinement def::select. A colouring of `[n]` is a map `Fin n → ℕ`; its cells are its fibres.
A round of refinement by a vertex set `A` gives `v` the signature consisting of its colour, the
number of its neighbours in `A` and the ascending sorted list of their colours, ordered by these
three keys in turn (the ranking of lists by length and then lexicographically), and replaces the
signatures by their dense ranks. Equal new colours are equal old colours and equal multisets of
neighbour colours in `A`; in particular vertices of equal new colour have equal numbers of
neighbours in every union `U ⊆ A` of old cells. The section also fixes the vocabulary of cells:
the cell of a vertex, the colours in increasing order, the nonsingletons, refinement of
colourings and unions of cells.
-/

namespace GraphLinear.Refine

open Finset

variable {n : ℕ} {α : Type*}

/-! ### Cells of vertices, colours, nonsingletons -/

/-- The cell of the vertex `v`: the vertices of its colour. -/
def cellAt [DecidableEq α] (c : Fin n → α) (v : Fin n) : Finset (Fin n) := cell c (c v)

theorem mem_cellAt [DecidableEq α] {c : Fin n → α} {v w : Fin n} :
    w ∈ cellAt c v ↔ c w = c v :=
  mem_cell

/-- The colours that occur, in increasing order. -/
def colours (c : Fin n → ℕ) : List ℕ := (univ.image c).sort (· ≤ ·)

/-- The vertices that lie in cells with at least two vertices. -/
def nonsingletons (c : Fin n → ℕ) : Finset (Fin n) := univ.filter (fun v => 2 ≤ #(cellAt c v))

/-- The sizes of the cells, listed in increasing order of colour. -/
def cellSizeList (c : Fin n → ℕ) : List ℕ := (colours c).map (fun k => #(cell c k))

/-- `c'` refines `c`: vertices of equal `c'`-colour have equal `c`-colour. -/
def Refines (c' c : Fin n → ℕ) : Prop := ∀ v w, c' v = c' w → c v = c w

/-- `U` is a union of whole cells of `c`. -/
def IsUnionOfCells (c : Fin n → ℕ) (U : Finset (Fin n)) : Prop :=
  ∀ v w, c v = c w → (v ∈ U ↔ w ∈ U)

theorem IsUnionOfCells.of_refines {c c' : Fin n → ℕ} {U : Finset (Fin n)}
    (h : Refines c' c) (hU : IsUnionOfCells c U) : IsUnionOfCells c' U :=
  fun v w hvw => hU v w (h v w hvw)

theorem Refines.trans {c c' c'' : Fin n → ℕ} (h₁ : Refines c'' c') (h₂ : Refines c' c) :
    Refines c'' c :=
  fun v w hvw => h₂ v w (h₁ v w hvw)

theorem Refines.refl (c : Fin n → ℕ) : Refines c c := fun _ _ h => h

/-- A vertex lies in a nonsingleton cell exactly when it is not a singleton. -/
theorem mem_nonsingletons_iff {c : Fin n → ℕ} {v : Fin n} :
    v ∈ nonsingletons c ↔ ¬ IsSingleton c v := by
  have hv : v ∈ cellAt c v := mem_cell.2 rfl
  rw [nonsingletons, mem_filter, IsSingleton]
  push Not
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h
    by_cases hav : a = v
    · subst hav
      exact ⟨b, mem_cell.1 hb, Ne.symm hab⟩
    · exact ⟨a, mem_cell.1 ha, hav⟩
  · rintro ⟨w, hw, hwv⟩
    exact ⟨mem_univ v, one_lt_card.2 ⟨w, mem_cell.2 hw, v, hv, hwv⟩⟩

/-! ### A round of refinement by a set of vertices -/

/-- The multiset of the colours of the neighbours of `v` in `A`. -/
noncomputable def nbrColoursIn (G : Graph n) (c : Fin n → α) (A : Finset (Fin n)) (v : Fin n) :
    Multiset α :=
  ((nbrs G v).filter (· ∈ A)).val.map c

/-- The signature of `v` in a round by `A`: its colour, the number of its neighbours in `A` and
the ascending sorted list of their colours, compared by these keys in turn. -/
noncomputable def signatureIn [LinearOrder α] (G : Graph n) (c : Fin n → α)
    (A : Finset (Fin n)) (v : Fin n) : α ×ₗ (ℕ ×ₗ List α) :=
  toLex (c v, toLex (Multiset.card (nbrColoursIn G c A v), (nbrColoursIn G c A v).sort (· ≤ ·)))

/-- Refinement of `c` by the vertex set `A`: the new colour of `v` is the dense rank of its
signature. -/
noncomputable def refineBy [LinearOrder α] (G : Graph n) (c : Fin n → α) (A : Finset (Fin n)) :
    Fin n → ℕ :=
  Rank.denseRank (signatureIn G c A)

section RefineBy

/-- The dense ranks of a family are `0, …, k - 1` with `k` the number of distinct values. -/
private theorem image_denseRank_eq_range {β ι : Type*} [LinearOrder β] [Fintype ι] (x : ι → β) :
    univ.image (Rank.denseRank x) = range #(univ.image x) := by
  refine eq_of_subset_of_card_le (fun r hr => ?_) ?_
  · obtain ⟨v, -, rfl⟩ := mem_image.1 hr
    exact mem_range.2 (Rank.denseRank_lt_card_image x v)
  · have h : univ.image (Rank.denseRank x) = (univ.image x).image (Rank.rankIn (univ.image x)) := by
      rw [image_image]
      rfl
    rw [card_range, h, card_image_of_injOn fun a ha b hb hab => (Rank.rankIn_inj ha hb).1 hab]

variable [LinearOrder α]

/-- Two signatures agree iff the colours and the multisets of neighbour colours in `A` agree. -/
theorem signatureIn_eq_iff (G : Graph n) (c : Fin n → α) (A : Finset (Fin n)) (v w : Fin n) :
    signatureIn G c A v = signatureIn G c A w ↔
      c v = c w ∧ nbrColoursIn G c A v = nbrColoursIn G c A w := by
  rw [signatureIn, signatureIn, toLex_inj, Prod.mk.injEq, toLex_inj, Prod.mk.injEq]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  rw [← Multiset.sort_eq (nbrColoursIn G c A v) (· ≤ ·), h.2, Multiset.sort_eq]

/-- def::select: equal new colours are equal old colours and equal multisets of neighbour
colours in `A`. -/
theorem refineBy_eq_iff (G : Graph n) (c : Fin n → α) (A : Finset (Fin n)) (v w : Fin n) :
    refineBy G c A v = refineBy G c A w ↔
      c v = c w ∧ nbrColoursIn G c A v = nbrColoursIn G c A w :=
  (Rank.denseRank_eq_iff _ v w).trans (signatureIn_eq_iff G c A v w)

/-- def::select: the new colours are ordered as the signatures. -/
theorem refineBy_lt_iff (G : Graph n) (c : Fin n → α) (A : Finset (Fin n)) (v w : Fin n) :
    refineBy G c A v < refineBy G c A w ↔ signatureIn G c A v < signatureIn G c A w :=
  Rank.denseRank_lt_iff _ _ _

/-- The new colours are natural numbers below `n`. -/
theorem refineBy_lt (G : Graph n) (c : Fin n → α) (A : Finset (Fin n)) (v : Fin n) :
    refineBy G c A v < n :=
  (Rank.denseRank_lt_card _ v).trans_eq (Fintype.card_fin n)

/-- The new colours are `0, …, k - 1`, where `k` is the number of distinct signatures; listed in
increasing order, the cells are read by a scan of these colours. -/
theorem image_refineBy (G : Graph n) (c : Fin n → α) (A : Finset (Fin n)) :
    univ.image (refineBy G c A) = range #(univ.image (signatureIn G c A)) := by
  rw [show refineBy G c A = Rank.denseRank (signatureIn G c A) from rfl,
    image_denseRank_eq_range]
  congr
  funext a b
  exact Subsingleton.elim _ _

end RefineBy

/-- def::select: a round refines the old colouring. -/
theorem refineBy_refines (G : Graph n) (c : Fin n → ℕ) (A : Finset (Fin n)) :
    Refines (refineBy G c A) c :=
  fun v w h => ((refineBy_eq_iff G c A v w).1 h).1

/-- A union of old cells is a union of new cells. -/
theorem isUnionOfCells_refineBy {G : Graph n} {c : Fin n → ℕ} {U : Finset (Fin n)}
    (hU : IsUnionOfCells c U) (B : Finset (Fin n)) : IsUnionOfCells (refineBy G c B) U :=
  hU.of_refines (refineBy_refines G c B)

/-- The number of neighbours in a union `U ⊆ A` of old cells is read from the multiset of the
neighbour colours in `A`: it counts the colours of the cells of `U`. -/
theorem nbrCount_eq_countP {G : Graph n} {c : Fin n → ℕ} {A U : Finset (Fin n)}
    (hU : IsUnionOfCells c U) (hUA : U ⊆ A) (v : Fin n) :
    nbrCount G U v = Multiset.countP (· ∈ U.image c) (nbrColoursIn G c A v) := by
  classical
  rw [nbrColoursIn, Multiset.countP_map, ← filter_val, card_val, nbrCount]
  congr 1
  ext u
  simp only [mem_filter, mem_nbrs, mem_image]
  constructor
  · rintro ⟨hu, hadj⟩
    exact ⟨⟨hadj, hUA hu⟩, u, hu, rfl⟩
  · rintro ⟨⟨hadj, -⟩, u', hu', hc⟩
    exact ⟨(hU u' u hc).1 hu', hadj⟩

/-- def::select: vertices of equal new colour have equal numbers of neighbours in every union
`U ⊆ A` of old cells. -/
theorem nbrCount_eq_of_refineBy_eq {G : Graph n} {c : Fin n → ℕ} {A U : Finset (Fin n)}
    (hU : IsUnionOfCells c U) (hUA : U ⊆ A) {v w : Fin n}
    (h : refineBy G c A v = refineBy G c A w) : nbrCount G U v = nbrCount G U w := by
  rw [nbrCount_eq_countP hU hUA, nbrCount_eq_countP hU hUA, ((refineBy_eq_iff G c A v w).1 h).2]

/-- The second full round refines the first (the degree partition). -/
theorem rounds_two_refines (G : Graph n) : Refines (rounds G 2) (rounds G 1) :=
  fun _ _ h => eq_of_rounds_succ_eq h

/-- def::select: after two rounds, equal colours are equal degrees and equal multisets of
neighbour degrees. -/
theorem rounds_two_eq_iff (G : Graph n) (v w : Fin n) :
    rounds G 2 v = rounds G 2 w ↔ deg G v = deg G w ∧
      (nbrs G v).val.map (deg G) = (nbrs G w).val.map (deg G) := by
  rw [show rounds G 2 = refine G (rounds G 1) from rfl, refine_eq_iff, rounds_one_eq_iff]
  refine and_congr Iff.rfl ?_
  set S := univ.image (deg G)
  have h1 : rounds G 1 = fun u => Rank.rankIn S (deg G u) := by
    rw [show rounds G 1 = refine G (fun _ => (0 : ℕ)) from rfl, refine_const]
    rfl
  have hinj : Set.InjOn (Rank.rankIn S) (S : Set ℕ) :=
    fun a ha b hb h => (Rank.rankIn_inj ha hb).1 h
  have hmap : ∀ u : Fin n,
      nbrColours G (rounds G 1) u = ((nbrs G u).val.map (deg G)).map (Rank.rankIn S) := by
    intro u
    rw [nbrColours, h1, Multiset.map_map]
    rfl
  have hleft : ∀ u : Fin n, (((nbrs G u).val.map (deg G)).map (Rank.rankIn S)).map
      (Function.invFunOn (Rank.rankIn S) (S : Set ℕ)) = (nbrs G u).val.map (deg G) := by
    intro u
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id ((nbrs G u).val.map (deg G))]
    refine Multiset.map_congr rfl fun k hk => ?_
    obtain ⟨u', -, rfl⟩ := Multiset.mem_map.1 hk
    exact hinj.leftInvOn_invFunOn (mem_coe.2 (mem_image_of_mem _ (mem_univ u')))
  rw [hmap, hmap]
  constructor
  · intro h
    rw [← hleft v, ← hleft w, h]
  · intro h
    rw [h]

end GraphLinear.Refine
