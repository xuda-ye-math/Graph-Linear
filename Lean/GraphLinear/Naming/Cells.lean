import GraphLinear.Refine.RecordBuild
import GraphLinear.Refine.ClassSize
import GraphLinear.Lists.Shortlex

/-!
# Cells and words of the naming procedure

The naming procedure of propagation def::batch works with ordered lists of cells (sets of
vertices). A send of an ordered batch `S` gives every receiver `y` its *word*: the sorted list of
the indices of the cells of `S`, each repeated once for every neighbour of `y` in that cell. The
receivers with a common nonempty word form a class; the classes are ordered by the length of the
word and then lexicographically (the order of records lem::lists).

* `Cells`, `verts` (the library's `Refine.groupUnion`), `size`, `mapCells`;
* `word`, `wordClass`, `reached`, `wordClasses`;
* the properties of words: `count_word`, `word_eq_iff`, `word_eq_nil_iff`, locality
  (`word_congr`, `wordClasses_congr`) and invariance (`word_smul`, `wordClasses_smul`).
-/

namespace GraphLinear.Naming

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

variable {n : ℕ}

/-- An ordered list of cells (sets of vertices). -/
abbrev Cells (n : ℕ) := List (Finset (Fin n))

/-- The vertices of a list of cells (the union `Refine.groupUnion`). -/
abbrev verts (S : Cells n) : Finset (Fin n) := groupUnion S

/-- The total size of a list of cells (the number of vertices when the cells are disjoint). -/
def size (S : Cells n) : ℕ := (S.map Finset.card).sum

/-- Relabelling a list of cells. -/
def mapCells (σ : Equiv.Perm (Fin n)) (S : Cells n) : Cells n :=
  S.map (Finset.map σ.toEmbedding)

/-- The size of the empty list of cells. -/
@[simp] theorem size_nil : size ([] : Cells n) = 0 := rfl

@[simp] theorem size_cons (C : Finset (Fin n)) (S : Cells n) : size (C :: S) = #C + size S := by
  simp [size]

theorem size_append (S T : Cells n) : size (S ++ T) = size S + size T := by
  simp [size]

@[simp] theorem mapCells_nil (σ : Equiv.Perm (Fin n)) : mapCells σ ([] : Cells n) = [] := rfl

@[simp] theorem mapCells_cons (σ : Equiv.Perm (Fin n)) (C : Finset (Fin n)) (S : Cells n) :
    mapCells σ (C :: S) = C.map σ.toEmbedding :: mapCells σ S := rfl

@[simp] theorem length_mapCells (σ : Equiv.Perm (Fin n)) (S : Cells n) :
    (mapCells σ S).length = S.length := by
  simp [mapCells]

/-- A vertex of a list of cells lies in one of its cells. -/
theorem mem_verts {S : Cells n} {v : Fin n} : v ∈ verts S ↔ ∃ C ∈ S, v ∈ C :=
  mem_groupUnion

/-- The number of vertices is at most the total size. -/
theorem card_verts_le (S : Cells n) : #(verts S) ≤ size S := by
  induction S with
  | nil => simp
  | cons C S ih =>
    rw [show verts (C :: S) = C ∪ verts S from groupUnion_cons C S, size_cons]
    exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Relabelling a list of cells relabels its vertices. -/
theorem verts_mapCells (σ : Equiv.Perm (Fin n)) (S : Cells n) :
    verts (mapCells σ S) = (verts S).map σ.toEmbedding := by
  induction S with
  | nil => simp
  | cons C S ih =>
    rw [mapCells_cons, show verts (C.map σ.toEmbedding :: mapCells σ S) =
      C.map σ.toEmbedding ∪ verts (mapCells σ S) from groupUnion_cons _ _, ih,
      show verts (C :: S) = C ∪ verts S from groupUnion_cons C S, map_union]

/-- Relabelling a list of cells keeps its size. -/
theorem size_mapCells (σ : Equiv.Perm (Fin n)) (S : Cells n) : size (mapCells σ S) = size S := by
  induction S with
  | nil => simp
  | cons C S ih => rw [mapCells_cons, size_cons, size_cons, ih, card_map]

/-- The number of neighbours in `C` reads only the pairs between the vertex and `C`. -/
theorem Cells.nbrCount_congr {G G' : Graph n} {C : Finset (Fin n)} {y : Fin n}
    (h : ∀ x ∈ C, (G.Adj y x ↔ G'.Adj y x)) : nbrCount G C y = nbrCount G' C y := by
  unfold nbrCount
  exact congrArg Finset.card (filter_congr h)

/-- The number of neighbours in a set is carried by every relabelling. -/
theorem Cells.nbrCount_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (S : Finset (Fin n))
    (v : Fin n) : nbrCount (σ • G) (S.map σ.toEmbedding) (σ v) = nbrCount G S v := by
  unfold nbrCount
  refine Eq.trans (congrArg Finset.card ?_) (card_map σ.toEmbedding)
  ext w
  simp only [mem_filter, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, h⟩
    exact ⟨u, ⟨hu, (smul_adj_apply σ G v u).1 h⟩, rfl⟩
  · rintro ⟨u, ⟨hu, h⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, (smul_adj_apply σ G v u).2 h⟩

private theorem getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem getD_of_le {α : Type*} (l : List α) (d : α) {i : ℕ} (h : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

/-- Relabelling commutes with the difference of sets. -/
theorem Cells.map_sdiff_perm (σ : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    A.map σ.toEmbedding \ B.map σ.toEmbedding = (A \ B).map σ.toEmbedding := by
  ext v
  simp only [mem_sdiff, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, h⟩
    exact ⟨u, ⟨hu, fun hc => h ⟨u, hc, rfl⟩⟩, rfl⟩
  · rintro ⟨u, ⟨hu, h⟩, rfl⟩
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro ⟨w, hw, hwu⟩
    exact h (σ.injective hwu ▸ hw)

/-- A list of nonempty cells has at most as many cells as vertices counted with multiplicity. -/
theorem length_le_size {Q : Cells n} (h : ∀ C ∈ Q, C.Nonempty) : Q.length ≤ size Q := by
  induction Q with
  | nil => simp
  | cons C Q ih =>
    have h1 := card_pos.2 (h C List.mem_cons_self)
    have h2 := ih fun D hD => h D (List.mem_cons_of_mem _ hD)
    rw [List.length_cons, size_cons]
    omega

/-- The multiplicities in a concatenation of constant blocks. -/
private theorem count_flatMap_range (c : ℕ → ℕ) (m i : ℕ) :
    ((List.range m).flatMap fun j => List.replicate (c j) j).count i =
      if i < m then c i else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.count_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_replicate]
    by_cases h1 : i < m
    · have h2 : ¬ m = i := by omega
      simp [h1, h2, Nat.lt_succ_of_lt h1]
    · by_cases h2 : m = i
      · subst h2
        simp
      · have h3 : ¬ i < m + 1 := by omega
        simp [h1, h2, h3]

private theorem map_getD_range {α β : Type*} (S : List α) (d : α) (f : α → β) :
    ((List.range S.length).map fun i => f (S.getD i d)) = S.map f := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp [List.getElem?_eq_getElem h1]

/-- def::batch: the word of a receiver `y` for the ordered batch `S`: the nondecreasing list
containing the index `i` of the cell `S[i]` once for each neighbour of `y` in `S[i]`. -/
noncomputable def word (G : Graph n) (S : Cells n) (y : Fin n) : List ℕ :=
  (List.range S.length).flatMap fun i => List.replicate (nbrCount G (S.getD i ∅) y) i

/-- The receivers of `U` with the same word as `y`. -/
noncomputable def wordClass (G : Graph n) (S : Cells n) (U : Finset (Fin n)) (y : Fin n) :
    Finset (Fin n) :=
  U.filter fun y' => word G S y' = word G S y

/-- The receivers of `U` reached by the batch: those with a nonempty word. -/
noncomputable def reached (G : Graph n) (S : Cells n) (U : Finset (Fin n)) : Finset (Fin n) :=
  U.filter fun y => word G S y ≠ []

/-- def::batch: the classes of equal nonempty words on `U`, ordered by the length of the word and
then lexicographically (the order of records lem::lists, `Lists.shortlexKey`). -/
noncomputable def wordClasses (G : Graph n) (S : Cells n) (U : Finset (Fin n)) : Cells n :=
  (((reached G S U).image fun y => Lists.shortlexKey (word G S y)).sort (· ≤ ·)).map
    fun k => U.filter fun y => Lists.shortlexKey (word G S y) = k

/-- def::batch: the word is sorted. -/
theorem word_sorted (G : Graph n) (S : Cells n) (y : Fin n) :
    (word G S y).Pairwise (· ≤ ·) := by
  unfold word
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    exact List.pairwise_replicate.2 (Or.inr le_rfl)
  · refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro a b hab x hx y' hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
    exact hab.le

/-- def::batch: the index `i` occurs in the word once for each neighbour in the cell `S[i]`. -/
theorem count_word (G : Graph n) (S : Cells n) (y : Fin n) (i : ℕ) :
    (word G S y).count i = nbrCount G (S.getD i ∅) y := by
  unfold word
  rw [count_flatMap_range (fun j => nbrCount G (S.getD j ∅) y)]
  split_ifs with h
  · rfl
  · rw [getD_of_le _ _ (not_lt.1 h)]
    simp [nbrCount]

/-- The length of the word is the number of incidences into the batch. -/
theorem length_word (G : Graph n) (S : Cells n) (y : Fin n) :
    (word G S y).length = (S.map fun C => nbrCount G C y).sum := by
  unfold word
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  exact congrArg List.sum (map_getD_range S ∅ fun C => nbrCount G C y)

/-- The word is empty exactly when `y` has no neighbour in the batch. -/
theorem word_eq_nil_iff (G : Graph n) (S : Cells n) (y : Fin n) :
    word G S y = [] ↔ ∀ x ∈ verts S, ¬ G.Adj y x := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h x hx hadj
    obtain ⟨C, hC, hxC⟩ := mem_verts.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hC
    have h0 : (word G S y).count i = 0 := List.count_eq_zero.2 (h i)
    rw [count_word, getD_of_lt _ _ hi, nbrCount, card_eq_zero] at h0
    have hx' : x ∈ S[i].filter (G.Adj y) := mem_filter.2 ⟨hxC, hadj⟩
    rw [h0] at hx'
    simp at hx'
  · intro h i hi
    have h0 : 0 < (word G S y).count i := List.count_pos_iff.2 hi
    rw [count_word, nbrCount, card_pos] at h0
    obtain ⟨x, hx⟩ := h0
    rw [mem_filter] at hx
    have hiS : i < S.length := by
      by_contra hc
      rw [getD_of_le _ _ (not_lt.1 hc)] at hx
      simp at hx
    rw [getD_of_lt _ _ hiS] at hx
    exact h x (mem_verts.2 ⟨_, List.getElem_mem hiS, hx.1⟩) hx.2

/-- Equal words: equal numbers of neighbours in every cell of the batch. -/
theorem word_eq_iff (G : Graph n) (S : Cells n) (y y' : Fin n) :
    word G S y = word G S y' ↔ ∀ C ∈ S, nbrCount G C y = nbrCount G C y' := by
  constructor
  · intro h C hC
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hC
    have h1 := congrArg (List.count i) h
    rwa [count_word, count_word, getD_of_lt _ _ hi] at h1
  · intro h
    unfold word
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [getD_of_lt _ _ hi, h _ (List.getElem_mem hi)]

/-- Locality: the word of `y` reads only the pairs between `y` and the batch. -/
theorem word_congr {G G' : Graph n} {S : Cells n} {y : Fin n}
    (h : ∀ x ∈ verts S, (G.Adj y x ↔ G'.Adj y x)) : word G S y = word G' S y := by
  unfold word
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [getD_of_lt _ _ hi]
  rw [Cells.nbrCount_congr fun x hx => h x (mem_verts.2 ⟨_, List.getElem_mem hi, hx⟩)]

/-- prop::names (invariance), step 1: words are carried by every relabelling. -/
theorem word_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (S : Cells n) (y : Fin n) :
    word (σ • G) (mapCells σ S) (σ y) = word G S y := by
  unfold word
  rw [length_mapCells, List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have h1 : (mapCells σ S).getD i ∅ = (S.getD i ∅).map σ.toEmbedding := by
    rw [getD_of_lt _ _ (by rw [length_mapCells]; exact hi),
      getD_of_lt _ _ hi]
    simp [mapCells]
  rw [h1, Cells.nbrCount_smul]

/-- The classes are exactly the sets of receivers with one common nonempty word. -/
theorem mem_wordClasses {G : Graph n} {S : Cells n} {U C : Finset (Fin n)} :
    C ∈ wordClasses G S U ↔ ∃ y ∈ reached G S U, C = wordClass G S U y := by
  unfold wordClasses wordClass
  simp only [List.mem_map, mem_sort, mem_image]
  constructor
  · rintro ⟨k, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, filter_congr fun y' _ => Lists.shortlexKey_injective.eq_iff⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, filter_congr fun y' _ => Lists.shortlexKey_injective.eq_iff⟩

/-- The classes are pairwise disjoint. -/
theorem wordClasses_pairwise_disjoint (G : Graph n) (S : Cells n) (U : Finset (Fin n)) :
    (wordClasses G S U).Pairwise Disjoint := by
  unfold wordClasses
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ (Finset.sort_nodup _ _)
  intro k k' hk
  rw [disjoint_left]
  intro v hv hv'
  rw [mem_filter] at hv hv'
  exact hk (hv.2.symm.trans hv'.2)

/-- The classes are listed in the strict order of their words (length, then lexicographic). -/
theorem wordClasses_ordered (G : Graph n) (S : Cells n) (U : Finset (Fin n)) :
    (wordClasses G S U).Pairwise fun C D => ∀ y ∈ C, ∀ y' ∈ D,
      Lists.shortlexKey (word G S y) < Lists.shortlexKey (word G S y') := by
  unfold wordClasses
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ ((Finset.pairwise_sort _ _).imp₂
    (fun a b h1 h2 => lt_of_le_of_ne h1 h2) (Finset.sort_nodup _ _))
  intro k k' hk y hy y' hy'
  rw [mem_filter] at hy hy'
  rw [hy.2, hy'.2]
  exact hk

/-- The classes cover exactly the receivers reached; a receiver with empty word has no class. -/
theorem verts_wordClasses (G : Graph n) (S : Cells n) (U : Finset (Fin n)) :
    verts (wordClasses G S U) = reached G S U := by
  ext v
  rw [mem_verts]
  constructor
  · rintro ⟨C, hC, hv⟩
    obtain ⟨y, hy, rfl⟩ := mem_wordClasses.1 hC
    rw [wordClass, mem_filter] at hv
    rw [reached, mem_filter] at hy ⊢
    refine ⟨hv.1, ?_⟩
    rw [hv.2]
    exact hy.2
  · intro hv
    refine ⟨wordClass G S U v, mem_wordClasses.2 ⟨v, hv, rfl⟩, ?_⟩
    rw [wordClass, mem_filter]
    exact ⟨(mem_filter.1 hv).1, rfl⟩

/-- Locality of a send: the classes read only the pairs between the receivers and the batch. -/
theorem wordClasses_congr {G G' : Graph n} {S : Cells n} {U : Finset (Fin n)}
    (h : ∀ y ∈ U, ∀ x ∈ verts S, (G.Adj y x ↔ G'.Adj y x)) :
    wordClasses G S U = wordClasses G' S U := by
  have hw : ∀ y ∈ U, word G S y = word G' S y := fun y hy => word_congr (h y hy)
  have hr : reached G S U = reached G' S U := by
    unfold reached
    exact filter_congr fun y hy => by rw [hw y hy]
  unfold wordClasses
  rw [hr]
  have hi : ((reached G' S U).image fun y => Lists.shortlexKey (word G S y)) =
      (reached G' S U).image fun y => Lists.shortlexKey (word G' S y) :=
    image_congr fun y hy => by
      rw [hw y (mem_filter.1 (mem_coe.1 hy)).1]
  rw [hi]
  refine List.map_congr_left fun k _ => ?_
  exact filter_congr fun y hy => by rw [hw y hy]

/-- prop::names (invariance), step 2: the ordered classes are carried by every relabelling. -/
theorem wordClasses_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (S : Cells n)
    (U : Finset (Fin n)) :
    wordClasses (σ • G) (mapCells σ S) (U.map σ.toEmbedding) = mapCells σ (wordClasses G S U) := by
  have hw : ∀ y, word (σ • G) (mapCells σ S) (σ y) = word G S y := word_smul σ G S
  have hf : ∀ (p : List ℕ → Prop) [DecidablePred p],
      ((U.map σ.toEmbedding).filter fun y' => p (word (σ • G) (mapCells σ S) y')) =
        (U.filter fun y => p (word G S y)).map σ.toEmbedding := by
    intro p _
    ext v
    simp only [mem_filter, mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, h⟩
      rw [hw] at h
      exact ⟨u, ⟨hu, h⟩, rfl⟩
    · rintro ⟨u, ⟨hu, h⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, by rw [hw]; exact h⟩
  have hr : reached (σ • G) (mapCells σ S) (U.map σ.toEmbedding) =
      (reached G S U).map σ.toEmbedding := hf fun w => w ≠ []
  unfold wordClasses
  rw [hr]
  have hi : (((reached G S U).map σ.toEmbedding).image fun y =>
      Lists.shortlexKey (word (σ • G) (mapCells σ S) y)) =
      (reached G S U).image fun y => Lists.shortlexKey (word G S y) := by
    rw [map_eq_image, image_image]
    exact image_congr fun y _ => by simp [hw]
  rw [hi]
  refine (List.map_congr_left fun k _ => ?_).trans
    (List.map_map (g := Finset.map σ.toEmbedding)).symm
  exact hf fun w => Lists.shortlexKey w = k

/-- prop::names (cost): the receivers reached are at most the incidences of the batch. -/
theorem card_reached_le (G : Graph n) (S : Cells n) (U : Finset (Fin n)) :
    #(reached G S U) ≤ ∑ x ∈ verts S, deg G x := by
  have hsub : reached G S U ⊆ (verts S).biUnion fun x => nbrs G x := by
    intro y hy
    rw [reached, mem_filter] at hy
    have h2 : ¬ ∀ x ∈ verts S, ¬ G.Adj y x := fun hc => hy.2 ((word_eq_nil_iff G S y).2 hc)
    simp only [not_forall, not_not] at h2
    obtain ⟨x, hx, hadj⟩ := h2
    exact mem_biUnion.2 ⟨x, hx, mem_nbrs.2 hadj.symm⟩
  exact (card_le_card hsub).trans card_biUnion_le

/-- prop::names (cost): there are at most as many classes as receivers reached. -/
theorem length_wordClasses_le (G : Graph n) (S : Cells n) (U : Finset (Fin n)) :
    (wordClasses G S U).length ≤ #(reached G S U) := by
  unfold wordClasses
  rw [List.length_map, Finset.length_sort]
  exact card_image_le

end GraphLinear.Naming
