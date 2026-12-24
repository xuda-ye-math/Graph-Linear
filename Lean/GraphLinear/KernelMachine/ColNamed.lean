import GraphLinear.KernelMachine.ColFacts
import GraphLinear.KernelMachine.Encoding

/-!
# The kernel procedure on the machine: classes, named positions and lists of the colours

With `cnt r` the number of kernel vertices whose colour has the rank `r`: a kernel vertex lies in
`Q` exactly when its class has at least two vertices (`mem_ambiguousSet_iff_cnt`); the ranks of
the named vertices are the ranks with one vertex (`image_named`); the position of a named vertex
is the number of such ranks below its rank (`namedPos_eq_card`); the entry `i` of the named list
has the position `i` (`namedPos_getElem`), and the length of the list is the number of ranks with
one vertex (`length_namedList`). Sets of kernel vertices are counted and listed on the numbers of
the vertices (`card_filter_vnum`, `klist_eq`).
-/

namespace GraphLinear.KernelMachine.ColNamed

open Finset HEGraph Kernel Decomp Structured

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (ℓ : ℕ)

/-- The number of kernel vertices whose colour has the rank `r`. -/
noncomputable def cnt (r : ℕ) : ℕ := #(univ.filter fun y : KVert G => chiRank G ℓ y = r)

variable {G ℓ}

theorem chiRank_eq_iff {x y : KVert G} :
    chiRank G ℓ x = chiRank G ℓ y ↔ chi G ℓ x = chi G ℓ y := by
  unfold chiRank Rank.denseRank
  refine (Rank.rankIn_inj ?_ ?_).trans colourKey_injective.eq_iff <;> simp

theorem chiRank_lt_iff {x y : KVert G} :
    chiRank G ℓ x < chiRank G ℓ y ↔ colourKey (chi G ℓ x) < colourKey (chi G ℓ y) := by
  unfold chiRank Rank.denseRank
  exact Rank.rankIn_lt_rankIn_iff (by simp)

theorem card_kVert_le : Fintype.card (KVert G) ≤ n := by
  have := Fintype.card_subtype_le (fun v : Fin n => (coreHE G).Kept v)
  simpa using this

/-- The ranks of the colours are below `n`. -/
theorem chiRank_lt (x : KVert G) : chiRank G ℓ x < n := by
  unfold chiRank Rank.denseRank
  have h1 : #((univ : Finset (KVert G)).image fun y => colourKey (chi G ℓ y)) ≤ n :=
    card_image_le.trans (card_univ.trans_le card_kVert_le)
  exact (Rank.rankIn_lt_card (by simp)).trans_le (by convert h1)

/-- A kernel vertex lies in `Q` exactly when its class has at least two vertices. -/
theorem mem_ambiguousSet_iff_cnt (x : KVert G) :
    x ∈ ambiguousSet G ℓ ↔ 1 < cnt G ℓ (chiRank G ℓ x) := by
  rw [mem_ambiguousSet, cnt, Finset.one_lt_card]
  constructor
  · rintro ⟨y, hyx, hc⟩
    exact ⟨y, by simp [chiRank_eq_iff.2 hc], x, by simp, hyx⟩
  · rintro ⟨y, hy, z, hz, hyz⟩
    simp only [mem_filter, mem_univ, true_and] at hy hz
    by_cases hyx : y = x
    · exact ⟨z, fun h => hyz (hyx.trans h.symm), chiRank_eq_iff.1 hz⟩
    · exact ⟨y, hyx, chiRank_eq_iff.1 hy⟩

theorem one_le_cnt (x : KVert G) : 1 ≤ cnt G ℓ (chiRank G ℓ x) :=
  card_pos.2 ⟨x, by simp⟩

/-- A kernel vertex is named exactly when its class has one vertex. -/
theorem mem_named_iff_cnt (x : KVert G) : x ∈ named G ℓ ↔ cnt G ℓ (chiRank G ℓ x) = 1 := by
  rw [mem_named, mem_ambiguousSet_iff_cnt, not_lt]
  have := one_le_cnt (ℓ := ℓ) x
  omega

/-- The ranks of the named vertices are the ranks with one vertex. -/
theorem image_named :
    (named G ℓ).image (chiRank G ℓ) = (range n).filter fun r => cnt G ℓ r = 1 := by
  ext r
  simp only [mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨chiRank_lt y, (mem_named_iff_cnt y).1 hy⟩
  · rintro ⟨-, h1⟩
    obtain ⟨y, hy⟩ := card_eq_one.1 h1
    have hyr : chiRank G ℓ y = r := by
      have := hy ▸ mem_singleton_self y
      simpa using this
    exact ⟨y, (mem_named_iff_cnt y).2 (hyr ▸ h1), hyr⟩

/-- **The position of a vertex** is the number of ranks with one vertex below its rank. -/
theorem namedPos_eq_card (x : KVert G) :
    namedPos G ℓ x = #((range (chiRank G ℓ x)).filter fun r => cnt G ℓ r = 1) := by
  classical
  unfold namedPos
  have e1 : Rank.rankIn ((named G ℓ).image fun y => colourKey (chi G ℓ y))
      (colourKey (chi G ℓ x)) = Rank.rankIn ((named G ℓ).image (chiRank G ℓ)) (chiRank G ℓ x) := by
    rw [← ColFacts.rankIn_insert_self, ← ColFacts.rankIn_insert_self _ (chiRank G ℓ x)]
    convert Rank.rankIn_image_eq_of_lt_iff (S := insert x (named G ℓ))
      (f := fun y => colourKey (chi G ℓ y)) (g := chiRank G ℓ)
      (fun y _ z _ => chiRank_lt_iff.symm) (mem_insert_self _ _) using 3
    all_goals (ext; simp)
  rw [e1, image_named]
  unfold Rank.rankIn
  congr 1
  ext r
  simp only [mem_filter, mem_range]
  have := chiRank_lt (ℓ := ℓ) x
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    exact ⟨⟨by omega, h1⟩, h2⟩

/-- The entry `i` of a named list has the position `i`. -/
theorem namedPos_getElem {LN : List (KVert G)} (h : IsNamedList G ℓ LN) {i : ℕ}
    (hi : i < LN.length) : namedPos G ℓ LN[i] = i := by
  unfold namedPos
  have himg : (named G ℓ).image (fun y => colourKey (chi G ℓ y)) =
      (LN.map fun y => colourKey (chi G ℓ y)).toFinset := by
    ext k
    simp only [mem_image, List.mem_toFinset, List.mem_map]
    exact exists_congr fun y => and_congr_left fun _ => (h.2.1 y).symm
  rw [himg]
  have := ColFacts.card_filter_lt_getElem h.2.2 (i := i) (by simpa using hi)
  rw [List.getElem_map] at this
  unfold Rank.rankIn
  convert this using 3
  ext
  simp

/-- A named vertex is the entry of the named list at its position. -/
theorem getElem_namedPos {LN : List (KVert G)} (h : IsNamedList G ℓ LN) {x : KVert G}
    (hx : x ∈ named G ℓ) : ∃ hp : namedPos G ℓ x < LN.length, LN[namedPos G ℓ x] = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((h.2.1 x).2 hx)
  rw [namedPos_getElem h hi]
  exact ⟨hi, rfl⟩

/-- The length of a named list is the number of ranks with one vertex. -/
theorem length_namedList {LN : List (KVert G)} (h : IsNamedList G ℓ LN) :
    LN.length = #((range n).filter fun r => cnt G ℓ r = 1) := by
  classical
  have e1 : LN.toFinset = named G ℓ := by
    ext x
    rw [List.mem_toFinset, h.2.1]
  rw [← List.toFinset_card_of_nodup h.1, e1, ← image_named,
    card_image_of_injOn fun y hy z hz e => chi_injOn_named G ℓ hy hz (chiRank_eq_iff.1 e)]

variable (G) in
/-- A set of kernel vertices has as many members as numbers of members. -/
theorem card_filter_vnum (S : Finset (KVert G)) (fl : ℕ → Prop) [DecidablePred fl]
    (hfl : ∀ v < n, fl v ↔ ∃ x ∈ S, x.1.val = v) : #((range n).filter fl) = #S := by
  classical
  have e : (range n).filter fl = S.image fun x => x.1.val := by
    ext v
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hv, h⟩
      exact (hfl v hv).1 h
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1.2, (hfl _ x.1.2).2 ⟨x, hx, rfl⟩⟩
  rw [e, card_image_of_injective _ fun x y e => Subtype.ext (Fin.ext e)]

variable (G) in
/-- The sorted numbers of a set of kernel vertices. -/
theorem klist_eq (S : Finset (KVert G)) (fl : ℕ → Prop) [DecidablePred fl]
    (hfl : ∀ v < n, fl v ↔ ∃ x ∈ S, x.1.val = v) : klist G S = (List.range n).filter fl := by
  unfold klist
  have hs := List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort S)
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_
    (((List.pairwise_lt_range).filter _).imp le_of_lt) ?_
  · refine (List.Pairwise.map _ (fun x y (h : x < y) => ?_) hs).imp
      le_of_lt
    exact h
  · refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_range.filter _)).2 fun v => ?_
    · refine (List.Pairwise.map _ (fun x y (h : x < y) => ?_) hs).imp
        ne_of_lt
      exact h
    simp only [List.mem_map, Finset.mem_sort, List.mem_filter, List.mem_range,
      decide_eq_true_eq, vnum]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1.2, (hfl _ x.1.2).2 ⟨x, hx, rfl⟩⟩
    · rintro ⟨hv, h⟩
      exact (hfl v hv).1 h

end GraphLinear.KernelMachine.ColNamed
