import GraphLinear.Kernel.Words

/-!
# The records of ordered pairs of kernel vertices

`kernel prop::completion` step 2: the record of an ordered pair `(x, y)` of kernel vertices is the
multiset of the ranks of the stored words of the stored arcs from `x` to `y`, as a sorted list
(one word per loop at `x = y`); the empty record means "no such edge". Records are ranked by the
order of records lem::lists with a reserved rank `0` for the empty record (`recordRank`), so the
pairs without an edge never need to be listed. Records and their ranks are invariant, and record
ranks separate records, also across isomorphic graphs.
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

open scoped Classical in
/-- The record of an ordered pair `(x, y)` of kernel vertices (`kernel prop::completion` step 2):
the multiset of the ranks of the stored words of the stored arcs from `x` to `y`, as a sorted list.
For `x ≠ y` these are the words of all arcs from `x` to `y`; for `x = y` one word per loop.
The empty record means "no such edge" and differs from the record `[r]` of a direct edge (`r` the
rank of the empty word). -/
noncomputable def recordList (x y : KVert G) : List ℕ :=
  ((univ.filter fun h : KHalf G =>
      (kernel G).vtx h = x ∧ (kernel G).head h = y ∧ IsStored G h).val.map
    fun h => wordRank G (storedWord G h)).sort (· ≤ ·)

/-- The key of a record in the order of records lem::lists (the empty record first). -/
noncomputable def recordKey (x y : KVert G) : ℕ ×ₗ List ℕ := Lists.shortlexKey (recordList G x y)

/-- The rank of the record of an ordered pair among the empty record and the records of all
ordered pairs of kernel vertices (the global pair colour): `0` for the empty record ("no edge",
`recordRank_eq_zero_iff`), and one more than the rank among the nonempty records otherwise. -/
noncomputable def recordRank (x y : KVert G) : ℕ :=
  Rank.rankIn (insert (Lists.shortlexKey [])
    (univ.image fun p : KVert G × KVert G => recordKey G p.1 p.2)) (recordKey G x y)

theorem recordKey_mem (x y : KVert G) :
    recordKey G x y ∈ insert (Lists.shortlexKey [])
      (univ.image fun p : KVert G × KVert G => recordKey G p.1 p.2) :=
  mem_insert_of_mem (mem_image.2 ⟨(x, y), mem_univ _, rfl⟩)

/-- The empty record has rank `0`, and only it. -/
theorem recordRank_eq_zero_iff (x y : KVert G) : recordRank G x y = 0 ↔ recordList G x y = [] := by
  have hnil : Rank.rankIn (insert (Lists.shortlexKey [])
      (univ.image fun p : KVert G × KVert G => recordKey G p.1 p.2))
      (Lists.shortlexKey []) = 0 := by
    unfold Rank.rankIn
    rw [card_eq_zero, filter_eq_empty_iff]
    intro k hk hlt
    rcases mem_insert.1 hk with rfl | hk
    · exact lt_irrefl _ hlt
    · obtain ⟨p, -, rfl⟩ := mem_image.1 hk
      rw [recordKey, Lists.shortlexKey_lt_iff] at hlt
      simp at hlt
  constructor
  · intro h
    have hk := (Rank.rankIn_inj (recordKey_mem G x y) (mem_insert_self _ _)).1 (h.trans hnil.symm)
    exact Lists.shortlexKey_injective hk
  · intro h
    rw [recordRank, recordKey, h]
    exact hnil

/-- Record ranks separate records. -/
theorem recordRank_eq_iff (x y x' y' : KVert G) :
    recordRank G x y = recordRank G x' y' ↔ recordList G x y = recordList G x' y' := by
  rw [recordRank, recordRank, Rank.rankIn_inj (recordKey_mem G x y) (recordKey_mem G x' y')]
  exact ⟨fun h => Lists.shortlexKey_injective h, fun h => by rw [recordKey, recordKey, h]⟩

section Iso

variable {G} {G' : Graph n} [DecidableRel G'.Adj] (e : G ≃g G')

/-- The records are invariant. Between distinct vertices the arcs correspond (`storedWord_iso`,
`wordRank_iso`). At a loop vertex the multiset of the stored words of all loop arcs is twice the
record multiset (exactly one arc of every loop is stored, and both have the same stored word), so
the records agree after cancelling the factor two. -/
theorem recordList_iso (x y : KVert G) :
    recordList G' ((kernelIso e).vmap x) ((kernelIso e).vmap y) = recordList G x y := by
  classical
  have hA : ∀ x y : KVert G, (univ.filter fun h : KHalf G' =>
      (kernel G').vtx h = (kernelIso e).vmap x ∧
        (kernel G').head h = (kernelIso e).vmap y).val.map (storedWord G') =
      (univ.filter fun h : KHalf G =>
        (kernel G).vtx h = x ∧ (kernel G).head h = y).val.map (storedWord G) := fun x y => by
    rw [(kernelIso e).filter_univ_eq (p := fun h => (kernel G).vtx h = x ∧ (kernel G).head h = y)
      fun k => by rw [(kernelIso e).vtx_hmap, (kernelIso e).head_hmap,
        (kernelIso e).vmap.apply_eq_iff_eq, (kernelIso e).vmap.apply_eq_iff_eq],
      map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun h _ => storedWord_iso e h
  have hS : (univ.filter fun h : KHalf G' => (kernel G').vtx h = (kernelIso e).vmap x ∧
      (kernel G').head h = (kernelIso e).vmap y ∧ IsStored G' h).val.map (storedWord G') =
      (univ.filter fun h : KHalf G => (kernel G).vtx h = x ∧ (kernel G).head h = y ∧
        IsStored G h).val.map (storedWord G) := by
    by_cases hxy : x = y
    · subst hxy
      have h1 := storedWords_add_self G' ((kernelIso e).vmap x)
      have h2 := storedWords_add_self G x
      rw [hA, ← h2] at h1
      ext a
      have := congrArg (Multiset.count a) h1
      simp only [Multiset.count_add] at this
      omega
    · have hne : (kernelIso e).vmap x ≠ (kernelIso e).vmap y :=
        (kernelIso e).vmap.injective.ne hxy
      have e1 : (univ.filter fun h : KHalf G' => (kernel G').vtx h = (kernelIso e).vmap x ∧
          (kernel G').head h = (kernelIso e).vmap y ∧ IsStored G' h) =
          univ.filter fun h : KHalf G' => (kernel G').vtx h = (kernelIso e).vmap x ∧
            (kernel G').head h = (kernelIso e).vmap y :=
        filter_congr fun h _ => ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2,
          isStored_of_ne G' (by rw [h'.1, h'.2]; exact hne)⟩⟩
      have e2 : (univ.filter fun h : KHalf G => (kernel G).vtx h = x ∧
          (kernel G).head h = y ∧ IsStored G h) =
          univ.filter fun h : KHalf G => (kernel G).vtx h = x ∧ (kernel G).head h = y :=
        filter_congr fun h _ => ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2,
          isStored_of_ne G (by rw [h'.1, h'.2]; exact hxy)⟩⟩
      rw [e1, e2, hA]
  have hR : ∀ (H : Graph n) [DecidableRel H.Adj] (a b : KVert H), recordList H a b =
      (((univ.filter fun h : KHalf H => (kernel H).vtx h = a ∧ (kernel H).head h = b ∧
        IsStored H h).val.map (storedWord H)).map (wordRank H)).sort (· ≤ ·) := by
    intro H _ a b
    rw [Multiset.map_map]
    rfl
  rw [hR, hR, hS]
  congr 2
  funext w
  exact wordRank_iso e w

include e in
/-- The dictionary of the records is invariant. -/
theorem recordDict_iso :
    insert (Lists.shortlexKey [])
        (univ.image fun p : KVert G' × KVert G' => recordKey G' p.1 p.2) =
      insert (Lists.shortlexKey [])
        (univ.image fun p : KVert G × KVert G => recordKey G p.1 p.2) := by
  congr 1
  ext k
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    obtain ⟨a0, rfl⟩ := (kernelIso e).vmap.surjective a
    obtain ⟨b0, rfl⟩ := (kernelIso e).vmap.surjective b
    exact ⟨(a0, b0), by simp only [recordKey, recordList_iso]⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨((kernelIso e).vmap a, (kernelIso e).vmap b), by simp only [recordKey, recordList_iso]⟩

/-- The ranks of the records are invariant. -/
theorem recordRank_iso (x y : KVert G) :
    recordRank G' ((kernelIso e).vmap x) ((kernelIso e).vmap y) = recordRank G x y := by
  rw [recordRank, recordRank, recordDict_iso e, recordKey, recordKey, recordList_iso]

include e in
/-- Across an isomorphism, record ranks are equal exactly when the records are equal (the
dictionary of records is invariant). -/
theorem recordRank_eq_iff_of_iso (x y : KVert G) (x' y' : KVert G') :
    recordRank G' x' y' = recordRank G x y ↔ recordList G' x' y' = recordList G x y := by
  obtain ⟨a, rfl⟩ := (kernelIso e).vmap.surjective x'
  obtain ⟨b, rfl⟩ := (kernelIso e).vmap.surjective y'
  rw [recordRank_iso, recordList_iso, recordRank_eq_iff]

end Iso

end GraphLinear.Kernel
