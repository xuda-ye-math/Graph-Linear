import GraphLinear.Kernel.ExtendRecords
import GraphLinear.KernelMachine.Arcs
import GraphLinear.KernelMachine.Positions

/-!
# The small relation on the machine: the tables read by the stage

The stage `small` reads the arrays of the kernel branch as functions on numbers: the tails
`tl`, heads `hd` and record ranks `rr` of the kernel arcs, the flags `fl` of the ambiguous
vertices, the list `qn` of the ambiguous vertices, the named positions `np`, the colour ranks
`ch` and the decoration ranks `cr`. This module evaluates them at kernel vertices and kernel
arcs, bounds the entries of the lists of the small relation (`qList_lt`), the number of kernel
arcs (`length_arcs_le_ofs`) and the record ranks (`recordRank_le`), and writes the records of a
vertex to the named vertices as a list indexed by the named positions
(`namedRecords_eq_flatMap`).
-/

namespace GraphLinear.KernelMachine.Small

open Finset Structured Structured.Incidence Decomp HEGraph Kernel Routines

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) (ℓ : ℕ)

/-- The entry `i` of a list of numbers (`0` beyond its end). -/
def at0 (l : List ℕ) (i : ℕ) : ℕ := l[i]?.getD 0

/-- The tail of the kernel arc of index `j` (array `1005`). -/
noncomputable def tl (j : ℕ) : ℕ := anum G R (fun h => h.1.fst.val) j

/-- The head of the kernel arc of index `j` (array `1006`). -/
noncomputable def hd (j : ℕ) : ℕ := anum G R (fun h => vnum G ((kernel G).head h)) j

/-- The record rank of the kernel arc of index `j` (array `1026`). -/
noncomputable def rr (j : ℕ) : ℕ :=
  anum G R (fun h => recordRank G ((kernel G).vtx h) ((kernel G).head h)) j

/-- The flag of an ambiguous vertex (array `1017`). -/
noncomputable def fl (v : ℕ) : ℕ := at0 (kflags G (ambiguousSet G ℓ)) v

/-- The ambiguous vertex of index `i` (array `1020`). -/
noncomputable def qn (i : ℕ) : ℕ := at0 (klist G (ambiguousSet G ℓ)) i

/-- The named position of a vertex (array `1018`). -/
noncomputable def np (v : ℕ) : ℕ := at0 (ktab G (namedPos G ℓ)) v

/-- The colour rank of a vertex (array `1016`). -/
noncomputable def ch (v : ℕ) : ℕ := at0 (ktab G (chiRank G ℓ)) v

/-- The decoration rank of a vertex (array `1022`). -/
noncomputable def cr (v : ℕ) : ℕ := at0 (List.ofFn fun v => bit (v ∈ core G) * coreRank G v) v

/-- The index of an ambiguous vertex in the list `1020` (the inverse array of the stage). -/
noncomputable def pq (v : ℕ) : ℕ :=
  if v ∈ (range (numAmbiguous G ℓ)).image (qn G ℓ) then (klist G (ambiguousSet G ℓ)).idxOf v
  else 0

variable {G R ℓ}

theorem anum_eq {f : KHalf G → ℕ} {j : ℕ} (hj : j < (arcs G R).length) :
    anum G R f j = f ((arcs G R)[j]) := by
  simp [anum, atab, List.getElem?_map, List.getElem?_eq_getElem hj]

theorem at0_ktab (f : KVert G → ℕ) (x : KVert G) : at0 (ktab G f) (vnum G x) = f x := by
  simp [at0, ktab, vnum, onKernel, x.2]

theorem tl_eq {j : ℕ} (hj : j < (arcs G R).length) :
    tl G R j = vnum G ((kernel G).vtx ((arcs G R)[j])) := anum_eq hj

theorem hd_eq {j : ℕ} (hj : j < (arcs G R).length) :
    hd G R j = vnum G ((kernel G).head ((arcs G R)[j])) := anum_eq hj

theorem rr_eq {j : ℕ} (hj : j < (arcs G R).length) :
    rr G R j = recordRank G ((kernel G).vtx ((arcs G R)[j])) ((kernel G).head ((arcs G R)[j])) :=
  anum_eq hj

theorem fl_eq (x : KVert G) : fl G ℓ (vnum G x) = bit (x ∈ ambiguousSet G ℓ) :=
  at0_ktab _ x

theorem np_eq (x : KVert G) : np G ℓ (vnum G x) = namedPos G ℓ x := at0_ktab _ x

theorem ch_eq (x : KVert G) : ch G ℓ (vnum G x) = chiRank G ℓ x := at0_ktab _ x

theorem cr_eq (x : KVert G) : cr G (vnum G x) = coreRank G x.1 := by
  simp [cr, at0, vnum, kVert_mem_core G x, bit]

theorem qn_eq {i : ℕ} (hi : i < numAmbiguous G ℓ) :
    qn G ℓ i = vnum G (qEnum G ℓ ⟨i, hi⟩) := by
  rw [qn, at0, Positions.klist_eq_tab, getD_tab _ hi]
  simp [hi]

theorem nodup_klist : (klist G (ambiguousSet G ℓ)).Nodup :=
  ((ambiguousSet G ℓ).sort_nodup _).map fun _ _ h => Subtype.ext (Fin.ext h)

theorem pq_qn {i : ℕ} (hi : i < numAmbiguous G ℓ) : pq G ℓ (qn G ℓ i) = i := by
  have hm : qn G ℓ i ∈ (range (numAmbiguous G ℓ)).image (qn G ℓ) :=
    mem_image_of_mem _ (mem_range.2 hi)
  have hl : i < (klist G (ambiguousSet G ℓ)).length := by simpa [klist, numAmbiguous] using hi
  simp only [pq, hm, ↓reduceIte]
  rw [qn, at0, List.getElem?_eq_getElem hl, Option.getD_some]
  exact nodup_klist.idxOf_getElem i hl

/-- The index of an ambiguous vertex in the increasing enumeration. -/
theorem exists_qEnum {x : KVert G} (hx : x ∈ ambiguousSet G ℓ) :
    ∃ i : Fin (numAmbiguous G ℓ), qEnum G ℓ i = x := by
  have : x ∈ Set.range ((ambiguousSet G ℓ).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  exact this

theorem qEnum_mem (i : Fin (numAmbiguous G ℓ)) : qEnum G ℓ i ∈ ambiguousSet G ℓ :=
  Finset.orderEmbOfFin_mem _ _ i

theorem pq_vnum {x : KVert G} (hx : x ∈ ambiguousSet G ℓ) :
    ∃ i : Fin (numAmbiguous G ℓ), qEnum G ℓ i = x ∧ pq G ℓ (vnum G x) = i := by
  obtain ⟨i, rfl⟩ := exists_qEnum hx
  exact ⟨i, rfl, by rw [← qn_eq i.2, pq_qn i.2]⟩

/-! ### Bounds -/

theorem card_named : #(named G ℓ) = (namedList G ℓ).length := by
  have h := isNamedList_namedList G ℓ
  rw [← List.toFinset_card_of_nodup h.1]
  congr 1
  ext x
  rw [List.mem_toFinset, h.2.1]

theorem namedPos_lt {y : KVert G} (hy : y ∈ named G ℓ) : namedPos G ℓ y < (namedList G ℓ).length :=
  (Rank.rankIn_lt_card (mem_image_of_mem _ hy)).trans_le (card_image_le.trans card_named.le)

theorem card_kVert_le_n : Fintype.card (KVert G) ≤ n :=
  (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le

theorem chiRank_lt (x : KVert G) : chiRank G ℓ x < n :=
  (Rank.denseRank_lt_card _ x).trans_le card_kVert_le_n

theorem coreRank_lt (x : KVert G) : coreRank G x.1 < n :=
  (Rank.rankIn_lt_card (mem_image_of_mem _ (kVert_mem_core G x))).trans_le
    (card_image_le.trans ((card_le_univ _).trans (Fintype.card_fin n).le))

variable (G R) in
theorem card_kHalf_le (hR : Peel.IsRowsOf G R) : Fintype.card (KHalf G) ≤ (arcs G R).length := by
  rw [← Finset.card_univ]
  refine (card_le_card fun h _ => List.mem_toFinset.2 ((arcs_spec G hR).2 h)).trans ?_
  exact List.toFinset_card_le _

theorem recordRank_le (hR : Peel.IsRowsOf G R) (x y : KVert G) :
    recordRank G x y ≤ (arcs G R).length := by
  have hsub : insert (Lists.shortlexKey [])
      (univ.image fun p : KVert G × KVert G => recordKey G p.1 p.2) ⊆
      insert (Lists.shortlexKey []) (univ.image fun h : KHalf G =>
        recordKey G ((kernel G).vtx h) ((kernel G).head h)) := by
    intro k hk
    rcases mem_insert.1 hk with rfl | hk
    · exact mem_insert_self _ _
    · obtain ⟨⟨p, q⟩, -, rfl⟩ := mem_image.1 hk
      by_cases hpq : recordList G p q = []
      · rw [recordKey, hpq]
        exact mem_insert_self _ _
      · obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hpq
        rw [recordList, Multiset.mem_sort, Multiset.mem_map] at hm
        obtain ⟨h, hh, -⟩ := hm
        simp only [Finset.mem_val, Finset.mem_filter] at hh
        refine mem_insert_of_mem (mem_image.2 ⟨h, mem_univ _, ?_⟩)
        rw [hh.2.1, hh.2.2.1]
  have hlt := Rank.rankIn_lt_card (recordKey_mem G x y)
  have hc := card_le_card hsub
  have hi := card_insert_le (Lists.shortlexKey [])
    (univ.image fun h : KHalf G => recordKey G ((kernel G).vtx h) ((kernel G).head h))
  have hu := (card_image_le (s := (univ : Finset (KHalf G)))
    (f := fun h : KHalf G => recordKey G ((kernel G).vtx h) ((kernel G).head h)))
  rw [card_univ] at hu
  have hk := card_kHalf_le G R hR
  unfold recordRank
  omega

/-- The entries of the list of an ambiguous vertex are below `n + A + 1`. -/
theorem qList_lt (hR : Peel.IsRowsOf G R) (x : KVert G) :
    ∀ e ∈ qList G ℓ x, e < n + (arcs G R).length + 1 := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · have := chiRank_lt (ℓ := ℓ) x
    omega
  rcases List.mem_cons.1 he with rfl | he
  · have := coreRank_lt x
    omega
  rw [namedRecords, List.mem_flatMap] at he
  obtain ⟨p, hp, he⟩ := he
  rw [Multiset.mem_sort, Multiset.mem_map] at hp
  obtain ⟨y, hy, rfl⟩ := hp
  simp only [Finset.mem_val, Finset.mem_filter] at hy
  simp only [ofLex_toLex, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · have := namedPos_lt hy.1
    have : (namedList G ℓ).length ≤ n := by
      rw [← card_named]
      exact (card_le_univ _).trans card_kVert_le_n
    omega
  · have := recordRank_le hR x y
    omega

variable (G R) in
/-- The number of kernel arcs is at most the total length of the rows. -/
theorem length_arcs_le_ofs : (arcs G R).length ≤ Peel.ofs R n := by
  have key : ∀ N, ((List.range N).flatMap fun v => (R v).filterMap (arc? G v)).length ≤
      Peel.ofs R N := by
    intro N
    induction N with
    | zero => simp [Peel.ofs]
    | succ N ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, Peel.ofs_succ]
      have := List.length_filterMap_le (arc? G N) (R N)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      omega
  exact key n

/-! ### The records to the named vertices, by position -/

theorem namedPos_injOn' {y y' : KVert G} (hy : y ∈ named G ℓ) (hy' : y' ∈ named G ℓ)
    (h : namedPos G ℓ y = namedPos G ℓ y') : y = y' :=
  namedPos_injOn G ℓ (mem_coe.2 hy) (mem_coe.2 hy') h

open scoped Classical in
/-- **The records of a vertex to the named vertices, by position**: for every position `b` of a
named vertex `y` with a nonempty record from `x`, the pair `b`, `recordRank x y`. -/
theorem namedRecords_eq_flatMap (x : KVert G) :
    namedRecords G ℓ x = (List.range (namedList G ℓ).length).flatMap fun b =>
      if h : ∃ y ∈ named G ℓ, namedPos G ℓ y = b ∧ recordList G x y ≠ [] then
        [b, recordRank G x h.choose] else [] := by
  set g : ℕ → Option (ℕ ×ₗ ℕ) := fun b =>
    if h : ∃ y ∈ named G ℓ, namedPos G ℓ y = b ∧ recordList G x y ≠ [] then
      some (toLex (b, recordRank G x h.choose)) else none with hg
  have hsort : (((named G ℓ).filter fun y => recordList G x y ≠ []).val.map
      fun y => toLex (namedPos G ℓ y, recordRank G x y)).sort (· ≤ ·) =
      (List.range (namedList G ℓ).length).filterMap g := by
    refine List.Subset.antisymm_of_pairwise (r := (· < ·)) ?_ ?_ ?_ ?_
    · have hnd : (((named G ℓ).filter fun y => recordList G x y ≠ []).val.map
          fun y => toLex (namedPos G ℓ y, recordRank G x y)).Nodup := by
        refine Multiset.Nodup.map_on (fun y hy y' hy' e => ?_) (Finset.nodup _)
        simp only [Finset.mem_val, Finset.mem_filter] at hy hy'
        exact namedPos_injOn' hy.1 hy'.1 (congrArg Prod.fst (toLex.injective e))
      have hnd' : (Multiset.sort (((named G ℓ).filter fun y => recordList G x y ≠ []).val.map
          fun y => toLex (namedPos G ℓ y, recordRank G x y)) (· ≤ ·)).Nodup := by
        rw [← Multiset.coe_nodup, Multiset.sort_eq]
        exact hnd
      exact ((Multiset.pairwise_sort _ _).and hnd').imp
        fun h => lt_of_le_of_ne h.1 h.2
    · rw [List.pairwise_filterMap]
      refine List.pairwise_lt_range.imp fun {b b'} hbb' => ?_
      intro p hp p' hp'
      simp only [hg] at hp hp'
      split_ifs at hp hp' with h1 h2
      cases hp
      cases hp'
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hbb')
    · intro p hp
      rw [Multiset.mem_sort, Multiset.mem_map] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      simp only [Finset.mem_val, Finset.mem_filter] at hy
      have hex : ∃ y' ∈ named G ℓ, namedPos G ℓ y' = namedPos G ℓ y ∧ recordList G x y' ≠ [] :=
        ⟨y, hy.1, rfl, hy.2⟩
      refine List.mem_filterMap.2 ⟨namedPos G ℓ y, List.mem_range.2 (namedPos_lt hy.1), ?_⟩
      have he : hex.choose = y := namedPos_injOn' hex.choose_spec.1 hy.1 hex.choose_spec.2.1
      simp only [hg, hex, ↓reduceDIte, he]
    · intro p hp
      obtain ⟨b, -, hb⟩ := List.mem_filterMap.1 hp
      simp only [hg] at hb
      split_ifs at hb with h
      cases hb
      rw [Multiset.mem_sort, Multiset.mem_map]
      refine ⟨h.choose, ?_, ?_⟩
      · simp only [Finset.mem_val, Finset.mem_filter]
        exact ⟨h.choose_spec.1, h.choose_spec.2.2⟩
      · rw [h.choose_spec.2.1]
  rw [namedRecords, hsort]
  have key : ∀ l : List ℕ, (l.filterMap g).flatMap (fun p => [(ofLex p).1, (ofLex p).2]) =
      l.flatMap fun b => if h : ∃ y ∈ named G ℓ, namedPos G ℓ y = b ∧ recordList G x y ≠ [] then
        [b, recordRank G x h.choose] else [] := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.filterMap_cons, List.flatMap_cons, ← ih]
      simp only [hg]
      split_ifs <;> simp
  exact key _

end GraphLinear.KernelMachine.Small
