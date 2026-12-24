import GraphLinear.Kernel.Records
import GraphLinear.KernelMachine.Groups
import GraphLinear.KernelMachine.WordsLink
import GraphLinear.Routines.SortSpec

/-!
# The kernel procedure on the machine: the records from the sorted arcs

The stage `records` sorts the indices of the kernel arcs by tail, then head, then the rank of
the stored word (`srtK`, a radix sort), so that the arcs from `x` to `y` form one run of the
sorted list (`Groups`). The list of the run, the ranks of the stored words of its stored arcs,
is the record of `(x, y)` (`seg_eq_recordList`); the family of the runs has, besides the empty
list, exactly the nonempty records (`image_fam_key`), so the shortlex rank of the list of a run
is the record rank (`lsRank_fam_eq_recordRank`).
-/

namespace GraphLinear.KernelMachine

open Finset Structured Structured.Incidence Decomp HEGraph Kernel Routines Groups

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- The ranks of the stored words, by index. -/
noncomputable abbrev wvK (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) : ℕ → ℕ :=
  anum G R fun h => wordRank G (storedWord G h)

/-- The flags of the stored arcs, by index. -/
noncomputable abbrev stK (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) : ℕ → ℕ :=
  anum G R fun h => bit (IsStored G h)

/-- The record ranks of the ordered pairs of endpoints, by index. -/
noncomputable abbrev rkK (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) : ℕ → ℕ :=
  anum G R fun h => recordRank G ((kernel G).vtx h) ((kernel G).head h)

/-- The pair of endpoints of the arc of an index. -/
noncomputable def kapK (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) (j : ℕ) :
    ℕ ×ₗ ℕ :=
  toLex (tlK G R j, hdK G R j)

/-- The indices of the arcs sorted by tail, head and rank of the stored word. -/
noncomputable def srtK (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) : List ℕ :=
  csort (tlK G R) n (csort (hdK G R) n
    (sortIdx (wvK G R) (arcs G R).length (arcs G R).length))

theorem length_arcs_eq_card (hG : Peel.IsRowsOf G R) :
    (arcs G R).length = Fintype.card (KHalf G) := by
  rw [← List.toFinset_card_of_nodup (arcs_spec G hG).1, ← Finset.card_univ]
  congr 1
  ext x
  simp [(arcs_spec G hG).2 x]

/-- The ranks of the stored words are below the number of arcs. -/
theorem wordRank_lt (hG : Peel.IsRowsOf G R) (x : KHalf G) :
    wordRank G (storedWord G x) < (arcs G R).length := by
  rw [length_arcs_eq_card hG]
  exact (Rank.rankIn_lt_card (mem_image_of_mem _ (mem_univ x))).trans_le
    (card_image_le.trans (by simp))

theorem keys_lt (hG : Peel.IsRowsOf G R) {j : ℕ} (hj : j < (arcs G R).length) :
    tlK G R j < n ∧ hdK G R j < n ∧ wvK G R j < (arcs G R).length := by
  obtain ⟨x, rfl⟩ := exists_arcIdx_eq hG hj
  refine ⟨?_, ?_, ?_⟩
  · unfold tlK; rw [anum_arcIdx hG]; exact x.1.fst.2
  · unfold hdK; rw [anum_arcIdx hG]; exact ((kernel G).head x).1.2
  · unfold wvK; rw [anum_arcIdx hG]; exact wordRank_lt hG x

theorem srtK_perm (hG : Peel.IsRowsOf G R) :
    (srtK G R).Perm (List.range (arcs G R).length) := by
  have hp := sortIdx_perm (key := wvK G R) (K := (arcs G R).length)
    (N := (arcs G R).length) fun i hi => (keys_lt hG hi).2.2
  have hm : ∀ l : List ℕ, l.Perm (List.range (arcs G R).length) →
      ∀ x ∈ l, x < (arcs G R).length := fun l hl x hx => List.mem_range.1 (hl.mem_iff.1 hx)
  have h2 := csort_perm (key := hdK G R) (K := n) fun x hx => (keys_lt hG (hm _ hp x hx)).2.1
  exact (csort_perm fun x hx => (keys_lt hG (hm _ (h2.trans hp) x hx)).1).trans (h2.trans hp)

theorem length_srtK (hG : Peel.IsRowsOf G R) : (srtK G R).length = (arcs G R).length := by
  simpa using (srtK_perm hG).length_eq

theorem pairwise_srtK : (srtK G R).Pairwise
    (ByKey (tlK G R) (ByKey (hdK G R) (ByKey (wvK G R) (· < ·)))) :=
  pairwise_csort (pairwise_csort pairwise_sortIdx)

/-- The positions in the sorted list read the items of the list. -/
theorem srtK_eq_map (hG : Peel.IsRowsOf G R) :
    srtK G R = (List.range' 0 (arcs G R).length).map (sj (srtK G R)) := by
  refine List.ext_getElem (by simp [length_srtK hG]) fun p h₁ h₂ => ?_
  simp [sj, List.getElem?_eq_getElem h₁]

theorem sj_lt (hG : Peel.IsRowsOf G R) {p : ℕ} (hp : p < (arcs G R).length) :
    sj (srtK G R) p < (arcs G R).length := by
  have h : p < (srtK G R).length := by rw [length_srtK hG]; exact hp
  rw [sj, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.mem_range.1 ((srtK_perm hG).mem_iff.1 (List.getElem_mem h))

/-- **The keys are sorted**: lexicographically by tail and head along the positions, and by
the rank of the stored word inside a run. -/
theorem kq_mono (hG : Peel.IsRowsOf G R) {p p' : ℕ} (hpp : p ≤ p')
    (hp' : p' < (arcs G R).length) :
    kq (srtK G R) (kapK G R) p ≤ kq (srtK G R) (kapK G R) p' ∧
      (kq (srtK G R) (kapK G R) p = kq (srtK G R) (kapK G R) p' →
        wvK G R (sj (srtK G R) p) ≤ wvK G R (sj (srtK G R) p')) := by
  rcases Nat.eq_or_lt_of_le hpp with rfl | hlt
  · exact ⟨le_rfl, fun _ => le_rfl⟩
  have hl : p' < (srtK G R).length := by rw [length_srtK hG]; exact hp'
  have h := List.pairwise_iff_getElem.1 pairwise_srtK p p' (by omega) hl hlt
  have e : ∀ q (hq : q < (srtK G R).length), sj (srtK G R) q = (srtK G R)[q] := fun q hq => by
    simp [sj, List.getElem?_eq_getElem hq]
  simp only [kq, kapK, e p (by omega), e p' hl, Prod.Lex.toLex_le_toLex, ByKey] at h ⊢
  simp only [toLex_inj, Prod.mk.injEq]
  rcases h with h | ⟨h1, h | ⟨h2, h | ⟨_, -⟩⟩⟩
  · exact ⟨Or.inl h, fun h' => absurd h'.1 (ne_of_lt h)⟩
  · exact ⟨Or.inr ⟨h1, h.le⟩, fun h' => absurd h'.2 (ne_of_lt h)⟩
  · exact ⟨Or.inr ⟨h1, h2.le⟩, fun _ => h.le⟩
  · exact ⟨Or.inr ⟨h1, h2.le⟩, fun _ => le_of_eq ‹_›⟩

theorem kapK_arcIdx (hG : Peel.IsRowsOf G R) (x : KHalf G) :
    kapK G R (arcIdx G R x) = toLex (((kernel G).vtx x).1.val, ((kernel G).head x).1.val) := by
  unfold kapK tlK hdK
  rw [anum_arcIdx hG, anum_arcIdx hG]
  rfl

theorem kapK_eq_iff (hG : Peel.IsRowsOf G R) (x y : KHalf G) :
    kapK G R (arcIdx G R x) = kapK G R (arcIdx G R y) ↔
      (kernel G).vtx x = (kernel G).vtx y ∧ (kernel G).head x = (kernel G).head y := by
  rw [kapK_arcIdx hG, kapK_arcIdx hG, toLex_inj, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Subtype.ext (Fin.ext h1), Subtype.ext (Fin.ext h2)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl⟩

/-- The record ranks depend only on the pair of endpoints. -/
theorem rkK_congr (hG : Peel.IsRowsOf G R) {j j' : ℕ} (hj : j < (arcs G R).length)
    (hj' : j' < (arcs G R).length) (h : kapK G R j = kapK G R j') : rkK G R j = rkK G R j' := by
  obtain ⟨x, rfl⟩ := exists_arcIdx_eq hG hj
  obtain ⟨y, rfl⟩ := exists_arcIdx_eq hG hj'
  obtain ⟨h1, h2⟩ := (kapK_eq_iff hG x y).1 h
  unfold rkK
  rw [anum_arcIdx hG, anum_arcIdx hG, h1, h2]

/-! ### The indices as the arcs -/

theorem range_eq_map_arcIdx (hG : Peel.IsRowsOf G R) :
    Multiset.range (arcs G R).length = (univ : Finset (KHalf G)).val.map (arcIdx G R) := by
  refine (Multiset.Nodup.ext (Multiset.nodup_range _) ?_).2 fun j => ?_
  · refine Multiset.Nodup.map (fun x y h => ?_) univ.nodup
    rw [← getElem_arcIdx hG x, ← getElem_arcIdx hG y]
    simp only [h]
  · simp only [Multiset.mem_range, Multiset.mem_map, Finset.mem_val, mem_univ, true_and]
    constructor
    · intro hj
      exact exists_arcIdx_eq hG hj
    · rintro ⟨x, rfl⟩
      exact arcIdx_lt G hG x

/-- **The list of a run is a record.** -/
theorem seg_eq_recordList (hG : Peel.IsRowsOf G R) {q : ℕ} (hq : q < (arcs G R).length)
    (he : IsEnd (srtK G R) (kapK G R) (arcs G R).length q) (x : KHalf G)
    (hx : arcIdx G R x = sj (srtK G R) q) :
    seg (srtK G R) (stK G R) (wvK G R) (startAt (srtK G R) (kapK G R) q) (q + 1) =
      recordList G ((kernel G).vtx x) ((kernel G).head x) := by
  classical
  have hmono := fun p p' (h : p ≤ p') (h' : p' < (arcs G R).length) => (kq_mono hG h h').1
  have hsort := pairwise_seg (st := stK G R) (f := wvK G R) hq
    fun p p' h h' => (kq_mono hG h h').2
  rw [seg_eq_filter (st := stK G R) (f := wvK G R) hmono hq he] at hsort ⊢
  set c := kq (srtK G R) (kapK G R) q with hc
  set L := ((List.range' 0 (arcs G R).length).filter fun p =>
      kq (srtK G R) (kapK G R) p = c ∧ stK G R (sj (srtK G R) p) ≠ 0).map
        fun p => wvK G R (sj (srtK G R) p) with hL
  -- the record as a multiset over the indices
  have e1 : L = ((srtK G R).filter fun j => kapK G R j = c ∧ stK G R j ≠ 0).map (wvK G R) := by
    conv_rhs => rw [srtK_eq_map hG, List.filter_map, List.map_map]
    rfl
  have hm : (L : Multiset ℕ) =
      (univ.filter fun h : KHalf G => (kernel G).vtx h = (kernel G).vtx x ∧
        (kernel G).head h = (kernel G).head x ∧ IsStored G h).val.map
          fun h => wordRank G (storedWord G h) := by
    rw [e1, ← Multiset.map_coe, ← Multiset.filter_coe,
      Multiset.coe_eq_coe.2 (srtK_perm hG), ← Multiset.range, range_eq_map_arcIdx hG,
      Multiset.filter_map, Multiset.map_map, Finset.filter_val]
    refine Multiset.map_congr ?_ fun h _ => anum_arcIdx hG _ h
    refine Multiset.filter_congr fun h _ => ?_
    simp only [Function.comp_apply, hc, kq, ← hx]
    rw [kapK_eq_iff hG]
    unfold stK
    rw [anum_arcIdx hG]
    by_cases hs : IsStored G h <;> simp [bit, hs]
  calc L = (L : Multiset ℕ).sort (· ≤ ·) := by
        rw [Multiset.coe_sort, List.mergeSort_eq_self]
        exact hsort.imp fun h => by simpa using h
    _ = recordList G ((kernel G).vtx x) ((kernel G).head x) := by
        rw [hm, recordList]

/-- The list of the family at a position. -/
theorem key_fam (hG : Peel.IsRowsOf G R) {j : ℕ} (hj : j ≤ (arcs G R).length) :
    Lists.shortlexKey ((fam (srtK G R) (kapK G R) (stK G R) (wvK G R) (arcs G R).length).getD
      j []) = Lists.shortlexKey [] ∨
    ∃ x : KHalf G, arcIdx G R x = sj (srtK G R) j ∧
      IsEnd (srtK G R) (kapK G R) (arcs G R).length j ∧
      (fam (srtK G R) (kapK G R) (stK G R) (wvK G R) (arcs G R).length).getD j [] =
        recordList G ((kernel G).vtx x) ((kernel G).head x) := by
  rcases Nat.lt_or_ge j (arcs G R).length with h | h
  · rw [getD_fam_lt _ _ _ _ h, famAt]
    split_ifs with he
    · obtain ⟨x, hx⟩ := exists_arcIdx_eq hG (sj_lt hG h)
      exact Or.inr ⟨x, hx, he, seg_eq_recordList hG h he x hx⟩
    · exact Or.inl rfl
  · obtain rfl : j = (arcs G R).length := by omega
    rw [getD_fam_self]
    exact Or.inl rfl

/-- **The keys of the family are the empty key and the keys of the records.** -/
theorem image_fam_key (hG : Peel.IsRowsOf G R) :
    (List.range ((arcs G R).length + 1)).toFinset.image (fun j => Lists.shortlexKey
      ((fam (srtK G R) (kapK G R) (stK G R) (wvK G R) (arcs G R).length).getD j [])) =
    insert (Lists.shortlexKey [])
      (univ.image fun p : KVert G × KVert G => recordKey G p.1 p.2) := by
  classical
  ext k
  simp only [mem_image, List.mem_toFinset, List.mem_range, mem_insert, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases key_fam hG (j := j) (by omega) with h | ⟨x, -, -, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨((kernel G).vtx x, (kernel G).head x), by rw [h]; rfl⟩
  · rintro (rfl | ⟨⟨a, b⟩, rfl⟩)
    · exact ⟨(arcs G R).length, by omega, by rw [getD_fam_self]⟩
    · by_cases hab : recordList G a b = []
      · exact ⟨(arcs G R).length, by omega, by rw [getD_fam_self, recordKey, hab]⟩
      -- a stored arc from `a` to `b`
      obtain ⟨y, hy⟩ : ∃ y : KHalf G, (kernel G).vtx y = a ∧ (kernel G).head y = b := by
        by_contra hn
        push Not at hn
        apply hab
        unfold recordList
        rw [show (univ.filter fun h : KHalf G => (kernel G).vtx h = a ∧
            (kernel G).head h = b ∧ IsStored G h) = ∅ from
          filter_eq_empty_iff.2 fun h _ h' => hn h h'.1 h'.2.1]
        simp
      obtain ⟨p, hp, hpj⟩ := List.getElem_of_mem
        ((srtK_perm hG).mem_iff.2 (List.mem_range.2 (arcIdx_lt G hG y)))
      have hpA : p < (arcs G R).length := by rwa [length_srtK hG] at hp
      obtain ⟨q, -, hq, he, hk⟩ := exists_isEnd (srtK G R) (kapK G R)
        (A := (arcs G R).length) ((arcs G R).length - 1 - p) p (by omega)
      obtain ⟨x, hx⟩ := exists_arcIdx_eq hG (sj_lt hG hq)
      have hsj : sj (srtK G R) p = arcIdx G R y := by
        simp [sj, List.getElem?_eq_getElem hp, hpj]
      have hxy := (kapK_eq_iff hG x y).1 (by
        simp only [kq] at hk
        rw [hx, hk, hsj])
      refine ⟨q, by omega, ?_⟩
      rw [getD_fam_lt _ _ _ _ hq, famAt]
      simp only [he, ↓reduceIte]
      rw [seg_eq_recordList hG hq he x hx, hxy.1, hxy.2, hy.1, hy.2]
      rfl

/-- **The shortlex rank of the list of a run is the record rank of its pair.** -/
theorem lsRank_fam_eq (hG : Peel.IsRowsOf G R) {q : ℕ} (hq : q < (arcs G R).length)
    (he : IsEnd (srtK G R) (kapK G R) (arcs G R).length q) :
    lsRank (fam (srtK G R) (kapK G R) (stK G R) (wvK G R) (arcs G R).length) q =
      rkK G R (sj (srtK G R) q) := by
  obtain ⟨x, hx⟩ := exists_arcIdx_eq hG (sj_lt hG hq)
  unfold rkK
  rw [← hx, anum_arcIdx hG, lsRank, rankBy, length_fam, getD_fam_lt _ _ _ _ hq, famAt]
  simp only [he, ↓reduceIte]
  rw [seg_eq_recordList hG hq he x hx, recordRank]
  convert congrArg (fun S => Rank.rankIn S (recordKey G ((kernel G).vtx x) ((kernel G).head x)))
    (image_fam_key hG) using 2
  · ext k
    simp only [mem_image, List.mem_toFinset]
  · rfl

end GraphLinear.KernelMachine
