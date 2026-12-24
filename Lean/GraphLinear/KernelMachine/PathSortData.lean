import GraphLinear.KernelMachine.Functional
import GraphLinear.KernelMachine.PathListSpec
import GraphLinear.KernelMachine.PathSortPasses
import GraphLinear.KernelMachine.TreeTravSpec

/-!
# The data of the path list

The passes of the stage `pathSort` are instantiated with the arrays of a graph (`pdata`): the
tails, heads and opposite arcs of the kernel arcs, the flags of the words and of the stored arcs,
and the positions in the branch list `B`.

* `chosen_iff`: an arc is kept by the passes exactly when it is kept by `pathChosen`;
* `pathList_map_arcIdx`: the path list, read through the arc indices, is the list of the kept
  indices after a stable sort by the word ranks, then by the positions of the heads, then by
  the positions of the tails: the word ranks order the words of the kept arcs as their keys, and
  the stable sorts break ties by index as the stable sort of `pathList`;
* `length_arcs_rows_le`: there are at most `2 m` kernel arcs.
-/

namespace GraphLinear.KernelMachine

open Finset Decomp HEGraph Kernel Routines Structured Structured.Incidence PathSort

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

namespace PathSort

theorem anum_eq {R : ℕ → List ℕ} {f : KHalf G → ℕ} {j : ℕ} (hj : j < (arcs G R).length) :
    anum G R f j = f (arcs G R)[j] := by
  simp [anum, atab, List.getElem?_eq_getElem hj]

theorem atab_eq_tab (R : ℕ → List ℕ) (f : KHalf G → ℕ) :
    atab G R f = tab (arcs G R).length (anum G R f) :=
  eq_tab (by simp [atab])

theorem ktab_vnum (f : KVert G → ℕ) (x : KVert G) : (ktab G f)[vnum G x]?.getD 0 = f x := by
  simp [ktab, vnum, onKernel, x.2]

theorem ktab_eq_tab (f : KVert G → ℕ) : ktab G f = tab n fun v => (ktab G f)[v]?.getD 0 :=
  eq_tab (by simp [ktab])

theorem vnum_injective : Function.Injective (vnum G) := fun _ _ h =>
  Subtype.ext (Fin.ext h)

/-- The numeric data of the arcs of `G` for the rows `R` and the branch list `B`. -/
noncomputable def pdata (R : ℕ → List ℕ) (B : List (KVert G)) : PData where
  tl := anum G R fun h => h.1.fst.val
  hd := anum G R fun h => vnum G ((kernel G).head h)
  op := anum G R fun h => arcIdx G R ((kernel G).opp h)
  ws := anum G R fun h => bit (word G h = storedWord G h)
  st := anum G R fun h => bit (IsStored G h)
  ps := fun v => (ktab G fun x => B.idxOf x)[v]?.getD 0

variable {G}

theorem ps_tl {R : ℕ → List ℕ} (B : List (KVert G)) {j : ℕ} (hj : j < (arcs G R).length) :
    (pdata G R B).ps ((pdata G R B).tl j) = B.idxOf ((kernel G).vtx (arcs G R)[j]) := by
  simp only [pdata, anum_eq G hj]
  exact ktab_vnum G _ ((kernel G).vtx (arcs G R)[j])

theorem ps_hd {R : ℕ → List ℕ} (B : List (KVert G)) {j : ℕ} (hj : j < (arcs G R).length) :
    (pdata G R B).ps ((pdata G R B).hd j) = B.idxOf ((kernel G).head (arcs G R)[j]) := by
  simp only [pdata, anum_eq G hj]
  exact ktab_vnum G _ _

theorem tl_eq_hd_iff {R : ℕ → List ℕ} (B : List (KVert G)) {j : ℕ}
    (hj : j < (arcs G R).length) :
    (pdata G R B).tl j = (pdata G R B).hd j ↔
      (kernel G).vtx (arcs G R)[j] = (kernel G).head (arcs G R)[j] := by
  simp only [pdata, anum_eq G hj]
  exact (vnum_injective G).eq_iff (a := (kernel G).vtx (arcs G R)[j])

/-- For a loop, the word is the stored word exactly when it is at most the opposite word. -/
theorem word_eq_storedWord_iff {h : KHalf G} (hl : (kernel G).vtx h = (kernel G).head h) :
    word G h = storedWord G h ↔ wordKey G h ≤ wordKey G ((kernel G).opp h) := by
  unfold storedWord
  by_cases hlt : wordKey G ((kernel G).opp h) < wordKey G h
  · rw [ite_eq_left_iff.2 fun h' => absurd ⟨hl, hlt⟩ h']
    refine ⟨fun he => ?_, fun hle => absurd hlt (not_lt.2 hle)⟩
    have : wordKey G h = wordKey G ((kernel G).opp h) := by rw [wordKey, wordKey, he]
    exact absurd hlt (by rw [this]; exact lt_irrefl _)
  · rw [ite_eq_right_iff.2 fun h' => absurd h'.2 hlt]
    exact ⟨fun _ => not_lt.1 hlt, fun _ => rfl⟩

/-- A kept arc stores its own word. -/
theorem storedWord_of_chosen {B : List (KVert G)} {h : KHalf G}
    (hc : pathChosen G B h = true) : storedWord G h = word G h := by
  rw [pathChosen_iff] at hc
  unfold storedWord
  refine ite_eq_right_iff.2 fun ⟨hl, hlt⟩ => absurd hlt ?_
  intro hlt
  rcases hc with hc | hc
  · exact hc.1 hl
  · rcases hc.2 with h1 | h1
    · exact lt_asymm h1 hlt
    · exact (lt_irrefl _) (h1.1 ▸ hlt)

variable {R : ℕ → List ℕ}

/-- **The passes keep the arcs of the path list.** -/
theorem chosen_iff (hG : Peel.IsRowsOf G R) (B : List (KVert G)) {j : ℕ}
    (hj : j < (arcs G R).length) :
    (pdata G R B).chosen j = true ↔ pathChosen G B (arcs G R)[j] = true := by
  have hop : arcIdx G R ((kernel G).opp (arcs G R)[j]) < (arcs G R).length := arcIdx_lt G hG _
  have harc : (arcs G R)[arcIdx G R ((kernel G).opp (arcs G R)[j])] =
      (kernel G).opp (arcs G R)[j] := by
    have h' : (arcs G R)[arcIdx G R ((kernel G).opp (arcs G R)[j])]? =
        some ((kernel G).opp (arcs G R)[j]) := List.getElem?_idxOf ((arcs_spec G hG).2 _)
    rw [List.getElem?_eq_getElem hop] at h'
    exact Option.some_injective _ h'
  have e1 : (pdata G R B).ws j ≠ 0 ↔ word G (arcs G R)[j] = storedWord G (arcs G R)[j] := by
    simp only [pdata, anum_eq G hj, ne_eq, bit_eq_zero_iff, not_not]
  have e2 : (pdata G R B).ws ((pdata G R B).op j) = 0 ↔ ¬ word G ((kernel G).opp (arcs G R)[j]) =
      storedWord G ((kernel G).opp (arcs G R)[j]) := by
    simp only [pdata, anum_eq G hj, anum_eq G hop, harc, bit_eq_zero_iff]
  have e3 : (pdata G R B).st j ≠ 0 ↔ IsStored G (arcs G R)[j] := by
    simp only [pdata, anum_eq G hj, ne_eq, bit_eq_zero_iff, not_not]
  have htl := tl_eq_hd_iff B hj
  have hpt := ps_tl B hj
  have hph := ps_hd B hj
  generalize (arcs G R)[j] = h at e1 e2 e3 htl hpt hph
  rw [pathChosen_iff]
  unfold PData.chosen
  by_cases hl : (kernel G).vtx h = (kernel G).head h
  · simp only [htl.2 hl, ↓reduceIte]
    have hl' : (kernel G).vtx ((kernel G).opp h) = (kernel G).head ((kernel G).opp h) := by
      rw [head_opp]
      exact hl.symm
    rw [word_eq_storedWord_iff hl] at e1
    rw [word_eq_storedWord_iff hl', (kernel G).opp_opp, not_le] at e2
    simp only [decide_eq_true_eq, e1, e2, e3, hl, ne_eq, not_true_eq_false, false_and,
      true_and, false_or]
    constructor
    · rintro ⟨hle, hlt | hst⟩
      · exact Or.inl hlt
      · rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hst⟩
    · rintro (hlt | ⟨heq, hst⟩)
      · exact ⟨hlt.le, Or.inl hlt⟩
      · exact ⟨heq.le, Or.inr hst⟩
  · have hne : ¬ (pdata G R B).tl j = (pdata G R B).hd j := fun h' => hl (htl.1 h')
    simp only [hne, ↓reduceIte, hpt, hph]
    simp [hl]

/-! ### The order of the path list -/

variable (G)

/-- The path key of the arc of an index. -/
noncomputable def pkey (R : ℕ → List ℕ) (B : List (KVert G)) (j : ℕ) :
    ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ List ℕ)) :=
  (((arcs G R)[j]?).map (pathKey G B)).getD (toLex (0, toLex (0, toLex (0, []))))

variable {G}

theorem getElem_arcIdx (hG : Peel.IsRowsOf G R) (h : KHalf G) :
    (arcs G R)[arcIdx G R h]? = some h :=
  List.getElem?_idxOf ((arcs_spec G hG).2 h)

theorem arcIdx_getElem (hG : Peel.IsRowsOf G R) {j : ℕ} (hj : j < (arcs G R).length) :
    arcIdx G R (arcs G R)[j] = j :=
  (arcs_spec G hG).1.idxOf_getElem j hj

theorem map_arcIdx_arcs (hG : Peel.IsRowsOf G R) :
    (arcs G R).map (arcIdx G R) = List.range (arcs G R).length :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by
    simp only [List.getElem_map, List.getElem_range]
    exact arcIdx_getElem hG (by simpa using h₁)

theorem card_kHalf (hG : Peel.IsRowsOf G R) : Fintype.card (KHalf G) = (arcs G R).length := by
  classical
  rw [← List.toFinset_card_of_nodup (arcs_spec G hG).1, ← Finset.card_univ]
  congr 1
  ext h
  simp [(arcs_spec G hG).2 h]

theorem card_kVert : Fintype.card (KVert G) = #(branchSet G) := by
  classical
  rw [Fintype.card_subtype]
  congr 1
  ext v
  simp [kept_iff_mem_branchSet]

theorem length_branchList {B : List (KVert G)} (hB : B.Nodup ∧ ∀ x, x ∈ B) :
    B.length = #(branchSet G) := by
  classical
  rw [← card_kVert, ← List.toFinset_card_of_nodup hB.1, ← Finset.card_univ]
  congr 1
  ext x
  simp [hB.2 x]

theorem wordRank_lt (hG : Peel.IsRowsOf G R) (h : KHalf G) :
    wordRank G (storedWord G h) < (arcs G R).length := by
  unfold wordRank
  refine (Rank.rankIn_lt_card (mem_image_of_mem _ (mem_univ h))).trans_le ?_
  exact card_image_le.trans (by rw [card_univ, card_kHalf hG])

theorem wordKey_mem (h : KHalf G) {B : List (KVert G)} (hc : pathChosen G B h = true) :
    wordKey G h ∈ univ.image fun h : KHalf G => Lists.shortlexKey (storedWord G h) :=
  mem_image.2 ⟨h, mem_univ h, by rw [storedWord_of_chosen hc]; rfl⟩

/-- **The path list in the order of the machine**: the indices of the kept arcs, sorted stably
by the word ranks, then by the positions of the heads, then by the positions of the tails. -/
theorem pathList_map_arcIdx (hG : Peel.IsRowsOf G R) {B : List (KVert G)}
    (hB : B.Nodup ∧ ∀ x, x ∈ B) :
    (pathList G R B).map (arcIdx G R) =
      (csort (fun j => (pdata G R B).ps ((pdata G R B).tl j)) #(branchSet G)
        (csort (fun j => (pdata G R B).ps ((pdata G R B).hd j)) #(branchSet G)
          (sortIdx (anum G R fun h => wordRank G (storedWord G h)) (arcs G R).length
            (arcs G R).length))).filter (pdata G R B).chosen := by
  classical
  set A := (arcs G R).length with hA
  set D := pdata G R B with hD
  set k₃ := anum G R fun h => wordRank G (storedWord G h) with hk₃
  have hidx : ∀ x : KVert G, B.idxOf x < #(branchSet G) := fun x => by
    rw [← length_branchList hB]
    exact List.idxOf_lt_length_of_mem (hB.2 x)
  have h3 : ∀ i < A, k₃ i < A := fun i hi => by rw [hk₃, anum_eq G hi]; exact wordRank_lt hG _
  have hS := sortIdx_perm h3
  have hM₂ := csort_perm (key := fun j => D.ps (D.hd j)) (K := #(branchSet G))
    (l := sortIdx k₃ A A) fun x hx => by
      have hx' := List.mem_range.1 (hS.mem_iff.1 hx)
      rw [hD, ps_hd B hx']
      exact hidx _
  have hM₁ := csort_perm (key := fun j => D.ps (D.tl j)) (K := #(branchSet G))
    (l := csort (fun j => D.ps (D.hd j)) #(branchSet G) (sortIdx k₃ A A)) fun x hx => by
      have hx' := List.mem_range.1 (hS.mem_iff.1 (hM₂.mem_iff.1 hx))
      rw [hD, ps_tl B hx']
      exact hidx _
  have hmemM : ∀ x ∈ (csort (fun j => D.ps (D.tl j)) #(branchSet G)
      (csort (fun j => D.ps (D.hd j)) #(branchSet G) (sortIdx k₃ A A))), x < A := fun x hx =>
    List.mem_range.1 (hS.mem_iff.1 (hM₂.mem_iff.1 (hM₁.mem_iff.1 hx)))
  have hfil : ((arcs G R).filter (pathChosen G B)).map (arcIdx G R) =
      (List.range A).filter D.chosen := by
    rw [← map_arcIdx_arcs hG, List.filter_map]
    congr 1
    refine List.filter_congr fun h hh => ?_
    have hi : arcIdx G R h < A := arcIdx_lt G hG h
    have e : (arcs G R)[arcIdx G R h] = h := by
      have := getElem_arcIdx hG h
      rw [List.getElem?_eq_getElem hi] at this
      exact Option.some_injective _ this
    have := chosen_iff hG B hi
    rw [e] at this
    exact Bool.eq_iff_iff.2 this.symm
  have hpk : ∀ h, pkey G R B (arcIdx G R h) = pathKey G B h := fun h => by
    simp [pkey, getElem_arcIdx hG h]
  have hmerge : (pathList G R B).map (arcIdx G R) = ((List.range A).filter D.chosen).mergeSort
      fun i j => decide (pkey G R B i ≤ pkey G R B j) := by
    rw [pathList, List.map_mergeSort (s := fun i j => decide (pkey G R B i ≤ pkey G R B j))
      fun a _ b _ => by rw [hpk, hpk], hfil]
  refine List.Perm.eq_of_pairwise (le := fun i j => pkey G R B i < pkey G R B j ∨
      (pkey G R B i = pkey G R B j ∧ i < j)) ?_ ?_ ?_ ?_
  · intro i j _ _ h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact absurd (h₁.trans h₂) (lt_irrefl _)
    · exact absurd h₁ (by rw [h₂.1]; exact lt_irrefl _)
    · exact absurd h₂ (by rw [h₁.1]; exact lt_irrefl _)
    · omega
  · rw [hmerge]
    exact TreeTrav.pairwise_mergeSort_key _ (List.pairwise_lt_range.filter _)
  · refine ((pairwise_csort (pairwise_csort pairwise_sortIdx)).filter _).imp_of_mem
      fun {i j} hi hj hij => ?_
    obtain ⟨hiM, hic⟩ := List.mem_filter.1 hi
    obtain ⟨hjM, hjc⟩ := List.mem_filter.1 hj
    have hiA := hmemM i hiM
    have hjA := hmemM j hjM
    rw [chosen_iff hG B hiA] at hic
    rw [chosen_iff hG B hjA] at hjc
    have pi : pkey G R B i = pathKey G B (arcs G R)[i] := by
      simp [pkey, List.getElem?_eq_getElem hiA]
    have pj : pkey G R B j = pathKey G B (arcs G R)[j] := by
      simp [pkey, List.getElem?_eq_getElem hjA]
    have k3i : k₃ i = Rank.rankIn (univ.image fun h : KHalf G =>
        Lists.shortlexKey (storedWord G h)) (wordKey G (arcs G R)[i]) := by
      rw [hk₃, anum_eq G hiA, storedWord_of_chosen hic]
      rfl
    have k3j : k₃ j = Rank.rankIn (univ.image fun h : KHalf G =>
        Lists.shortlexKey (storedWord G h)) (wordKey G (arcs G R)[j]) := by
      rw [hk₃, anum_eq G hjA, storedWord_of_chosen hjc]
      rfl
    have lt3 := Rank.rankIn_lt_rankIn_iff (b := wordKey G (arcs G R)[j]) (wordKey_mem _ hic)
    have eq3 := Rank.rankIn_inj (wordKey_mem _ hic) (wordKey_mem _ hjc)
    rw [← k3i, ← k3j] at lt3 eq3
    simp only [ByKey, ps_tl B hiA, ps_tl B hjA, ps_hd B hiA, ps_hd B hjA, hD] at hij
    rw [pi, pj]
    simp only [pathKey, Prod.Lex.toLex_lt_toLex, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    rcases hij with h1 | ⟨h1, h2 | ⟨h2, h3' | ⟨h3', h4⟩⟩⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
    · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, lt3.1 h3'⟩⟩)
    · exact Or.inr ⟨⟨h1, h2, eq3.1 h3'⟩, h4⟩
  · rw [hmerge]
    exact (List.mergeSort_perm _ _).trans ((hM₁.trans (hM₂.trans hS)).filter _).symm

/-- The path list has one entry for every kept arc. -/
theorem length_pathList (hG : Peel.IsRowsOf G R) {B : List (KVert G)} :
    (pathList G R B).length =
      ((List.range (arcs G R).length).filter (pdata G R B).chosen).length := by
  classical
  have hfil : ((arcs G R).filter (pathChosen G B)).map (arcIdx G R) =
      (List.range (arcs G R).length).filter (pdata G R B).chosen := by
    rw [← map_arcIdx_arcs hG, List.filter_map]
    congr 1
    refine List.filter_congr fun h hh => ?_
    have hi : arcIdx G R h < (arcs G R).length := arcIdx_lt G hG h
    have e : (arcs G R)[arcIdx G R h] = h := by
      have := getElem_arcIdx hG h
      rw [List.getElem?_eq_getElem hi] at this
      exact Option.some_injective _ this
    have := chosen_iff hG B hi
    rw [e] at this
    exact Bool.eq_iff_iff.2 this.symm
  rw [← hfil, List.length_map, pathList, List.length_mergeSort]

theorem length_flatMap_le {α β γ : Type*} {f : α → List β} {g : α → List γ}
    (hfg : ∀ v, (f v).length ≤ (g v).length) :
    ∀ l : List α, (l.flatMap f).length ≤ (l.flatMap g).length
  | [] => le_rfl
  | v :: l => by
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
    exact Nat.add_le_add (hfg v) (length_flatMap_le hfg l)

/-- **There are at most `2 m` kernel arcs**: every arc starts with a dart of the rows. -/
theorem length_arcs_rows_le (es : List (Fin n × Fin n)) :
    (arcs G (rows es)).length ≤ 2 * es.length := by
  have hes2 : ∀ e ∈ vals es, e.1 < n ∧ e.2 < n := by
    intro e he
    simp only [vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  calc (arcs G (rows es)).length
      ≤ ((List.range n).flatMap (rows es)).length := by
        unfold arcs
        exact length_flatMap_le (f := fun v => (rows es v).filterMap (arc? G v)) (g := rows es)
          (fun v => List.length_filterMap_le _ _) _
    _ = 2 * es.length := by
        rw [rows, TreeTrav.length_flatMap_row, off_eq_length (fst_mem_half hes2), length_half]
        simp [vals]

end PathSort

end GraphLinear.KernelMachine
