import GraphLinear.BlocksMachine.Changes
import GraphLinear.Routines.ListSegment

/-!
# The buckets of a block change

The block change `blockMat b M q` on a pair form is computed bucket by bucket: the pairs sorted
by (row, cell of the column) form maximal runs of equal keys, and the run of the row `x` in the
cell `a` lists the ones of the row `x` in the cell `a` (`mem_run`, `mem_bucketPairs`); their
number `k` and the size `s` of the cell decide the output of the bucket. For the change of
majority (refinement lem::thin, lem::cut) the segment is complemented when `s ≤ 2 k` and copied
otherwise; for the clearing it is dropped when `k = s` and copied otherwise (`rowMaj_cell`,
`rowClear_cell`). This module holds these functional facts: the runs of a sorted list
(`Bd`, `Bd.next`, `mem_run`), the pairs and columns of a bucket, the counts of a bucket and of a
cell as cardinalities, and the bound of a nodup list of ones by the number of ones.
-/

namespace GraphLinear.BlocksMachine.BlockRun

open Finset Blocks Structured Routines

/-! ### Runs of equal keys in a sorted list -/

section Runs

variable {O : List ℕ} {ck : ℕ → ℕ}

/-- The position `j` separates the keys of `O`: every key before `j` is below every key from
`j` on. -/
def Bd (O : List ℕ) (ck : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ p p', p < j → j ≤ p' → p' < O.length → ck (O[p]?.getD 0) < ck (O[p']?.getD 0)

/-- The keys of `O` increase weakly. -/
def Mono (O : List ℕ) (ck : ℕ → ℕ) : Prop :=
  ∀ p p', p ≤ p' → p' < O.length → ck (O[p]?.getD 0) ≤ ck (O[p']?.getD 0)

theorem bd_zero : Bd O ck 0 := fun p _ hp => absurd hp (Nat.not_lt_zero p)

theorem getD_eq {l : List ℕ} {i : ℕ} (h : i < l.length) : l[i]?.getD 0 = l[i] := by
  rw [List.getElem?_eq_getElem h, Option.getD_some]

/-- A list sorted by a key with ties in increasing order has weakly increasing keys. -/
theorem mono_of_pairwise {r : ℕ → ℕ → Prop} (h : O.Pairwise (ByKey ck r)) : Mono O ck := by
  intro p p' hpp' hp'
  rcases hpp'.lt_or_eq with hlt | rfl
  · rw [getD_eq (by omega), getD_eq hp']
    rcases List.pairwise_iff_getElem.1 h p p' (by omega) hp' hlt with h' | ⟨h', -⟩
    · exact h'.le
    · exact h'.le
  · exact le_rfl

/-- The end of a run of equal keys starting at a separating position separates again. -/
theorem Bd.next {j₀ j₁ : ℕ} (hm : Mono O ck) (hb : Bd O ck j₀) (h01 : j₀ < j₁)
    (h1 : j₁ ≤ O.length)
    (hrun : ∀ t, j₀ ≤ t → t < j₁ → ck (O[t]?.getD 0) = ck (O[j₀]?.getD 0))
    (hend : j₁ = O.length ∨ ck (O[j₁]?.getD 0) ≠ ck (O[j₀]?.getD 0)) : Bd O ck j₁ := by
  intro p p' hp hp' hp'l
  by_cases h : p < j₀
  · exact hb p p' h (by omega) hp'l
  · rw [hrun p (by omega) hp]
    have e1 := hm j₀ j₁ h01.le (by omega)
    have e2 := hm j₁ p' hp' hp'l
    rcases hend with e | e
    · omega
    · omega

theorem length_run {j₀ j₁ : ℕ} (h1 : j₁ ≤ O.length) :
    ((O.drop j₀).take (j₁ - j₀)).length = j₁ - j₀ := by
  simp only [List.length_take, List.length_drop]
  omega

/-- **The members of a run.** For a list `O` listing `0, …, N - 1` with weakly increasing keys,
the maximal run of equal keys from a separating position `j₀` to `j₁` lists exactly the items
with the key of `O[j₀]`. -/
theorem mem_run {N j₀ j₁ : ℕ} (hm : Mono O ck) (hb : Bd O ck j₀) (h01 : j₀ < j₁)
    (h1 : j₁ ≤ O.length)
    (hrun : ∀ t, j₀ ≤ t → t < j₁ → ck (O[t]?.getD 0) = ck (O[j₀]?.getD 0))
    (hend : j₁ = O.length ∨ ck (O[j₁]?.getD 0) ≠ ck (O[j₀]?.getD 0))
    (hO : ∀ i, i ∈ O ↔ i < N) (i : ℕ) :
    i ∈ (O.drop j₀).take (j₁ - j₀) ↔ i < N ∧ ck i = ck (O[j₀]?.getD 0) := by
  constructor
  · intro hi
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hi
    rw [length_run h1] at ht
    simp only [List.getElem_take, List.getElem_drop]
    refine ⟨(hO _).1 (List.getElem_mem _), ?_⟩
    have := hrun (j₀ + t) (by omega) (by omega)
    rwa [getD_eq (by omega)] at this
  · rintro ⟨hiN, hck⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 ((hO i).2 hiN)
    have hb1 := Bd.next hm hb h01 h1 hrun hend
    have ht0 : j₀ ≤ t := by
      by_contra h
      have := hb t j₀ (by omega) le_rfl (by omega)
      rw [getD_eq ht] at this
      omega
    have ht1 : t < j₁ := by
      by_contra h
      have := hb1 j₀ t h01 (by omega) ht
      rw [getD_eq ht] at this
      omega
    refine List.mem_iff_getElem.2 ⟨t - j₀, by rw [length_run h1]; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop]
    congr 1
    omega

end Runs

/-! ### The pairs of a bucket -/

section Pairs

variable {u : ℕ}

/-- The pair at the index `i` of a pair list. -/
def pr (P : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ := P[i]?.getD (0, 0)

/-- The row of the pair `i`. -/
def rowK (P : List (ℕ × ℕ)) (i : ℕ) : ℕ := (pr P i).1

/-- The cell (colour) of the column of the pair `i`. -/
def colK (q : Fin u → ℕ) (P : List (ℕ × ℕ)) (i : ℕ) : ℕ := natCol q (pr P i).2

/-- The combined key (row, cell of the column) of the pair `i`, for cells below `u`. -/
def ckey (q : Fin u → ℕ) (P : List (ℕ × ℕ)) (i : ℕ) : ℕ := rowK P i * u + colK q P i

theorem pr_eq {P : List (ℕ × ℕ)} {i : ℕ} (h : i < P.length) : pr P i = P[i] := by
  rw [pr, List.getElem?_eq_getElem h, Option.getD_some]

theorem pr_mem {P : List (ℕ × ℕ)} {i : ℕ} (h : i < P.length) : pr P i ∈ P := by
  rw [pr_eq h]
  exact List.getElem_mem h

theorem natCol_lt {q : Fin u → ℕ} (hq : ∀ x, q x < u) {z : ℕ} (hz : z < u) : natCol q z < u := by
  simp only [natCol, hz, ↓reduceDIte]
  exact hq _

theorem colK_lt {q : Fin u → ℕ} (hq : ∀ x, q x < u) {M : Mat u} {P : List (ℕ × ℕ)}
    (hP : PairsOf M P) {i : ℕ} (hi : i < P.length) : colK q P i < u :=
  natCol_lt hq (hP.lt (pr_mem hi)).2

theorem rowK_lt {M : Mat u} {P : List (ℕ × ℕ)} (hP : PairsOf M P) {i : ℕ} (hi : i < P.length) :
    rowK P i < u :=
  (hP.lt (pr_mem hi)).1

/-- Equal combined keys are equal (row, cell) pairs. -/
theorem ckey_eq_iff {q : Fin u → ℕ} {P : List (ℕ × ℕ)} {i i' : ℕ} (h : colK q P i < u)
    (h' : colK q P i' < u) :
    ckey q P i = ckey q P i' ↔ rowK P i = rowK P i' ∧ colK q P i = colK q P i' := by
  unfold ckey
  constructor
  · intro e
    rcases lt_trichotomy (rowK P i) (rowK P i') with hl | hl | hl
    · have : (rowK P i + 1) * u ≤ rowK P i' * u := Nat.mul_le_mul_right u hl
      have e2 : (rowK P i + 1) * u = rowK P i * u + u := by ring
      omega
    · rw [hl] at e
      exact ⟨hl, by omega⟩
    · have : (rowK P i' + 1) * u ≤ rowK P i * u := Nat.mul_le_mul_right u hl
      have e2 : (rowK P i' + 1) * u = rowK P i' * u + u := by ring
      omega
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

theorem ckey_lt {q : Fin u → ℕ} (hq : ∀ x, q x < u) {M : Mat u} {P : List (ℕ × ℕ)}
    (hP : PairsOf M P) {i : ℕ} (hi : i < P.length) : ckey q P i < u * u := by
  have h1 := rowK_lt hP hi
  have h2 := colK_lt hq hP hi
  unfold ckey
  have : (rowK P i + 1) * u ≤ u * u := Nat.mul_le_mul_right u h1
  have e2 : (rowK P i + 1) * u = rowK P i * u + u := by ring
  omega

variable {M : Mat u} {q : Fin u → ℕ} {P : List (ℕ × ℕ)}

/-- The pairs of a bucket: the pairs of the row `x` with a column in the cell `a`. -/
theorem mem_bucketPairs {Bk : List ℕ} {x a : ℕ}
    (hBk : ∀ i, i ∈ Bk ↔ i < P.length ∧ rowK P i = x ∧ colK q P i = a) (p : ℕ × ℕ) :
    p ∈ Bk.map (pr P) ↔ p ∈ P ∧ p.1 = x ∧ natCol q p.2 = a := by
  constructor
  · rintro hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hiN, h1, h2⟩ := (hBk i).1 hi
    exact ⟨pr_mem hiN, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    refine List.mem_map.2 ⟨i, (hBk i).2 ⟨hi, ?_, ?_⟩, pr_eq hi⟩
    · rw [rowK, pr_eq hi]; exact h1
    · rw [colK, pr_eq hi]; exact h2

theorem nodup_bucketPairs (hP : PairsOf M P) {Bk : List ℕ} (hnd : Bk.Nodup)
    (hlt : ∀ i ∈ Bk, i < P.length) : (Bk.map (pr P)).Nodup := by
  refine hnd.map_on fun i hi j hj e => ?_
  rw [pr_eq (hlt i hi), pr_eq (hlt j hj)] at e
  exact (hP.1.getElem_inj_iff).1 e

/-- The columns of a bucket. -/
theorem mem_bucketCols {Bk : List ℕ} {x a : ℕ}
    (hBk : ∀ i, i ∈ Bk ↔ i < P.length ∧ rowK P i = x ∧ colK q P i = a) (z : ℕ) :
    z ∈ Bk.map (fun i => (pr P i).2) ↔ (x, z) ∈ P ∧ natCol q z = a := by
  rw [show (fun i => (pr P i).2) = Prod.snd ∘ pr P from rfl, ← List.map_map, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h0, h1, h2⟩ := (mem_bucketPairs hBk p).1 hp
    rw [← h1]
    exact ⟨h0, h2⟩
  · rintro ⟨h0, h2⟩
    exact ⟨(x, z), (mem_bucketPairs hBk _).2 ⟨h0, rfl, h2⟩, rfl⟩

theorem nodup_bucketCols (hP : PairsOf M P) {Bk : List ℕ} {x a : ℕ} (hnd : Bk.Nodup)
    (hBk : ∀ i, i ∈ Bk ↔ i < P.length ∧ rowK P i = x ∧ colK q P i = a) :
    (Bk.map (fun i => (pr P i).2)).Nodup := by
  refine hnd.map_on fun i hi j hj e => ?_
  obtain ⟨hi', ri, -⟩ := (hBk i).1 hi
  obtain ⟨hj', rj, -⟩ := (hBk j).1 hj
  have e' : pr P i = pr P j := Prod.ext (by rw [← rowK, ← rowK, ri, rj]) e
  rw [pr_eq hi', pr_eq hj'] at e'
  exact (hP.1.getElem_inj_iff).1 e'

/-- A one of `M` lies in the pair list. -/
theorem mem_pairs_iff (hP : PairsOf M P) (x y : Fin u) : (x.val, y.val) ∈ P ↔ M x y = true := by
  rw [hP.2]
  constructor
  · rintro ⟨x', y', h, e⟩
    simp only [Prod.mk.injEq] at e
    rwa [Fin.ext e.1, Fin.ext e.2]
  · intro h
    exact ⟨x, y, h, rfl⟩

end Pairs

/-! ### Counts as cardinalities -/

section Counts

variable {u : ℕ}

/-- A nodup list of the values of the points of `Fin u` with a property has the number of those
points as its length. -/
theorem length_eq_card {L : List ℕ} (hL : L.Nodup) {p : Fin u → Prop} [DecidablePred p]
    (h : ∀ z, z ∈ L ↔ ∃ y : Fin u, p y ∧ z = y.val) : L.length = #(univ.filter p) := by
  rw [← List.toFinset_card_of_nodup hL]
  have e : L.toFinset = (univ.filter p).map Fin.valEmbedding := by
    ext z
    simp only [List.mem_toFinset, h, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  rw [e, card_map]

/-- The points of the cell `a`, in increasing order. -/
def cellL (q : Fin u → ℕ) (a : ℕ) : List ℕ := (List.range u).filter fun z => natCol q z = a

theorem mem_cellL {q : Fin u → ℕ} {a z : ℕ} :
    z ∈ cellL q a ↔ ∃ y : Fin u, q y = a ∧ z = y.val := by
  simp only [cellL, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    simpa only [natCol, hz, ↓reduceDIte] using h
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, by rw [natCol_val]; exact hy⟩

theorem nodup_cellL (q : Fin u → ℕ) (a : ℕ) : (cellL q a).Nodup :=
  List.nodup_range.filter _

/-- The size of the cell `a`. -/
theorem length_cellL (q : Fin u → ℕ) (a : ℕ) :
    (cellL q a).length = #(univ.filter fun y : Fin u => q y = a) :=
  length_eq_card (nodup_cellL q a) fun _ => mem_cellL

/-- The machine form of the cell sizes: the count of the keys `a` among `0, …, u - 1`. -/
theorem deg_keyed_eq {key : ℕ → ℕ} {q : Fin u → ℕ} (hk : ∀ i < u, key i = natCol q i) (a : ℕ) :
    Incidence.deg (keyed key (List.range u)) a = (cellL q a).length := by
  rw [Incidence.deg, row_keyed, cellL]
  congr 1
  exact List.filter_congr fun z hz => by rw [hk z (List.mem_range.1 hz)]

end Counts

/-! ### The block changes on one cell of a row -/

section Cells

variable {u : ℕ} (M : Mat u) (q : Fin u → ℕ)

/-- The ones of the row `x` in the cell `a`. -/
def rowCell (x : Fin u) (a : ℕ) : Finset (Fin u) := univ.filter fun y => q y = a ∧ M x y = true

/-- The cell `a`. -/
def cellF (a : ℕ) : Finset (Fin u) := univ.filter fun y => q y = a

theorem rowCell_subset (x : Fin u) (a : ℕ) : rowCell M q x a ⊆ cellF q a := fun y hy => by
  simp only [rowCell, cellF, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact hy.1

/-- The change of majority on a cell: complemented when the row has at least half of it. -/
theorem rowMaj_cell (x y : Fin u) :
    rowMaj M q x y =
      xor (M x y) (decide (#(cellF q (q y)) ≤ 2 * #(rowCell M q x (q y)))) := by
  simp only [rowMaj, maj, cellOn, rowCell, cellF, Finset.filter_filter]
  congr

/-- The clearing on a cell: dropped when the row fills it. -/
theorem rowClear_cell (x y : Fin u) :
    rowClear M q x y = (M x y && !decide (#(rowCell M q x (q y)) = #(cellF q (q y)))) := by
  simp only [rowClear]
  congr 2
  refine decide_eq_decide.2 ⟨fun h => ?_, fun h z hz => ?_⟩
  · congr 1
    ext z
    simp only [rowCell, cellF, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hz
    exact h z (mem_cellOn.2 ⟨mem_univ _, hz⟩)
  · have e := Finset.eq_of_subset_of_card_le (rowCell_subset M q x (q y)) h.symm.le
    have hz' : z ∈ cellF q (q y) := by
      simp only [cellF, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_cellOn.1 hz).2
    rw [← e] at hz'
    simp only [rowCell, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
    exact hz'.2

/-- A one of a block change has a one of the row in the same cell. -/
theorem exists_of_blockMat {b : Bool} {x y : Fin u} (h : blockMat b M q x y = true) :
    ∃ y', M x y' = true ∧ q y' = q y := by
  cases b
  · simp only [blockMat, rowClear, Bool.and_eq_true] at h
    exact ⟨y, h.1, rfl⟩
  · by_cases hm : M x y = true
    · exact ⟨y, hm, rfl⟩
    simp only [blockMat, rowMaj_cell, hm, Bool.false_xor, decide_eq_true_eq] at h
    have h1 : 0 < #(cellF q (q y)) :=
      Finset.card_pos.2 ⟨y, by simp [cellF]⟩
    obtain ⟨y', hy'⟩ := Finset.card_pos.1 (show 0 < #(rowCell M q x (q y)) by omega)
    simp only [rowCell, Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    exact ⟨y', hy'.2, hy'.1⟩

/-- A nodup list of ones has at most as many entries as there are ones. -/
theorem length_le_onesOn {L : List (ℕ × ℕ)} (hL : L.Nodup)
    (h : ∀ p ∈ L, ∃ x y : Fin u, M x y = true ∧ p = (x.val, y.val)) :
    L.length ≤ onesOn M univ := by
  rw [← (pairsOf_rowPairs M).length_eq]
  exact (hL.subperm fun p hp => ((pairsOf_rowPairs M).2 p).2 (h p hp)).length_le

end Cells

end GraphLinear.BlocksMachine.BlockRun
