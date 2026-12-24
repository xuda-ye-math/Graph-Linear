import GraphLinear.BlocksMachine.BlockLoops

/-!
# The output of the buckets of a block change

The output of one bucket, the row `x` in the cell `a` with `k` ones in a cell of size `s`, lists
the ones of `blockMat b M q` in the segment of the row `x` on the cell `a`, each once
(`BOut`): the pairs of the bucket when the segment is copied (`bout_copy`), the row with the
unstamped points of the cell when it is complemented (`bout_comp`), nothing when it is dropped
(`bout_none`); which case holds is decided by `k` and `s` (`maj_copy`, `maj_comp`,
`clear_none`, `clear_copy`, refinement lem::thin and lem::cut). The outputs of the buckets
before a separating position `j` list the ones of the block change whose (row, cell) is the key
of a pair before `j` (`Got`); a bucket extends this to the end of its run (`Got.step`), and at
the end all ones are listed (`Got.pairsOf`).
-/

namespace GraphLinear.BlocksMachine.BlockRun

open Finset Blocks Structured Routines

variable {u : ℕ} {M : Mat u} {q : Fin u → ℕ} {P : List (ℕ × ℕ)}

/-- `Wb` lists, each once, the ones of `blockMat b M q` of the row `x` in the cell `a`. -/
def BOut (b : Bool) (M : Mat u) (q : Fin u → ℕ) (x a : ℕ) (Wb : List (ℕ × ℕ)) : Prop :=
  Wb.Nodup ∧ ∀ p, p ∈ Wb ↔ (∃ x' y : Fin u, blockMat b M q x' y = true ∧ p = (x'.val, y.val)) ∧
    p.1 = x ∧ natCol q p.2 = a

/-- The bucket has as many pairs as the row has ones in the cell. -/
theorem length_bucket (hP : PairsOf M P) {Bk : List ℕ} {x : Fin u} {a : ℕ} (hnd : Bk.Nodup)
    (hBk : ∀ i, i ∈ Bk ↔ i < P.length ∧ rowK P i = x ∧ colK q P i = a) :
    Bk.length = #(rowCell M q x a) := by
  rw [← List.length_map (f := fun i => (pr P i).2)]
  refine length_eq_card (nodup_bucketCols hP hnd hBk) fun z => ?_
  rw [mem_bucketCols hBk]
  constructor
  · rintro ⟨h1, h2⟩
    have hz := (hP.lt h1).2
    refine ⟨⟨z, hz⟩, ⟨?_, (mem_pairs_iff hP x ⟨z, hz⟩).1 h1⟩, rfl⟩
    simpa only [natCol, hz, ↓reduceDIte] using h2
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨(mem_pairs_iff hP x y).2 h2, by rw [natCol_val]; exact h1⟩

theorem length_cellL_eq (a : ℕ) : (cellL q a).length = #(cellF q a) := length_cellL q a

/-- A copied segment: the output is the pairs of the bucket. -/
theorem bout_copy (hP : PairsOf M P) {b : Bool} {Bk : List ℕ} {x : Fin u} {a : ℕ}
    (hnd : Bk.Nodup) (hBk : ∀ i, i ∈ Bk ↔ i < P.length ∧ rowK P i = x ∧ colK q P i = a)
    (hcopy : ∀ y : Fin u, q y = a → blockMat b M q x y = M x y) :
    BOut b M q x a (Bk.map (pr P)) := by
  refine ⟨nodup_bucketPairs hP hnd fun i hi => ((hBk i).1 hi).1, fun p => ?_⟩
  rw [mem_bucketPairs hBk]
  constructor
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨x', y, hxy, rfl⟩ := (hP.2 p).1 h0
    have ex : x' = x := Fin.ext h1
    subst ex
    have hq : q y = a := by rwa [natCol_val] at h2
    exact ⟨⟨x', y, by rw [hcopy y hq]; exact hxy, rfl⟩, h1, h2⟩
  · rintro ⟨⟨x', y, hxy, rfl⟩, h1, h2⟩
    have ex : x' = x := Fin.ext h1
    subst ex
    have hq : q y = a := by rwa [natCol_val] at h2
    rw [hcopy y hq] at hxy
    exact ⟨(mem_pairs_iff hP x' y).2 hxy, h1, h2⟩

/-- A complemented segment: the output is the row with the points of the cell not in the
bucket, read off the stamps. -/
theorem bout_comp (hP : PairsOf M P) {b : Bool} {x : Fin u} {a mk : ℕ} {st : ℕ → ℕ}
    (hst : ∀ z ∈ cellL q a, st z = mk ↔ (x.val, z) ∈ P)
    (hcomp : ∀ y : Fin u, q y = a → blockMat b M q x y = !M x y) :
    BOut b M q x a (listOut x mk st (cellL q a)) := by
  refine ⟨((nodup_cellL q a).filter _).map fun z₁ z₂ h => (Prod.mk.inj h).2, fun p => ?_⟩
  simp only [listOut, List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨z, ⟨hz, hzs⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ := mem_cellL.1 hz
    refine ⟨⟨x, y, ?_, rfl⟩, rfl, by rw [natCol_val]; exact hy⟩
    rw [hcomp y hy, Bool.not_eq_true']
    have h := (hst _ hz).not.1 hzs
    rw [mem_pairs_iff hP] at h
    simpa using h
  · rintro ⟨⟨x', y, hxy, rfl⟩, h1, h2⟩
    have ex : x' = x := Fin.ext h1
    subst ex
    have hq : q y = a := by rwa [natCol_val] at h2
    have hz : y.val ∈ cellL q a := mem_cellL.2 ⟨y, hq, rfl⟩
    refine ⟨y.val, ⟨hz, fun h => ?_⟩, rfl⟩
    rw [hst _ hz, mem_pairs_iff hP] at h
    rw [hcomp y hq, h] at hxy
    exact absurd hxy (by decide)

/-- A dropped segment: the output is empty. -/
theorem bout_none {b : Bool} {x : Fin u} {a : ℕ}
    (hnone : ∀ y : Fin u, q y = a → blockMat b M q x y = false) : BOut b M q x a [] := by
  refine ⟨List.nodup_nil, fun p => ?_⟩
  simp only [List.not_mem_nil, false_iff, not_and]
  rintro ⟨x', y, hxy, rfl⟩ h1 h2
  have ex : x' = x := Fin.ext h1
  subst ex
  have hq : q y = a := by rwa [natCol_val] at h2
  rw [hnone y hq] at hxy
  exact absurd hxy (by decide)

/-! ### The decisions -/

theorem maj_copy {x : Fin u} {a : ℕ} (h : 2 * #(rowCell M q x a) < #(cellF q a)) :
    ∀ y : Fin u, q y = a → blockMat true M q x y = M x y := by
  intro y hy
  simp only [blockMat, rowMaj_cell, hy]
  rw [decide_eq_false (by omega), Bool.xor_false]

theorem maj_comp {x : Fin u} {a : ℕ} (h : ¬ 2 * #(rowCell M q x a) < #(cellF q a)) :
    ∀ y : Fin u, q y = a → blockMat true M q x y = !M x y := by
  intro y hy
  simp only [blockMat, rowMaj_cell, hy]
  rw [decide_eq_true (by omega), Bool.xor_true]

theorem clear_none {x : Fin u} {a : ℕ} (h : #(rowCell M q x a) = #(cellF q a)) :
    ∀ y : Fin u, q y = a → blockMat false M q x y = false := by
  intro y hy
  simp only [blockMat, rowClear_cell, hy, h]
  simp

theorem clear_copy {x : Fin u} {a : ℕ} (h : #(rowCell M q x a) ≠ #(cellF q a)) :
    ∀ y : Fin u, q y = a → blockMat false M q x y = M x y := by
  intro y hy
  simp only [blockMat, rowClear_cell, hy, h]
  simp

/-! ### The outputs before a position -/

/-- `W` lists, each once, the ones of `blockMat b M q` whose (row, cell) is the key of one of
the pairs `O[0], …, O[j - 1]`. -/
def Got (b : Bool) (M : Mat u) (q : Fin u → ℕ) (P : List (ℕ × ℕ)) (O : List ℕ) (j : ℕ)
    (W : List (ℕ × ℕ)) : Prop :=
  W.Nodup ∧ ∀ p, p ∈ W ↔ (∃ x y : Fin u, blockMat b M q x y = true ∧ p = (x.val, y.val)) ∧
    ∃ t < j, rowK P (O[t]?.getD 0) = p.1 ∧ colK q P (O[t]?.getD 0) = natCol q p.2

theorem got_zero (b : Bool) (O : List ℕ) : Got b M q P O 0 [] :=
  ⟨List.nodup_nil, fun p => by simp⟩

/-- **One more bucket.** -/
theorem Got.step {b : Bool} {O : List ℕ} {j₀ j₁ : ℕ} {W Wb : List (ℕ × ℕ)}
    (hq : ∀ x, q x < u) (hP : PairsOf M P) (hO : ∀ i, i ∈ O ↔ i < P.length)
    (hb : Bd O (ckey q P) j₀) (hj₀ : j₀ < j₁) (hj₁ : j₁ ≤ O.length)
    (hrun : ∀ t, j₀ ≤ t → t < j₁ → ckey q P (O[t]?.getD 0) = ckey q P (O[j₀]?.getD 0))
    (hW : Got b M q P O j₀ W)
    (hWb : BOut b M q (rowK P (O[j₀]?.getD 0)) (colK q P (O[j₀]?.getD 0)) Wb) :
    Got b M q P O j₁ (W ++ Wb) := by
  have hlt : ∀ t, t < O.length → O[t]?.getD 0 < P.length := fun t ht => by
    rw [getD_eq ht]; exact (hO _).1 (List.getElem_mem ht)
  have hj0 : j₀ < O.length := by omega
  have hkey : ∀ t, t < O.length → (ckey q P (O[t]?.getD 0) = ckey q P (O[j₀]?.getD 0) ↔
      rowK P (O[t]?.getD 0) = rowK P (O[j₀]?.getD 0) ∧
        colK q P (O[t]?.getD 0) = colK q P (O[j₀]?.getD 0)) := fun t ht =>
    ckey_eq_iff (colK_lt hq hP (hlt t ht)) (colK_lt hq hP (hlt j₀ hj0))
  refine ⟨List.nodup_append.2 ⟨hW.1, hWb.1, fun p hp p' hp' e => ?_⟩, fun p => ?_⟩
  · subst e
    obtain ⟨-, t, ht, h1, h2⟩ := (hW.2 p).1 hp
    obtain ⟨-, h1', h2'⟩ := (hWb.2 p).1 hp'
    have := hb t j₀ ht le_rfl hj0
    have e := (hkey t (by omega)).2 ⟨by rw [h1, h1'], by rw [h2, h2']⟩
    omega
  · rw [List.mem_append, hW.2, hWb.2]
    constructor
    · rintro (⟨h1, t, ht, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, t, by omega, h2⟩
      · exact ⟨h1, j₀, hj₀, h2.symm, h3.symm⟩
    · rintro ⟨h1, t, ht, h2⟩
      by_cases htj : t < j₀
      · exact Or.inl ⟨h1, t, htj, h2⟩
      · right
        obtain ⟨e1, e2⟩ := (hkey t (by omega)).1 (hrun t (by omega) ht)
        exact ⟨h1, by rw [← e1, h2.1], by rw [← e2, h2.2]⟩

/-- **The end**: after all pairs, the outputs list all ones of the block change. -/
theorem Got.pairsOf {b : Bool} {O : List ℕ} {W : List (ℕ × ℕ)} (hP : PairsOf M P)
    (hO : ∀ i, i ∈ O ↔ i < P.length) (hOl : O.length = P.length)
    (hW : Got b M q P O P.length W) : PairsOf (blockMat b M q) W := by
  refine ⟨hW.1, fun p => ?_⟩
  rw [hW.2]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨x, y, hxy, rfl⟩ := h
  obtain ⟨y', hy', hq⟩ := exists_of_blockMat M q hxy
  obtain ⟨i, hi, hiP⟩ := List.mem_iff_getElem.1 ((mem_pairs_iff hP x y').2 hy')
  obtain ⟨t, ht, hti⟩ := List.mem_iff_getElem.1 ((hO i).2 hi)
  refine ⟨t, by omega, ?_, ?_⟩
  · rw [getD_eq ht, hti, rowK, pr_eq hi, hiP]
  · rw [getD_eq ht, hti, colK, pr_eq hi, hiP]
    simp only [natCol_val, hq]

end GraphLinear.BlocksMachine.BlockRun
