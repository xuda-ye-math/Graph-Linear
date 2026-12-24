import GraphLinear.Dense.Links
import GraphLinear.Structured.Arrays

/-!
# The lists of named positions of the remaining vertices

The functional layer of the global colours of the residual completion on the word RAM. For a
residual input `I` with distinct names:

* `restList I`: the remaining vertices in increasing order, the vertices of mark `1` in the
  array of the marks (`map_val_restList`);
* `markFn I`: the marks as a function on the natural numbers;
* `posTab N k`: the array of the positions of the first `k` names of the list `N`;
* `rawFam R mk pos K`: for every vertex of the list `K`, the positions `pos z` of the entries
  `z` of its row with mark `0`, in the order of the row. Sorted, these are the positions of the
  named neighbours (`map_msetSort_rawFam`), the family whose shortlex ranks give the global
  colours `Residual.sigRank`.
-/

namespace GraphLinear.Dense.Comp

open Finset Input Structured Routines
open scoped Classical

variable {n : ℕ}

/-! ### The remaining vertices -/

/-- The remaining vertices in increasing order. -/
def restList (I : Residual.Input n) : List (Fin n) :=
  (List.finRange n).filter (· ∈ Residual.rest I)

/-- The marks of the remaining vertices as a function on the natural numbers. -/
def markFn (I : Residual.Input n) (z : ℕ) : ℕ :=
  if h : z < n then (if (⟨z, h⟩ : Fin n) ∈ Residual.rest I then 1 else 0) else 0

variable {I : Residual.Input n}

theorem nodup_restList : (restList I).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_restList {x : Fin n} : x ∈ restList I ↔ x ∈ Residual.rest I := by
  simp [restList]

theorem toFinset_restList : (restList I).toFinset = Residual.rest I := by
  ext x
  simp [mem_restList]

theorem markFn_val (x : Fin n) : markFn I x = if x ∈ Residual.rest I then 1 else 0 := by
  simp [markFn, x.2]

theorem ofFn_marks_getD (z : ℕ) :
    (List.ofFn fun x : Fin n => if x ∈ Residual.rest I then 1 else 0)[z]?.getD 0 =
      markFn I z := by
  by_cases h : z < n
  · simp [markFn, h]
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [markFn, h]

theorem ofFn_marks_eq_tab :
    (List.ofFn fun x : Fin n => if x ∈ Residual.rest I then 1 else 0) = tab n (markFn I) := by
  refine (eq_tab (by simp)).trans (tab_congr fun i _ => ?_)
  exact ofFn_marks_getD i

theorem markFn_ne_zero_iff {z : ℕ} :
    markFn I z ≠ 0 ↔ ∃ h : z < n, (⟨z, h⟩ : Fin n) ∈ restList I := by
  unfold markFn
  by_cases h : z < n
  · simp only [h, ↓reduceDIte, mem_restList, exists_true_left]
    split_ifs <;> simp_all
  · simp [h]

/-- The values of the remaining vertices are the numbers of nonzero mark. -/
theorem map_val_restList :
    (restList I).map Fin.val = (List.range n).filter fun x => markFn I x ≠ 0 := by
  rw [restList, ← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp only [Function.comp_apply, ne_eq, decide_eq_decide, markFn_val]
  split_ifs <;> simp_all

theorem length_restList_add : (restList I).length + I.names.dedup.length = n := by
  have h1 : (restList I).length = #(Residual.rest I) := by
    rw [← toFinset_restList, List.toFinset_card_of_nodup nodup_restList]
  have h2 : I.names.dedup.length = #I.names.toFinset := by
    rw [List.card_toFinset]
  have h3 : #(Residual.rest I) + #I.names.toFinset = n := by
    have : Residual.rest I = I.names.toFinsetᶜ := by
      ext x; simp [Residual.rest]
    rw [this, Finset.card_compl_add_card, Fintype.card_fin]
  omega

/-- With distinct names, the remaining vertices and the names count `n`. -/
theorem length_restList_add_of_nodup (h : I.names.Nodup) :
    (restList I).length + I.names.length = n := by
  have := length_restList_add (I := I)
  rwa [h.dedup] at this

/-! ### The positions of the names -/

/-- The array of the positions of the first `k` names of `N`: `idxOf y` for the first `k`
names, `0` elsewhere. -/
def posTab (N : List ℕ) (k y : ℕ) : ℕ := if y ∈ N.take k then N.idxOf y else 0

theorem posTab_zero (N : List ℕ) (y : ℕ) : posTab N 0 y = 0 := by
  simp [posTab]

theorem posTab_succ {N : List ℕ} (hN : N.Nodup) {k : ℕ} (hk : k < N.length) (y : ℕ) :
    posTab N (k + 1) y = Function.update (posTab N k) N[k] k y := by
  rw [Function.update_apply]
  split_ifs with h
  · subst h
    have e : N.idxOf N[k] = k := hN.idxOf_getElem k hk
    simp only [posTab, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
      List.mem_append, List.mem_singleton, or_true, ↓reduceIte, e]
  · have e : y ∈ N.take (k + 1) ↔ y ∈ N.take k := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
        List.mem_singleton]
      exact ⟨fun h' => h'.resolve_right h, Or.inl⟩
    simp only [posTab, e]

theorem posTab_length_getElem {N : List ℕ} (hN : N.Nodup) {i : ℕ} (hi : i < N.length) :
    posTab N N.length N[i] = i := by
  simp only [posTab, List.take_length, List.getElem_mem, ↓reduceIte]
  exact hN.idxOf_getElem i hi

/-! ### The family of the positions of the named neighbours -/

/-- For every vertex of `K`, the positions `pos z` of the entries `z` of its row with mark `0`,
in the order of the row. -/
def rawFam (R : ℕ → List ℕ) (mk pos : ℕ → ℕ) (K : List ℕ) : List (List ℕ) :=
  K.map fun x => ((R x).filter fun z => mk z = 0).map pos

@[simp] theorem length_rawFam (R : ℕ → List ℕ) (mk pos : ℕ → ℕ) (K : List ℕ) :
    (rawFam R mk pos K).length = K.length := by
  simp [rawFam]

theorem namedPositions_sorted (X : Graph n) (I : Residual.Input n) (x : Fin n) :
    (Residual.namedPositions X I x).Pairwise (· ≤ ·) :=
  ((List.pairwise_lt_range (n := I.names.length)).filter _).imp le_of_lt

theorem mem_namedPositions {X : Graph n} {x : Fin n} {j : ℕ} :
    j ∈ Residual.namedPositions X I x ↔ ∃ h : j < I.names.length, X.Adj x I.names[j] := by
  simp only [Residual.namedPositions, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hj, h⟩
    rw [List.getElem?_eq_getElem hj] at h
    exact ⟨hj, by simpa using h⟩
  · rintro ⟨hj, h⟩
    rw [List.getElem?_eq_getElem hj]
    exact ⟨hj, by simpa using h⟩

/-- The sorted list of the positions of the named neighbours of a remaining vertex, read from
its row. -/
theorem msetSort_rawRow {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    {pos : ℕ → ℕ}
    (hpos : ∀ i (h : i < I.names.length), pos I.names[i].val = i) (x : Fin n) :
    Lists.msetSort (((rowsN es x).filter fun z => markFn I z = 0).map pos) =
      Residual.namedPositions X I x := by
  set L := ((rowsN es x).filter fun z => markFn I z = 0).map pos with hL
  have hrow : (rowsN es x).Nodup := by
    have h := (Incidence.isNeighbourRows_rowsOf hes x).1
    rw [rowsN, ← Incidence.map_val_rowsOf]
    exact h.map Fin.val_injective
  -- the entries of mark `0` are names
  have hname : ∀ z ∈ (rowsN es x).filter (fun z => markFn I z = 0),
      ∃ i, ∃ h : i < I.names.length, I.names[i].val = z := by
    intro z hz
    rw [List.mem_filter, decide_eq_true_eq] at hz
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨hzn, -⟩ := (Incidence.mem_row_half_iff_adj hes x z).1 hz1
    have : (⟨z, hzn⟩ : Fin n) ∈ I.names := by
      by_contra hc
      have := markFn_val (I := I) ⟨z, hzn⟩
      simp only [Residual.mem_rest_iff, hc, not_false_eq_true, ↓reduceIte] at this
      omega
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem this
    exact ⟨i, hi, by rw [he]⟩
  have hmem : ∀ j, j ∈ L ↔ j ∈ Residual.namedPositions X I x := by
    intro j
    rw [hL, List.mem_map, mem_namedPositions]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, hi, rfl⟩ := hname z hz
      rw [hpos i hi]
      rw [List.mem_filter] at hz
      obtain ⟨_, hadj⟩ := (Incidence.mem_row_half_iff_adj hes x _).1 hz.1
      exact ⟨hi, hadj⟩
    · rintro ⟨hj, hadj⟩
      refine ⟨I.names[j].val, ?_, hpos j hj⟩
      rw [List.mem_filter, decide_eq_true_eq, Incidence.mem_row_half_iff_adj hes x]
      refine ⟨⟨I.names[j].2, hadj⟩, ?_⟩
      rw [markFn_val]
      simp [Residual.mem_rest_iff]
  have hLnd : L.Nodup := by
    refine (hrow.filter _).map_on fun z hz z' hz' he => ?_
    obtain ⟨i, hi, rfl⟩ := hname z hz
    obtain ⟨i', hi', rfl⟩ := hname z' hz'
    rw [hpos i hi, hpos i' hi'] at he
    subst he
    rfl
  have hnp : (Residual.namedPositions X I x).Nodup :=
    (List.nodup_range).filter _
  have hperm : L.Perm (Residual.namedPositions X I x) :=
    (List.perm_ext_iff_of_nodup hLnd hnp).2 hmem
  exact List.Perm.eq_of_pairwise' (Lists.msetSort_sorted L) (namedPositions_sorted X I x)
    ((Lists.msetSort_perm L).trans hperm)

/-- **The sorted family is the family of the positions of the named neighbours.** -/
theorem map_msetSort_rawFam {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    {pos : ℕ → ℕ}
    (hpos : ∀ i (h : i < I.names.length), pos I.names[i].val = i) (K : List (Fin n)) :
    (rawFam (rowsN es) (markFn I) pos (K.map Fin.val)).map Lists.msetSort =
      K.map (Residual.namedPositions X I) := by
  simp only [rawFam, List.map_map]
  exact List.map_congr_left fun x _ => msetSort_rawRow hes hpos x

end GraphLinear.Dense.Comp
