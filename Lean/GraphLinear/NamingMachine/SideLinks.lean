import GraphLinear.NamingMachine.SideA

/-!
# The preparation of a side on the word RAM and def::sides

anchors def::sides. The lists of the machine are the sets of def::sides: the vertices of the
side of even and odd inner degree in their order (`listA`, `listB`, with `toFinset_listA`,
`toFinset_listB`), the vertices of `B₀` (`toFinset_listB₀`), the cells of `B` and of `A`
(`cellsB_eq`, `cellsA_eq`), the remaining cells `P` and their vertices `W` (`toCells_restA`,
`toFinset_restA`); the size test is a test on the lengths (`sizesOK_iff`) and the cell tests are
the counts of the large classes (`cellsOK_iff`).
-/

namespace GraphLinear.NamingMachine.SideLinks

open Finset Structured Routines GraphLinear.Refine SideLists SideClass SideBridge SideSplit
  SideA SideRead SideB
open Naming (sideOf sideSet sideA sideB sideB₀ cellsA cellsB sideP sideW r₀)
open scoped Classical

variable {n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} {i : ℕ}

/-- The vertices of side `i` of even inner degree, in increasing order. -/
noncomputable def listA (X : Graph n) (es : List (Fin n × Fin n)) (i : ℕ) : List (Fin n) :=
  (sideList X i).filter fun x => evenS (rowsH es) (sideTab X) x.val

/-- The vertices of side `i` of odd inner degree, in increasing order. -/
noncomputable def listB (X : Graph n) (es : List (Fin n × Fin n)) (i : ℕ) : List (Fin n) :=
  (sideList X i).filter fun x => oddS (rowsH es) (sideTab X) x.val

theorem evenS_eq (hes : Input.IsEdgeList X es) {x : Fin n} (hx : x ∈ sideList X i) :
    evenS (rowsH es) (sideTab X) x.val = decide (Even (nbrCount X (sideSet X i) x)) := by
  have hs : sideOf X x = i := by simpa [sideList] using hx
  simp only [evenS, sideCnt_eq hes, hs, Nat.even_iff]

theorem oddS_eq (hes : Input.IsEdgeList X es) {x : Fin n} (hx : x ∈ sideList X i) :
    oddS (rowsH es) (sideTab X) x.val = decide (¬ Even (nbrCount X (sideSet X i) x)) := by
  have hs : sideOf X x = i := by simpa [sideList] using hx
  simp only [oddS, sideCnt_eq hes, hs, Nat.even_iff, ne_eq]

theorem toFinset_listA (hes : Input.IsEdgeList X es) :
    (listA X es i).toFinset = sideA X (sideSet X i) := by
  ext x
  simp only [listA, List.mem_toFinset, List.mem_filter, sideA, mem_filter]
  have hS : x ∈ sideList X i ↔ x ∈ sideSet X i := by
    rw [← List.mem_toFinset, toFinset_sideList]
  constructor
  · rintro ⟨hx, h⟩; rw [evenS_eq hes hx] at h; exact ⟨hS.1 hx, by simpa using h⟩
  · rintro ⟨hx, h⟩
    have hx' := hS.2 hx
    rw [evenS_eq hes hx']; exact ⟨hx', by simpa using h⟩

theorem toFinset_listB (hes : Input.IsEdgeList X es) :
    (listB X es i).toFinset = sideB X (sideSet X i) := by
  ext x
  simp only [listB, List.mem_toFinset, List.mem_filter, sideB, mem_filter]
  have hS : x ∈ sideList X i ↔ x ∈ sideSet X i := by
    rw [← List.mem_toFinset, toFinset_sideList]
  constructor
  · rintro ⟨hx, h⟩; rw [oddS_eq hes hx] at h; exact ⟨hS.1 hx, by simpa using h⟩
  · rintro ⟨hx, h⟩
    have hx' := hS.2 hx
    rw [oddS_eq hes hx']; exact ⟨hx', by simpa using h⟩

theorem nodup_listA : (listA X es i).Nodup := (nodup_sideList X i).filter _

theorem nodup_listB : (listB X es i).Nodup := (nodup_sideList X i).filter _

theorem length_filter_add_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter fun x => !p x).length = l.length
  | [] => rfl
  | x :: l => by
    have ih := length_filter_add_not p l
    cases h : p x <;> simp [h] <;> omega

theorem length_listA_add :
    (listA X es i).length + (listB X es i).length = #(sideSet X i) := by
  have h := length_filter_add_not (fun x : Fin n => evenS (rowsH es) (sideTab X) x.val)
    (sideList X i)
  have e : ((sideList X i).filter fun x => !evenS (rowsH es) (sideTab X) x.val) =
      (sideList X i).filter fun x => oddS (rowsH es) (sideTab X) x.val :=
    List.filter_congr fun x _ => by
      simp only [evenS, oddS, ne_eq, decide_not]
  rw [listA, listB, ← e, h, length_sideList]

theorem filter_evenS :
    ((sideList X i).map Fin.val).filter (evenS (rowsH es) (sideTab X)) =
      (listA X es i).map Fin.val := by
  rw [List.filter_map]; rfl

theorem filter_oddS :
    ((sideList X i).map Fin.val).filter (oddS (rowsH es) (sideTab X)) =
      (listB X es i).map Fin.val := by
  rw [List.filter_map]; rfl

theorem sizesOK_iff (hes : Input.IsEdgeList X es) :
    Naming.SizesOK X (sideSet X i) ↔
      #(sideSet X i) ≤ 10 * (listA X es i).length ∧
        #(sideSet X i) ≤ 10 * (listB X es i).length := by
  rw [Naming.SizesOK, ← toFinset_listA hes, ← toFinset_listB hes,
    List.toFinset_card_of_nodup nodup_listA, List.toFinset_card_of_nodup nodup_listB]
  omega

/-- The key of the cells of `B`. -/
noncomputable def keyB (X : Graph n) (es : List (Fin n × Fin n)) (i : ℕ) : Fin n → ℕ :=
  nbrCount X (listB X es i).toFinset

/-- The vertices of `B₀` in the sorted order. -/
noncomputable def listB₀ (X : Graph n) (es : List (Fin n × Fin n)) (i : ℕ) : List (Fin n) :=
  (reachL #(sideSet X i) 32 (keyCellsL (keyB X es i) #(sideSet X i) (listB X es i)) 0).flatten

/-- The key of the cells of `A`. -/
noncomputable def keyA (X : Graph n) (es : List (Fin n × Fin n)) (i : ℕ) : Fin n → ℕ :=
  nbrCount X (listB₀ X es i).toFinset

theorem keyB_lt :
    ∀ x ∈ listB X es i, keyB X es i x < #(sideSet X i) := fun x hx =>
  (nbrCount_lt (List.mem_toFinset.2 hx)).trans_le (by
    rw [List.toFinset_card_of_nodup nodup_listB]
    have := length_listA_add (X := X) (es := es) (i := i); omega)

theorem cellsB_eq (hes : Input.IsEdgeList X es) :
    cellsB X (sideSet X i) = toCells (keyCellsL (keyB X es i) #(sideSet X i) (listB X es i)) := by
  rw [keyCellsL_toCells keyB_lt, cellsB, keyB, toFinset_listB hes]

/-- The vertices of a ranking are vertices of the list. -/
theorem mem_of_mem_flatten {key : Fin n → ℕ} {K : ℕ} {l : List (Fin n)} {x : Fin n}
    (h : x ∈ (keyCellsL key K l).flatten) : x ∈ l := by
  rw [keyCellsL_eq] at h
  obtain ⟨c, hc, hx⟩ := List.mem_flatten.1 h
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
  exact (List.mem_filter.1 hx).1

theorem listB₀_sub {x : Fin n} (hx : x ∈ listB₀ X es i) : x ∈ listB X es i := by
  obtain ⟨t, ht⟩ := reachL_prefix #(sideSet X i) 32
    (keyCellsL (keyB X es i) #(sideSet X i) (listB X es i)) 0
  refine mem_of_mem_flatten (key := keyB X es i) (K := #(sideSet X i)) ?_
  rw [← ht, List.flatten_append]
  exact List.mem_append_left _ hx

theorem toFinset_listB₀ (hes : Input.IsEdgeList X es) :
    (listB₀ X es i).toFinset = sideB₀ X (sideSet X i) := by
  have hnd : ∀ c ∈ keyCellsL (keyB X es i) #(sideSet X i) (listB X es i), c.Nodup := fun c hc => by
    rw [keyCellsL_eq] at hc
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
    exact nodup_listB.filter _
  rw [sideB₀, cellsB_eq hes, ← reachL_toCells _ _ hnd, verts_toCells, listB₀]

theorem keyA_lt : ∀ x ∈ listA X es i, keyA X es i x < #(sideSet X i) := by
  intro x hx
  have h1 : keyA X es i x ≤ #(listB₀ X es i).toFinset := by
    unfold keyA nbrCount; exact card_filter_le _ _
  have h2 : #(listB₀ X es i).toFinset ≤ #(listB X es i).toFinset :=
    card_le_card fun y hy => List.mem_toFinset.2 (listB₀_sub (List.mem_toFinset.1 hy))
  rw [List.toFinset_card_of_nodup nodup_listB] at h2
  have h3 := length_listA_add (X := X) (es := es) (i := i)
  have h4 : 0 < (listA X es i).length := List.length_pos_of_mem hx
  omega

theorem cellsA_eq (hes : Input.IsEdgeList X es) :
    cellsA X (sideSet X i) = toCells (keyCellsL (keyA X es i) #(sideSet X i) (listA X es i)) := by
  rw [keyCellsL_toCells keyA_lt, cellsA, keyA, toFinset_listA hes, toFinset_listB₀ hes]

/-- The cell tests are the counts of the large classes. -/
theorem cellsOK_iff (hes : Input.IsEdgeList X es) :
    Naming.CellsOK X (sideSet X i) ↔
      badK (below (keyB X es i) (listB X es i)) (#(sideSet X i) / 2 ^ r₀) #(sideSet X i) = 0 ∧
      badK (below (keyA X es i) (listA X es i)) (#(sideSet X i) / 2 ^ r₀) #(sideSet X i) = 0 := by
  rw [badK_eq_zero_iff nodup_listB keyB_lt, badK_eq_zero_iff nodup_listA keyA_lt, keyB, keyA,
    toFinset_listB hes, toFinset_listA hes, toFinset_listB₀ hes, Naming.CellsOK]
  rfl

/-- The remaining cells `P` as lists. -/
noncomputable def restA (X : Graph n) (es : List (Fin n × Fin n)) (i : ℕ) : CellsL n :=
  (selK (below (keyA X es i) (listA X es i)) #(sideSet X i) #(sideSet X i)).map
    (cls (keyA X es i) (listA X es i))

theorem toCells_restA (hes : Input.IsEdgeList X es) :
    toCells (restA X es i) = sideP X (sideSet X i) := by
  have hnd : ∀ c ∈ keyCellsL (keyA X es i) #(sideSet X i) (listA X es i), c.Nodup :=
    fun c hc => by
      rw [keyCellsL_eq] at hc
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
      exact nodup_listA.filter _
  rw [sideP, cellsA_eq hes, ← reachL_toCells _ _ hnd, length_toCells]
  simp only [toCells]
  rw [← List.map_drop, selK_map_cls]
  rfl

theorem wf_restA : WF (restA X es i) :=
  wf_map_cls nodup_listA (List.nodup_range.filter _)

theorem toFinset_restA (hes : Input.IsEdgeList X es) :
    (restA X es i).flatten.toFinset = sideW X (sideSet X i) := by
  rw [← verts_toCells, toCells_restA hes, Naming.verts_sideP]

theorem length_restA (hes : Input.IsEdgeList X es) :
    (restA X es i).flatten.length = #(sideW X (sideSet X i)) := by
  rw [← toFinset_restA hes, List.toFinset_card_of_nodup wf_restA]

theorem cellOffs_restA (j : ℕ) :
    cellOffs (restA X es i) j =
      selOff (below (keyA X es i) (listA X es i)) #(sideSet X i) #(sideSet X i) j := by
  rw [restA, cellOffs_map_cls, selOff]
  congr 2
  exact List.map_congr_left fun k _ => (cntOf_below k).symm

/-- The marks of a list of vertices of `S` vanish outside `S`. -/
theorem marksOf_off {l : List (Fin n)} {S : Finset (Fin n)} (hl : ∀ x ∈ l, x ∈ S) :
    (marksOf n l).length = n ∧ ∀ x : Fin n, x ∉ S → (marksOf n l)[x.val]? = some 0 := by
  refine ⟨by simp [marksOf], fun x hx => ?_⟩
  have h : x.val ∉ l.map Fin.val := fun h => hx (hl _ ((mem_map_val_iff l x.isLt).1 h))
  rw [marksOf, getElem?_tab _ x.isLt]
  simp [h]

theorem mem_sideSet_of_mem_listA {x : Fin n} (hx : x ∈ listA X es i) : x ∈ sideSet X i := by
  rw [← toFinset_sideList, List.mem_toFinset]; exact (List.mem_filter.1 hx).1

theorem mem_sideSet_of_mem_listB {x : Fin n} (hx : x ∈ listB X es i) : x ∈ sideSet X i := by
  rw [← toFinset_sideList, List.mem_toFinset]; exact (List.mem_filter.1 hx).1

/-- The degree sum of the side. -/
theorem sum_deg_sideList (X : Graph n) (i : ℕ) :
    ((sideList X i).map (deg X)).sum = ∑ x ∈ sideSet X i, deg X x := by
  rw [← toFinset_sideList, List.sum_toFinset _ (nodup_sideList X i)]

theorem sum_deg_listA_le :
    ((listA X es i).map (deg X)).sum ≤ ∑ x ∈ sideSet X i, deg X x := by
  rw [← sum_deg_sideList]
  exact ((List.filter_sublist).map _).sum_le_sum fun _ _ => Nat.zero_le _

theorem sum_deg_listB_le :
    ((listB X es i).map (deg X)).sum ≤ ∑ x ∈ sideSet X i, deg X x := by
  rw [← sum_deg_sideList]
  exact ((List.filter_sublist).map _).sum_le_sum fun _ _ => Nat.zero_le _

end GraphLinear.NamingMachine.SideLinks
