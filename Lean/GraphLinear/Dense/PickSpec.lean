import GraphLinear.Refine.Select

/-!
# The choice of the cells as a scan of the colours

refinement def::select, step 1, read as a scan of the colours `0, …, n - 1`: the state of the
scan is a flag (the union is large enough) and the set of the chosen colours; a colour is
taken when the flag is down and the colour passes a test `P`. When `P` holds exactly for the
occurring eligible colours below `n`, the scan computes `selectCells`.

* `withColour c ch`: the vertices whose colour lies in `ch`;
* `addStep`, `pickStep`: one step of the scan, without and with the test `P`;
* `accumulate_eq_foldl`: `accumulate` on the cells of a list of colours is the scan;
* `filter_range_mem`: the colours of a set below `n` in increasing order are a filter of
  `0, …, n - 1`;
* `selectCells_eq_scan`: `selectCells` is the outcome of the scan of `0, …, n - 1`;
* `card_withColour_insert`, `lt_of_mem_scan`: the bookkeeping of the scan.
-/

namespace GraphLinear.Dense.Pick

open Finset Refine Scales

variable {n : ℕ}

/-- The vertices whose colour lies in `ch`. -/
def withColour (c : Fin n → ℕ) (ch : Finset ℕ) : Finset (Fin n) := univ.filter fun u => c u ∈ ch

/-- One step of the scan: unless the flag is up, the colour `j` is chosen, and the flag tells
whether the union `A` of the chosen cells satisfies `n ≤ ℓ' |A|`. -/
def addStep (c : Fin n → ℕ) (ℓ' : ℕ) (s : Bool × Finset ℕ) (j : ℕ) : Bool × Finset ℕ :=
  if s.1 then s else (decide (n ≤ ℓ' * #(withColour c (insert j s.2))), insert j s.2)

/-- One step of the scan with the test `P` of the colour. -/
def pickStep (c : Fin n → ℕ) (ℓ' : ℕ) (P : ℕ → Prop) [DecidablePred P] (s : Bool × Finset ℕ)
    (j : ℕ) : Bool × Finset ℕ :=
  if P j then addStep c ℓ' s j else s

/-- The state of the scan after the colours `0, …, k - 1`. -/
def scan (c : Fin n → ℕ) (ℓ' : ℕ) (P : ℕ → Prop) [DecidablePred P] (k : ℕ) : Bool × Finset ℕ :=
  (List.range k).foldl (pickStep c ℓ' P) (false, ∅)

theorem withColour_union_cell (c : Fin n → ℕ) (ch : Finset ℕ) (j : ℕ) :
    withColour c ch ∪ cell c j = withColour c (insert j ch) := by
  ext u
  simp only [withColour, mem_union, mem_filter, mem_univ, true_and, mem_cell, mem_insert]
  tauto

theorem withColour_empty (c : Fin n → ℕ) : withColour c ∅ = ∅ := by
  simp [withColour]

theorem foldl_addStep_true (c : Fin n → ℕ) (ℓ' : ℕ) (L : List ℕ) (ch : Finset ℕ) :
    L.foldl (addStep c ℓ') (true, ch) = (true, ch) := by
  induction L with
  | nil => rfl
  | cons j L ih => simpa [addStep] using ih

/-- `accumulate` on the cells of a list of colours is the scan of the list. -/
theorem accumulate_eq_foldl (c : Fin n → ℕ) (ℓ' : ℕ) :
    ∀ (L : List ℕ) (ch : Finset ℕ), accumulate n ℓ' (L.map (cell c)) (withColour c ch) =
      if (L.foldl (addStep c ℓ') (false, ch)).1 then
        some (withColour c (L.foldl (addStep c ℓ') (false, ch)).2) else none
  | [], ch => by simp [accumulate]
  | j :: L, ch => by
    simp only [List.map_cons, accumulate, List.foldl_cons, addStep, Bool.false_eq_true,
      ↓reduceIte, withColour_union_cell]
    by_cases h : n ≤ ℓ' * #(withColour c (insert j ch))
    · simp [h, foldl_addStep_true]
    · simp only [h, ↓reduceIte, decide_false]
      exact accumulate_eq_foldl c ℓ' L (insert j ch)

theorem foldl_pickStep (c : Fin n → ℕ) (ℓ' : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∀ (L : List ℕ) (s : Bool × Finset ℕ),
      L.foldl (pickStep c ℓ' P) s = (L.filter fun j => decide (P j)).foldl (addStep c ℓ') s
  | [], _ => rfl
  | j :: L, s => by
    by_cases h : P j
    · simp only [List.foldl_cons, pickStep, h, ↓reduceIte, List.filter_cons, decide_true]
      exact foldl_pickStep c ℓ' P L _
    · simp only [List.foldl_cons, pickStep, h, ↓reduceIte, List.filter_cons, decide_false,
        Bool.false_eq_true]
      exact foldl_pickStep c ℓ' P L _

/-- The elements of a set of numbers below `n`, in increasing order, are a filter of
`0, …, n - 1`. -/
theorem filter_range_mem {s : Finset ℕ} (hs : ∀ j ∈ s, j < n) :
    (List.range n).filter (fun j => decide (j ∈ s)) = s.sort (· ≤ ·) := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_range.filter _)
    (((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2)
    fun j => ?_
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, mem_sort]
  exact ⟨fun h => h.2, fun h => ⟨hs j h, h⟩⟩

open Classical in
/-- **The choice of the cells as a scan.** For a colouring below `n` and a test `P` that holds
below `n` exactly for the occurring eligible colours, `selectCells` is the outcome of the scan
of `0, …, n - 1`. -/
theorem selectCells_eq_scan (G : Graph n) {c : Fin n → ℕ} (hc : ∀ u, c u < n) (z : ℕ)
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ j < n, P j ↔ j ∈ univ.image c ∧ Eligible G c z j) :
    selectCells G c z = if (scan c (ℓ n) P n).1 then some (withColour c (scan c (ℓ n) P n).2)
      else none := by
  have hL : (List.range n).filter (fun j => decide (P j)) =
      (colours c).filter (fun k => decide (Eligible G c z k)) := by
    rw [colours, ← filter_range_mem (s := univ.image c) (n := n) fun j hj => by
      obtain ⟨u, -, rfl⟩ := mem_image.1 hj; exact hc u, List.filter_filter]
    refine List.filter_congr fun j hj => ?_
    simp only [Bool.decide_and, decide_eq_decide.2 (hP j (List.mem_range.1 hj)), Bool.and_comm]
  rw [selectCells, ← withColour_empty c, accumulate_eq_foldl, ← hL, ← foldl_pickStep]
  rfl

/-! ### Bookkeeping -/

theorem card_withColour_insert (c : Fin n → ℕ) {ch : Finset ℕ} {j : ℕ} (hj : j ∉ ch) :
    #(withColour c (insert j ch)) = #(withColour c ch) + #(cell c j) := by
  rw [← withColour_union_cell, card_union_of_disjoint]
  rw [disjoint_left]
  intro u hu hu'
  simp only [withColour, mem_filter, mem_univ, true_and] at hu
  rw [mem_cell] at hu'
  exact hj (hu' ▸ hu)

theorem card_withColour_le (c : Fin n → ℕ) (ch : Finset ℕ) : #(withColour c ch) ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

theorem scan_succ (c : Fin n → ℕ) (ℓ' : ℕ) (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    scan c ℓ' P (k + 1) = pickStep c ℓ' P (scan c ℓ' P k) k := by
  rw [scan, List.range_succ, List.foldl_append]
  rfl

/-- The scan of `0, …, k - 1` chooses colours below `k`. -/
theorem lt_of_mem_scan (c : Fin n → ℕ) (ℓ' : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∀ (k : ℕ) {j : ℕ}, j ∈ (scan c ℓ' P k).2 → j < k
  | 0, j, h => by simp [scan] at h
  | k + 1, j, h => by
    rw [scan_succ] at h
    unfold pickStep addStep at h
    split_ifs at h with h₁ h₂
    · exact Nat.lt_succ_of_lt (lt_of_mem_scan c ℓ' P k h)
    · rcases mem_insert.1 h with rfl | h
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (lt_of_mem_scan c ℓ' P k h)
    · exact Nat.lt_succ_of_lt (lt_of_mem_scan c ℓ' P k h)

/-! ### Eligibility by one degree per cell -/

/-- The degree of the colour `j`: `dg` at some vertex of colour `j`, `0` for an empty colour. -/
noncomputable def colDeg (dg : ℕ → ℕ) (c : Fin n → ℕ) (j : ℕ) : ℕ :=
  if h : ∃ u : Fin n, c u = j then dg (Classical.choose h).val else 0

theorem colDeg_eq {dg : ℕ → ℕ} {c : Fin n → ℕ}
    (hcom : ∀ u u' : Fin n, c u = c u' → dg u = dg u') (u : Fin n) : colDeg dg c (c u) = dg u := by
  have h : ∃ u' : Fin n, c u' = c u := ⟨u, rfl⟩
  rw [colDeg, dite_eq_left_of_eq_true (eq_true h)]
  exact hcom _ _ (Classical.choose_spec h)

theorem colDeg_le {dg : ℕ → ℕ} {c : Fin n → ℕ} {B : ℕ} (hB : ∀ u : Fin n, dg u ≤ B) (j : ℕ) :
    colDeg dg c j ≤ B := by
  unfold colDeg
  split_ifs with h
  · exact hB _
  · exact Nat.zero_le _

/-- With a degree `dg` common to the vertices of every cell, eligibility of an occurring colour
is a test of the size of its cell and of the degree of the colour. -/
theorem eligible_iff (G : Graph n) {c : Fin n → ℕ} {dg : ℕ → ℕ} (z : ℕ)
    (hdg : ∀ u : Fin n, dg u = deg G u) (hcom : ∀ u u' : Fin n, c u = c u' → dg u = dg u')
    (j : ℕ) : j ∈ univ.image c ∧ Eligible G c z j ↔
      0 < #(cell c j) ∧ z * #(cell c j) ≤ n ∧ n * colDeg dg c j ≤ 4 * Input.edgeCount G := by
  constructor
  · rintro ⟨hj, hsz, hdeg⟩
    obtain ⟨u, -, rfl⟩ := mem_image.1 hj
    have hu : u ∈ cell c (c u) := mem_cell.2 rfl
    refine ⟨card_pos.2 ⟨u, hu⟩, hsz, ?_⟩
    rw [colDeg_eq hcom, hdg]
    exact hdeg u hu
  · rintro ⟨hpos, hsz, hdeg⟩
    obtain ⟨u, hu⟩ := card_pos.1 hpos
    have hcu : c u = j := mem_cell.1 hu
    refine ⟨mem_image.2 ⟨u, mem_univ _, hcu⟩, hsz, fun v hv => ?_⟩
    have hcv : c v = j := mem_cell.1 hv
    rw [← hdg, ← colDeg_eq hcom v, hcv]
    exact hdeg

end GraphLinear.Dense.Pick
