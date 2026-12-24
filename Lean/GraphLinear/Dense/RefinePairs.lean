import GraphLinear.Dense.Links
import GraphLinear.Routines.SortSpec

/-!
# Refinement by a marked set: the incidences of the marked vertices

The functional layer of the refinement stage of the dense branch. Only the rows of the marked
vertices are read: for every marked vertex `x`, in increasing order, and every entry `u` of its
row, the incidence `(u, col x)` is recorded (`pairs`). Sorting the incidences stably by colour
and then by target (`csort` after `sortIdx`) groups them by target, each group sorted by
colour; the colours in this order are the concatenation of the family `fam` whose list `u` is
the sorted list of the colours of the incidences of target `u` (`map_clr_csort`), with the
offsets of the counting sort (`off_keyed_eq_offs`).

For symmetric rows without repeated entries, the list `u` of `fam` is the sorted list of the
colours of the marked entries of the row of `u` (`fam_eq`), so the shortlex ranks of `fam` are
those of the table `refineTab` (`fam_rowsN`). The number of incidences is the sum of the
degrees of the marked vertices (`length_pairs_rowsN`).
-/

namespace GraphLinear.Dense.RefineStage

open Finset Input Refine Routines Structured

variable {n : ℕ}

/-- The incidences of the vertex `x`: when `x` is marked, the pairs (entry, colour of `x`) of
its row. -/
def block (R : ℕ → List ℕ) (mark col : ℕ → ℕ) (x : ℕ) : List (ℕ × ℕ) :=
  if mark x = 0 then [] else (R x).map fun u => (u, col x)

/-- The incidences of the marked vertices among `0, …, k - 1`. -/
def pairs (R : ℕ → List ℕ) (mark col : ℕ → ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap (block R mark col)

/-- The target of the incidence `i`. -/
def tgt (P : List (ℕ × ℕ)) (i : ℕ) : ℕ := (P.getD i (0, 0)).1

/-- The colour of the incidence `i`. -/
def clr (P : List (ℕ × ℕ)) (i : ℕ) : ℕ := (P.getD i (0, 0)).2

/-- The indices of the incidences sorted stably by colour and then by target. -/
def srt (P : List (ℕ × ℕ)) (n : ℕ) : List ℕ := csort (tgt P) n (sortIdx (clr P) n P.length)

/-- The colours of the incidences of every target `u < n`, sorted. -/
def fam (P : List (ℕ × ℕ)) (n : ℕ) : List (List ℕ) :=
  (List.range n).map fun u =>
    ((sortIdx (clr P) n P.length).filter fun i => tgt P i = u).map (clr P)

variable {R : ℕ → List ℕ} {mark col : ℕ → ℕ}

theorem pairs_succ (k : ℕ) :
    pairs R mark col (k + 1) = pairs R mark col k ++ block R mark col k := by
  simp [pairs, List.range_succ, List.flatMap_append]

theorem pairs_prefix {k k' : ℕ} (h : k ≤ k') : pairs R mark col k <+: pairs R mark col k' := by
  induction k' with
  | zero => rw [Nat.le_zero.1 h]
  | succ k' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | rfl
    · rw [pairs_succ]
      exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

theorem length_block (x : ℕ) :
    (block R mark col x).length = if mark x = 0 then 0 else (R x).length := by
  unfold block
  split_ifs <;> simp

theorem length_pairs (k : ℕ) :
    (pairs R mark col k).length = ∑ x ∈ range k, if mark x = 0 then 0 else (R x).length := by
  induction k with
  | zero => simp [pairs]
  | succ k ih => rw [pairs_succ, List.length_append, ih, length_block, sum_range_succ]

/-- The incidence at the position `j` of the block of a marked vertex `k < N`. -/
theorem getD_pairs {N k j : ℕ} (hk : k < N) (hm : mark k ≠ 0) (hj : j < (R k).length) :
    (pairs R mark col N).getD ((pairs R mark col k).length + j) (0, 0) =
      ((R k).getD j 0, col k) := by
  have hp := pairs_prefix (R := R) (mark := mark) (col := col) (show k + 1 ≤ N by omega)
  have hb : (block R mark col k).length = (R k).length := by simp [length_block, hm]
  have hlt : (pairs R mark col k).length + j < (pairs R mark col (k + 1)).length := by
    rw [pairs_succ, List.length_append, hb]; omega
  obtain ⟨t, ht⟩ := hp
  rw [List.getD_eq_getElem?_getD, ← ht, List.getElem?_append_left hlt, pairs_succ,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp [block, hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- The incidences of `P` as the table of their entries. -/
theorem range_map_getD_pairs (P : List (ℕ × ℕ)) :
    (List.range P.length).map (fun i => P.getD i (0, 0)) = P := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [List.getElem?_eq_getElem h₂]

/-! ### The sorted incidences -/

/-- The colours in the sorted order are the concatenation of the family. -/
theorem map_clr_srt (P : List (ℕ × ℕ)) (n : ℕ) :
    (srt P n).map (clr P) = (fam P n).flatten := by
  rw [srt, csort, List.map_flatMap, fam, List.flatMap_def]

theorem length_fam (P : List (ℕ × ℕ)) (n : ℕ) : (fam P n).length = n := by simp [fam]

/-- The counting sort by target has the offsets of the family. -/
theorem off_keyed_eq_offs (P : List (ℕ × ℕ)) {n i : ℕ} (hi : i ≤ n) :
    Incidence.off (keyed (tgt P) (sortIdx (clr P) n P.length)) i = offs (fam P n) i := by
  induction i with
  | zero => simp [Incidence.off, offs]
  | succ i ih =>
    rw [Incidence.off_succ, ih (by omega), offs_succ (by rw [length_fam]; omega)]
    congr 1
    rw [Incidence.deg, row_keyed, len, List.getD_eq_getElem _ _ (by rw [length_fam]; omega)]
    simp [fam]

/-- The colours of the incidences of target `u`, in the order of the incidences. -/
theorem map_clr_filter_tgt (P : List (ℕ × ℕ)) (u : ℕ) :
    ((List.range P.length).filter fun i => tgt P i = u).map (clr P) =
      (P.filter fun p => p.1 = u).map Prod.snd := by
  conv_rhs => rw [← range_map_getD_pairs P]
  rw [List.filter_map, List.map_map]
  rfl

theorem map_snd_filter_block {x : ℕ} (hnd : (R x).Nodup) (u : ℕ) :
    ((block R mark col x).filter fun p => p.1 = u).map Prod.snd =
      if mark x ≠ 0 ∧ u ∈ R x then [col x] else [] := by
  unfold block
  by_cases hm : mark x = 0
  · simp [hm]
  simp only [hm, ↓reduceIte]
  rw [List.filter_map, List.map_map]
  have hf : (R x).filter ((fun p : ℕ × ℕ => decide (p.1 = u)) ∘ fun v => (v, col x)) =
      (R x).filter (· = u) := rfl
  rw [hf, List.filter_eq]
  by_cases hu : u ∈ R x
  · rw [List.count_eq_one_of_mem hnd hu]
    simp [hm, hu]
  · rw [List.count_eq_zero_of_not_mem hu]
    simp [hu]

/-- The colours of the incidences of target `u` are the colours of the marked vertices whose row
contains `u`, in increasing order. -/
theorem map_snd_filter_pairs (hnd : ∀ x < n, (R x).Nodup) (u : ℕ) :
    ((pairs R mark col n).filter fun p => p.1 = u).map Prod.snd =
      ((List.range n).filter fun x => mark x ≠ 0 ∧ u ∈ R x).map col := by
  rw [pairs, List.filter_flatMap, List.map_flatMap, List.flatMap_def,
    List.map_congr_left fun x hx => map_snd_filter_block (hnd x (List.mem_range.1 hx)) u]
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : mark a ≠ 0 ∧ u ∈ R a <;> simp_all

/-- **The family of the sorted incidences.** For symmetric rows without repeated entries and
colours below `n`, the list `u` of `fam` is the sorted list of the colours of the
marked entries of the row of `u`. -/
theorem fam_eq (hnd : ∀ x < n, (R x).Nodup)
    (hsym : ∀ u < n, ∀ x, x ∈ R u ↔ x < n ∧ u ∈ R x) (hcol : ∀ x < n, col x < n) :
    fam (pairs R mark col n) n = (nbrFam R mark col n).map Lists.msetSort := by
  set P := pairs R mark col n with hP
  have hkey : ∀ i < P.length, clr P i < n := by
    intro i hi
    have hm : P.getD i (0, 0) ∈ P := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    unfold clr
    generalize P.getD i (0, 0) = q at hm ⊢
    rw [hP, pairs, List.mem_flatMap] at hm
    obtain ⟨x, hx, hb⟩ := hm
    have hx' := List.mem_range.1 hx
    unfold block at hb
    split_ifs at hb with h
    · simp at hb
    · obtain ⟨u, -, hu⟩ := List.mem_map.1 hb
      rw [← hu]
      exact hcol x hx'
  rw [fam, nbrFam, List.map_map]
  refine List.map_congr_left fun u hu => ?_
  have hu' : u < n := List.mem_range.1 hu
  simp only [Function.comp_apply]
  set L := ((sortIdx (clr P) n P.length).filter fun i => tgt P i = u).map (clr P) with hL
  have hsorted : L.Pairwise (· ≤ ·) := by
    rw [hL, List.pairwise_map]
    exact ((pairwise_sortIdx (key := clr P) (K := n) (N := P.length)).filter _).imp
      fun h => by rcases h with h | ⟨h, -⟩ <;> omega
  have hperm₁ : L.Perm (((List.range n).filter fun x => mark x ≠ 0 ∧ u ∈ R x).map col) := by
    rw [hL, ← map_snd_filter_pairs hnd u, ← hP, ← map_clr_filter_tgt]
    exact ((sortIdx_perm hkey).filter _).map _
  have hperm₂ : ((List.range n).filter fun x => mark x ≠ 0 ∧ u ∈ R x).Perm
      ((R u).filter fun x => mark x ≠ 0) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) ((hnd u hu').filter _)).2
      fun x => ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, hsym u hu' x]
    tauto
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
    hsorted (Lists.msetSort_sorted _) ?_
  exact (hperm₁.trans (hperm₂.map col)).trans (Lists.msetSort_perm _).symm

/-! ### The rows of a graph -/

variable {X : Graph n} {es : List (Fin n × Fin n)}

theorem lt_of_mem_rowsN (hes : IsEdgeList X es) {x : ℕ} (hx : x < n) {u : ℕ}
    (hu : u ∈ rowsN es x) : u < n :=
  ((Incidence.mem_row_half_iff_adj hes ⟨x, hx⟩ u).1 hu).1

theorem nodup_rowsN (hes : IsEdgeList X es) {x : ℕ} (hx : x < n) : (rowsN es x).Nodup := by
  have h := (Incidence.isNeighbourRows_rowsOf hes ⟨x, hx⟩).1
  have := h.map Fin.val_injective
  rwa [Incidence.map_val_rowsOf] at this

theorem mem_rowsN_symm (hes : IsEdgeList X es) {u : ℕ} (hu : u < n) (x : ℕ) :
    x ∈ rowsN es u ↔ x < n ∧ u ∈ rowsN es x := by
  constructor
  · intro h
    obtain ⟨hx, hadj⟩ := (Incidence.mem_row_half_iff_adj hes ⟨u, hu⟩ x).1 h
    exact ⟨hx, (Incidence.mem_row_half_iff_adj hes ⟨x, hx⟩ u).2 ⟨hu, hadj.symm⟩⟩
  · rintro ⟨hx, h⟩
    obtain ⟨_, hadj⟩ := (Incidence.mem_row_half_iff_adj hes ⟨x, hx⟩ u).1 h
    exact (Incidence.mem_row_half_iff_adj hes ⟨u, hu⟩ x).2 ⟨hx, hadj.symm⟩

/-- The row of a vertex lists its neighbours: its length is the degree. -/
theorem length_rowsN (hes : IsEdgeList X es) (x : Fin n) : (rowsN es x).length = deg X x := by
  have h := Incidence.isNeighbourRows_rowsOf hes x
  rw [rowsN, ← Incidence.map_val_rowsOf es x, List.length_map, ← List.toFinset_card_of_nodup h.1,
    show (Incidence.rowsOf es x).toFinset = nbrs X x from Finset.ext fun u => by simp [h.2]]
  rfl

/-- The sorted incidences of the marked vertices of a graph form the family of the table
`refineTab`. -/
theorem fam_rowsN (hes : IsEdgeList X es) (c : Fin n → ℕ) (hc : ∀ x, c x < n)
    (A : Finset (Fin n)) :
    fam (pairs (rowsN es) (indFn A) (natFn c) n) n =
      (nbrFam (rowsN es) (indFn A) (natFn c) n).map Lists.msetSort :=
  fam_eq (fun _ hx => nodup_rowsN hes hx)
    (fun _ hu x => mem_rowsN_symm hes hu x) fun x hx => by rw [natFn_val c ⟨x, hx⟩]; exact hc _

/-- The number of incidences of the marked vertices is the sum of their degrees. -/
theorem length_pairs_rowsN (hes : IsEdgeList X es) (c : Fin n → ℕ) (A : Finset (Fin n)) :
    (pairs (rowsN es) (indFn A) (natFn c) n).length = ∑ x ∈ A, deg X x := by
  rw [length_pairs, ← Fin.sum_univ_eq_sum_range (fun x => if indFn A x = 0 then 0 else
    (rowsN es x).length), ← Finset.sum_filter_add_sum_filter_not univ (· ∈ A)]
  rw [Finset.sum_eq_zero (s := univ.filter fun x => x ∉ A) fun x hx => by
    simp only [Finset.mem_filter] at hx; simp [indFn_val, hx.2], Nat.add_zero]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [indFn_val, hx, length_rowsN hes]

end GraphLinear.Dense.RefineStage
