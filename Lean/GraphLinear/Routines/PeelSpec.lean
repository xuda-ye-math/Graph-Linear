import GraphLinear.Core.KCore
import GraphLinear.Structured.IncidenceGraph

/-!
# Peeling on rows: the functional specification

The functional layer of the peeling routine of `GraphLinear.Routines.Peel` (`kernel def::core`,
`kernel lem::decomposition`: "use counters and a queue for peeling"). The routine sees a graph on
`[n]` through its rows `R v`, lists of numbers; `SymRows n R` says that the rows describe a
symmetric loopless relation on `[n]` without repeated entries, and `IsRowsOf G R` that they list
the neighbours of every vertex of `G` exactly once (the rows of an edge list of `G` do:
`isRowsOf_row_half`).

* `rdeg R S v`: the number of entries of the row of `v` outside the list `S`, the degree of `v`
  that remains after the removal of `S`.
* `IsMaxPeel n R k d`: `d` is a list of distinct vertices, each of which has fewer than `k`
  remaining neighbours after the removal of the vertices before it, and every other vertex has at
  least `k` remaining neighbours after the removal of `d`.
* `ParOK R d par`: `par` records an attachment of every removed vertex: `u + 1` for a neighbour
  `u` that remains when `d[i]` is removed, `0` if there is none.

For the rows of a graph `G`, `rdeg` is `degIn` (`degIn_sdiff_eq_rdeg`), a maximal peeling list on
the rows is a maximal peeling list of `G` in the sense of `Decomp.IsMaximalPeelingList`
(`isMaximalPeelingList_finList`), so the vertices outside `d` form the `k`-core
(`mem_kCore_iff`) and the remaining degrees are the degrees into the `k`-core
(`degIn_kCore_eq_rdeg`).
-/

namespace GraphLinear.Routines.Peel

open Finset Decomp Structured

/-- The rows `R v` (`v < n`) describe a symmetric loopless relation on `[n]` without repeated
entries. -/
structure SymRows (n : ℕ) (R : ℕ → List ℕ) : Prop where
  nodup : ∀ v < n, (R v).Nodup
  lt : ∀ v < n, ∀ u ∈ R v, u < n
  symm : ∀ v < n, ∀ u ∈ R v, v ∈ R u
  irrefl : ∀ v < n, v ∉ R v

/-- The remaining degree of `v` after the removal of the list `S`: the number of entries of the
row of `v` outside `S`. -/
def rdeg (R : ℕ → List ℕ) (S : List ℕ) (v : ℕ) : ℕ := (R v).countP fun u => u ∉ S

/-- A peeling list for the threshold `k`: every element has fewer than `k` remaining neighbours
after the removal of the elements before it. -/
def IsPeel (R : ℕ → List ℕ) (k : ℕ) (d : List ℕ) : Prop :=
  ∀ i (hi : i < d.length), rdeg R (d.take i) d[i] < k

/-- A maximal peeling list of vertices of `[n]` for the threshold `k`. -/
structure IsMaxPeel (n : ℕ) (R : ℕ → List ℕ) (k : ℕ) (d : List ℕ) : Prop where
  nodup : d.Nodup
  lt : ∀ x ∈ d, x < n
  peel : IsPeel R k d
  max : ∀ v < n, v ∉ d → k ≤ rdeg R d v

/-- `par` records attachments for the removal order `d`: it vanishes outside `d`, and for the
vertex `d[i]` it is `u + 1` for a neighbour `u` that remains when `d[i]` is removed, or `0` when
no neighbour remains. -/
def ParOK (R : ℕ → List ℕ) (d : List ℕ) (par : ℕ → ℕ) : Prop :=
  (∀ v, v ∉ d → par v = 0) ∧
    ∀ i (hi : i < d.length), (par d[i] = 0 → ∀ u ∈ R d[i], u ∈ d.take i) ∧
      ∀ u, par d[i] = u + 1 → u ∈ R d[i] ∧ u ∉ d.take i

/-! ### Remaining degrees -/

variable {R : ℕ → List ℕ} {n k : ℕ}

@[simp] theorem rdeg_nil (v : ℕ) : rdeg R [] v = (R v).length := by
  simp [rdeg]

theorem rdeg_le_length (S : List ℕ) (v : ℕ) : rdeg R S v ≤ (R v).length :=
  List.countP_le_length

/-- Removing more vertices leaves fewer neighbours. -/
theorem rdeg_anti {S S' : List ℕ} (h : ∀ x ∈ S, x ∈ S') (v : ℕ) : rdeg R S' v ≤ rdeg R S v :=
  List.countP_mono_left fun u _ hu => by
    simp only [decide_eq_true_eq] at hu ⊢
    exact fun h' => hu (h u h')

theorem countP_not_mem_append {L S : List ℕ} (hL : L.Nodup) {x : ℕ} (hx : x ∉ S) :
    L.countP (fun u => u ∉ S ++ [x]) + (if x ∈ L then 1 else 0) = L.countP fun u => u ∉ S := by
  induction L with
  | nil => simp
  | cons y L ih =>
    rw [List.nodup_cons] at hL
    have ih := ih hL.2
    rw [List.countP_cons, List.countP_cons]
    by_cases hy : y = x
    · subst hy
      have e1 : ¬ (y ∉ S ++ [y]) := by simp
      have e3 : y ∈ y :: L := List.mem_cons_self
      simp only [e1, hx, e3, hL.1, decide_false, decide_true, ↓reduceIte, Bool.false_eq_true,
        not_false_eq_true] at ih ⊢
      omega
    · have e1 : (y ∉ S ++ [x]) ↔ y ∉ S := by simp [hy]
      have e3 : x ∈ y :: L ↔ x ∈ L := by simp [Ne.symm hy]
      simp only [e1, e3]
      omega

/-- Removing one more vertex `x` lowers the remaining degree of each of its neighbours by one. -/
theorem rdeg_append_singleton {S : List ℕ} {u x : ℕ} (hu : (R u).Nodup) (hx : x ∉ S) :
    rdeg R (S ++ [x]) u + (if x ∈ R u then 1 else 0) = rdeg R S u :=
  countP_not_mem_append hu hx

/-- Removing a vertex that is not a neighbour keeps the remaining degree. -/
theorem rdeg_append_of_not_mem {S : List ℕ} {u x : ℕ} (hu : (R u).Nodup) (hx : x ∉ S)
    (hxu : x ∉ R u) : rdeg R (S ++ [x]) u = rdeg R S u := by
  have := rdeg_append_singleton (S := S) hu hx
  simpa [hxu] using this

/-- Two distinct entries of a list that satisfy `p` make `countP p` at least two. -/
theorem two_le_countP {L : List ℕ} {p : ℕ → Bool} {a b : ℕ} (hab : a ≠ b) (ha : a ∈ L)
    (hb : b ∈ L) (hpa : p a) (hpb : p b) : 2 ≤ L.countP p := by
  rw [List.countP_eq_length_filter]
  have hnd : [a, b].Nodup := by simp [hab]
  have hsub : [a, b].Subperm (L.filter p) :=
    hnd.subperm fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      exacts [List.mem_filter.2 ⟨ha, hpa⟩, List.mem_filter.2 ⟨hb, hpb⟩]
  simpa using hsub.length_le

/-! ### Peeling lists -/

theorem isPeel_nil (k : ℕ) : IsPeel R k [] := fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- Removing a vertex with fewer than `k` remaining neighbours extends a peeling list. -/
theorem IsPeel.append {d : List ℕ} (h : IsPeel R k d) {v : ℕ} (hv : rdeg R d v < k) :
    IsPeel R k (d ++ [v]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · rw [List.take_append_of_le_length hi.le, List.getElem_append_left hi]
    exact h i hi
  · simpa using hv

/-- The sum of a function over a list of distinct vertices of `[n]` is at most its sum over
`[n]`. -/
theorem sum_map_le_of_nodup {d : List ℕ} (hnd : d.Nodup) (hlt : ∀ x ∈ d, x < n) (f : ℕ → ℕ) :
    (d.map f).sum ≤ ∑ v ∈ range n, f v := by
  rw [← List.sum_toFinset f hnd]
  exact Finset.sum_le_sum_of_subset fun x hx => mem_range.2 (hlt x (List.mem_toFinset.1 hx))

/-! ### Rows of a graph -/

/-- `R` lists the neighbours of every vertex of `G` exactly once. -/
def IsRowsOf (G : SimpleGraph (Fin n)) (R : ℕ → List ℕ) : Prop :=
  ∀ v : Fin n, (R v).Nodup ∧ ∀ u, u ∈ R v ↔ ∃ hu : u < n, G.Adj v ⟨u, hu⟩

variable {G : SimpleGraph (Fin n)}

theorem IsRowsOf.symRows (hR : IsRowsOf G R) : SymRows n R where
  nodup v hv := (hR ⟨v, hv⟩).1
  lt v hv u hu := ((hR ⟨v, hv⟩).2 u).1 hu |>.1
  symm v hv u hu := by
    obtain ⟨hu', hadj⟩ := ((hR ⟨v, hv⟩).2 u).1 hu
    exact ((hR ⟨u, hu'⟩).2 v).2 ⟨hv, hadj.symm⟩
  irrefl v hv h := by
    obtain ⟨_, hadj⟩ := ((hR ⟨v, hv⟩).2 v).1 h
    exact hadj.ne rfl

/-- The rows of an edge list of `G` list the neighbours of every vertex exactly once. -/
theorem isRowsOf_row_half {es : List (Fin n × Fin n)} (h : Input.IsEdgeList G es) :
    IsRowsOf G (Incidence.row (Incidence.half (Incidence.vals es))) := by
  have hl : ∀ e ∈ es, e.1 ≠ e.2 := fun e he =>
    G.ne_of_adj ((h.2 _).1 (List.mem_map.2 ⟨e, he, rfl⟩))
  exact fun v => ⟨Incidence.nodup_row_half h.1 hl v, Incidence.mem_row_half_iff_adj h v⟩

variable [DecidableRel G.Adj]

/-- On the rows of `G`, the remaining degree after the removal of `D` is the number of
neighbours outside `D`. -/
theorem degIn_sdiff_eq_rdeg (hR : IsRowsOf G R) (D : List (Fin n)) (v : Fin n) :
    degIn G (univ \ D.toFinset) v = rdeg R (D.map Fin.val) v := by
  have hnd := (hR v).1.filter fun u => decide (u ∉ D.map Fin.val)
  rw [rdeg, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd, degIn,
    ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext u
  simp only [Finset.mem_map, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff,
    Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter, (hR v).2, decide_eq_true_eq,
    List.mem_map, Fin.valEmbedding_apply, not_exists, not_and]
  constructor
  · rintro ⟨y, ⟨hadj, hy⟩, rfl⟩
    exact ⟨⟨y.2, hadj⟩, fun z hz hzy => hy (Fin.ext hzy ▸ hz)⟩
  · rintro ⟨⟨hu, hadj⟩, hnot⟩
    exact ⟨⟨u, hu⟩, ⟨hadj, fun h' => hnot _ h' rfl⟩, rfl⟩

/-- A maximal peeling list on the rows of `G` is a maximal peeling list of `G`. -/
theorem isMaximalPeelingList_of (hR : IsRowsOf G R) {D : List (Fin n)}
    (h : IsMaxPeel n R k (D.map Fin.val)) : IsMaximalPeelingList G k D := by
  refine ⟨⟨h.nodup.of_map _, fun i hi => ?_⟩, fun v hv => ?_⟩
  · rw [degIn_sdiff_eq_rdeg hR]
    have := h.peel i (by simpa using hi)
    simpa [List.map_take] using this
  · rw [degIn_sdiff_eq_rdeg hR]
    refine h.max v v.2 fun hv' => hv ?_
    obtain ⟨y, hy, hyv⟩ := List.mem_map.1 hv'
    exact Fin.ext hyv ▸ hy

/-- The vertices of `[n]` named by the entries of `d` below `n`. -/
def finList (n : ℕ) (d : List ℕ) : List (Fin n) :=
  d.filterMap fun x => if hx : x < n then some ⟨x, hx⟩ else none

theorem map_val_finList {d : List ℕ} (h : ∀ x ∈ d, x < n) : (finList n d).map Fin.val = d :=
  Incidence.map_val_filterMap h

theorem mem_finList {d : List ℕ} {v : Fin n} : v ∈ finList n d ↔ v.val ∈ d := by
  simp only [finList, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hxv⟩
    split_ifs at hxv with h
    cases hxv
    exact hx
  · intro hv
    exact ⟨v.val, hv, by simp⟩

variable {d : List ℕ}

/-- **Peeling computes the `k`-core.** For a maximal peeling list `d` on the rows of `G`, the
vertices of `G` that `d` names form a maximal peeling list of `G`. -/
theorem isMaximalPeelingList_finList (hR : IsRowsOf G R) (h : IsMaxPeel n R k d) :
    IsMaximalPeelingList G k (finList n d) :=
  isMaximalPeelingList_of hR (by rwa [map_val_finList h.lt])

/-- The `k`-core consists of the vertices that are not removed. -/
theorem mem_kCore_iff (hR : IsRowsOf G R) (h : IsMaxPeel n R k d) {v : Fin n} :
    v ∈ kCore G k ↔ v.val ∉ d := by
  rw [kCore_eq_of_isMaximalPeelingList G (isMaximalPeelingList_finList hR h)]
  simp [mem_finList]

theorem kCore_eq_filter (hR : IsRowsOf G R) (h : IsMaxPeel n R k d) :
    kCore G k = univ.filter fun v : Fin n => v.val ∉ d := by
  ext v
  simp [mem_kCore_iff hR h]

/-- The remaining degrees after the removal of a maximal peeling list are the degrees into the
`k`-core. -/
theorem degIn_kCore_eq_rdeg (hR : IsRowsOf G R) (h : IsMaxPeel n R k d) (v : Fin n) :
    degIn G (kCore G k) v = rdeg R d v := by
  rw [kCore_eq_of_isMaximalPeelingList G (isMaximalPeelingList_finList hR h),
    degIn_sdiff_eq_rdeg hR, map_val_finList h.lt]

/-- The `k`-core has `n - |d|` vertices. -/
theorem card_kCore_add (hR : IsRowsOf G R) (h : IsMaxPeel n R k d) :
    #(kCore G k) + d.length = n := by
  rw [kCore_eq_of_isMaximalPeelingList G (isMaximalPeelingList_finList hR h),
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    List.toFinset_card_of_nodup ((isMaximalPeelingList_finList hR h).1.1)]
  have hlen : (finList n d).length = d.length := by
    rw [← List.length_map Fin.val, map_val_finList h.lt]
  have hle : (finList n d).toFinset.card ≤ n := by
    simpa using card_le_univ (finList n d).toFinset
  rw [List.toFinset_card_of_nodup ((isMaximalPeelingList_finList hR h).1.1)] at hle
  omega

end GraphLinear.Routines.Peel
