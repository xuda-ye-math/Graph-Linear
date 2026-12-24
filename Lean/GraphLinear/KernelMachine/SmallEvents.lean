import GraphLinear.KernelMachine.SmallFacts
import GraphLinear.KernelMachine.SmallList

/-!
# The small relation on the machine: the lists of the ambiguous vertices

The stage `small` builds the list `qList x` of every ambiguous vertex `x` from one sorted list of
*events*: the event `a < u` stands for the ambiguous vertex of index `a`, the event `u + j` for
the kernel arc of index `j`. An arc is *relevant* when it leads from an ambiguous vertex to a
named vertex. The keys of the events are `(a, 0)` for the vertex `a` and `(a, b + 1)` for a
relevant arc from the vertex `a` to the named vertex at the position `b`; the other arcs get the
key `(u, 0)`. Sorted by their keys (radix sort), the events form the groups of equal keys, and
the first event of every group emits its part of the lists (`emitE`): the vertex `a` its colour
and decoration ranks, a relevant arc the position and the record rank of its head.

`emit_all`: the emissions of the run heads of the sorted events are the concatenation of the
lists `qList x` of the ambiguous vertices in increasing order; `emit_prefix`, `sorted_split`:
the emissions before the event of the vertex `a` are the lists of the vertices before `a`.
-/

namespace GraphLinear.KernelMachine.Small

open Finset Structured Decomp HEGraph Kernel Routines SmallList

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) (ℓ : ℕ)

/-- The first key of an event. -/
noncomputable def k1 (e : ℕ) : ℕ :=
  if e < numAmbiguous G ℓ then e
  else if fl G ℓ (hd G R (e - numAmbiguous G ℓ)) < fl G ℓ (tl G R (e - numAmbiguous G ℓ)) then
    pq G ℓ (tl G R (e - numAmbiguous G ℓ))
  else numAmbiguous G ℓ

/-- The second key of an event. -/
noncomputable def k2 (e : ℕ) : ℕ :=
  if e < numAmbiguous G ℓ then 0
  else if fl G ℓ (hd G R (e - numAmbiguous G ℓ)) < fl G ℓ (tl G R (e - numAmbiguous G ℓ)) then
    np G ℓ (hd G R (e - numAmbiguous G ℓ)) + 1
  else 0

/-- The key of an event. -/
noncomputable def kk (e : ℕ) : ℕ × ℕ := (k1 G R ℓ e, k2 G R ℓ e)

/-- The emission of an event that heads its group. -/
noncomputable def emitE (e : ℕ) : List ℕ :=
  if k1 G R ℓ e < numAmbiguous G ℓ then
    if e < numAmbiguous G ℓ then [ch G ℓ (qn G ℓ e), cr G (qn G ℓ e)]
    else [np G ℓ (hd G R (e - numAmbiguous G ℓ)), rr G R (e - numAmbiguous G ℓ)]
  else []

/-- The list of the ambiguous vertex of index `a` (empty from `u` on). -/
noncomputable def qL (a : ℕ) : List ℕ :=
  if h : a < numAmbiguous G ℓ then qList G ℓ (qEnum G ℓ ⟨a, h⟩) else []

/-- The lists of the ambiguous vertices in increasing order. -/
noncomputable def qls : List (List ℕ) := (List.range (numAmbiguous G ℓ)).map (qL G ℓ)

/-- The events with the keys `ab`. -/
noncomputable def grp (ab : ℕ × ℕ) : List ℕ :=
  (List.range (numAmbiguous G ℓ + (arcs G R).length)).filter fun e =>
    k1 G R ℓ e = ab.1 ∧ k2 G R ℓ e = ab.2

/-- The events sorted by their keys (the radix sort). -/
noncomputable def sorted : List ℕ :=
  csort (k1 G R ℓ) (numAmbiguous G ℓ + 1)
    (sortIdx (k2 G R ℓ) ((namedList G ℓ).length + 1) (numAmbiguous G ℓ + (arcs G R).length))

variable {G R ℓ}

/-! ### The events -/

theorem bit_lt_bit_iff {p q : Prop} : bit p < bit q ↔ ¬ p ∧ q := by
  unfold bit
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem k_vertex {e : ℕ} (he : e < numAmbiguous G ℓ) :
    k1 G R ℓ e = e ∧ k2 G R ℓ e = 0 ∧ emitE G R ℓ e =
      [chiRank G ℓ (qEnum G ℓ ⟨e, he⟩), coreRank G (qEnum G ℓ ⟨e, he⟩).1] := by
  have h1 : k1 G R ℓ e = e := by simp [k1, he]
  refine ⟨h1, by simp [k2, he], ?_⟩
  rw [emitE, h1, qn_eq he, ch_eq, cr_eq]
  simp [he]

/-- The keys and the emission of a relevant arc. -/
theorem k_rel {j : ℕ} (hj : j < (arcs G R).length)
    (hx : (kernel G).vtx ((arcs G R)[j]) ∈ ambiguousSet G ℓ)
    (hy : (kernel G).head ((arcs G R)[j]) ∉ ambiguousSet G ℓ) :
    ∃ i : Fin (numAmbiguous G ℓ), qEnum G ℓ i = (kernel G).vtx ((arcs G R)[j]) ∧
      k1 G R ℓ (numAmbiguous G ℓ + j) = i ∧
      k2 G R ℓ (numAmbiguous G ℓ + j) = namedPos G ℓ ((kernel G).head ((arcs G R)[j])) + 1 ∧
      emitE G R ℓ (numAmbiguous G ℓ + j) = [namedPos G ℓ ((kernel G).head ((arcs G R)[j])),
        recordRank G ((kernel G).vtx ((arcs G R)[j])) ((kernel G).head ((arcs G R)[j]))] := by
  obtain ⟨i, hi, hp⟩ := pq_vnum hx
  have hr : fl G ℓ (hd G R j) < fl G ℓ (tl G R j) := by
    rw [hd_eq hj, tl_eq hj, fl_eq, fl_eq, bit_lt_bit_iff]
    exact ⟨hy, hx⟩
  have hu : ¬ numAmbiguous G ℓ + j < numAmbiguous G ℓ := by omega
  have e1 : k1 G R ℓ (numAmbiguous G ℓ + j) = i := by
    simp only [k1, hu, ↓reduceIte, Nat.add_sub_cancel_left, hr]
    rw [tl_eq hj, hp]
  refine ⟨i, hi, e1, ?_, ?_⟩
  · simp only [k2, hu, ↓reduceIte, Nat.add_sub_cancel_left, hr]
    rw [hd_eq hj, np_eq]
  · simp only [emitE, e1, i.2, ↓reduceIte, hu, Nat.add_sub_cancel_left]
    rw [hd_eq hj, np_eq, rr_eq hj]

/-- The keys and the emission of an arc that is not relevant. -/
theorem k_irr {j : ℕ} (hj : j < (arcs G R).length)
    (h : ¬ ((kernel G).vtx ((arcs G R)[j]) ∈ ambiguousSet G ℓ ∧
      (kernel G).head ((arcs G R)[j]) ∉ ambiguousSet G ℓ)) :
    k1 G R ℓ (numAmbiguous G ℓ + j) = numAmbiguous G ℓ ∧
      k2 G R ℓ (numAmbiguous G ℓ + j) = 0 ∧ emitE G R ℓ (numAmbiguous G ℓ + j) = [] := by
  have hr : ¬ fl G ℓ (hd G R j) < fl G ℓ (tl G R j) := by
    rw [hd_eq hj, tl_eq hj, fl_eq, fl_eq, bit_lt_bit_iff]
    exact fun h' => h ⟨h'.2, h'.1⟩
  have hu : ¬ numAmbiguous G ℓ + j < numAmbiguous G ℓ := by omega
  have e1 : k1 G R ℓ (numAmbiguous G ℓ + j) = numAmbiguous G ℓ := by
    simp only [k1, hu, ↓reduceIte, Nat.add_sub_cancel_left, hr]
  refine ⟨e1, ?_, ?_⟩
  · simp only [k2, hu, ↓reduceIte, Nat.add_sub_cancel_left, hr]
  · simp [emitE, e1]

/-- The event `u + j` of an arc. -/
theorem event_arc {e : ℕ} (he : ¬ e < numAmbiguous G ℓ) :
    e = numAmbiguous G ℓ + (e - numAmbiguous G ℓ) := by omega

/-- The keys are below `u + 1` and `#named + 1`. -/
theorem k_lt {e : ℕ} (he : e < numAmbiguous G ℓ + (arcs G R).length) :
    k1 G R ℓ e < numAmbiguous G ℓ + 1 ∧ k2 G R ℓ e < (namedList G ℓ).length + 1 := by
  by_cases h : e < numAmbiguous G ℓ
  · obtain ⟨h1, h2, -⟩ := k_vertex (R := R) h
    omega
  · rw [event_arc h]
    have hj : e - numAmbiguous G ℓ < (arcs G R).length := by omega
    by_cases hr : (kernel G).vtx ((arcs G R)[e - numAmbiguous G ℓ]) ∈ ambiguousSet G ℓ ∧
        (kernel G).head ((arcs G R)[e - numAmbiguous G ℓ]) ∉ ambiguousSet G ℓ
    · obtain ⟨i, -, h1, h2, -⟩ := k_rel hj hr.1 hr.2
      have := namedPos_lt ((mem_named G).2 hr.2)
      omega
    · obtain ⟨h1, h2, -⟩ := k_irr hj hr
      omega

/-- A record is nonempty exactly when a stored arc realises it. -/
theorem recordList_ne_nil_iff (x y : KVert G) : recordList G x y ≠ [] ↔
    ∃ h : KHalf G, (kernel G).vtx h = x ∧ (kernel G).head h = y ∧ IsStored G h := by
  rw [Ne, List.eq_nil_iff_forall_not_mem, not_forall]
  simp only [not_not, recordList, Multiset.mem_sort, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter,
    mem_univ, true_and]
  constructor
  · rintro ⟨m, h, hh, -⟩
    exact ⟨h, hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨_, h, hh, rfl⟩

/-! ### The groups -/

theorem grp_vertex {a : ℕ} (ha : a < numAmbiguous G ℓ) : grp G R ℓ (a, 0) = [a] := by
  refine filter_range_eq_singleton (by omega) fun e he => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
  · by_cases h : e < numAmbiguous G ℓ
    · simpa [(k_vertex (R := R) h).1] using h1
    · exfalso
      rw [event_arc h] at h1 h2
      have hj : e - numAmbiguous G ℓ < (arcs G R).length := by omega
      by_cases hr : (kernel G).vtx ((arcs G R)[e - numAmbiguous G ℓ]) ∈ ambiguousSet G ℓ ∧
          (kernel G).head ((arcs G R)[e - numAmbiguous G ℓ]) ∉ ambiguousSet G ℓ
      · obtain ⟨i, -, -, h2', -⟩ := k_rel hj hr.1 hr.2
        simp only at h2
        omega
      · obtain ⟨h1', -, -⟩ := k_irr hj hr
        simp only at h1
        omega
  · rintro rfl
    exact ⟨(k_vertex (R := R) ha).1, (k_vertex (R := R) ha).2.1⟩

/-- The emissions of the groups of the vertex `a`: its list. -/
theorem block_emit {a : ℕ} (ha : a < numAmbiguous G ℓ) (hR : Peel.IsRowsOf G R) :
    (List.range ((namedList G ℓ).length + 1)).flatMap (fun b =>
      ((grp G R ℓ (a, b)).head?.toList).flatMap (emitE G R ℓ)) = qL G ℓ a := by
  set x := qEnum G ℓ ⟨a, ha⟩ with hx
  rw [List.range_succ_eq_map, List.flatMap_cons, grp_vertex ha, qL]
  simp only [ha, ↓reduceDIte]
  rw [qList, namedRecords_eq_flatMap, List.flatMap_map]
  simp only [List.head?_cons, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, (k_vertex (R := R) ha).2.2, List.cons_append, List.nil_append]
  congr 2
  refine List.flatMap_congr fun b hb => ?_
  rw [List.mem_range] at hb
  have hA : ∀ e ∈ grp G R ℓ (a, b + 1), ∃ j, ∃ hj : j < (arcs G R).length,
      e = numAmbiguous G ℓ + j ∧ (kernel G).vtx ((arcs G R)[j]) = x ∧
      (kernel G).head ((arcs G R)[j]) ∉ ambiguousSet G ℓ ∧
      namedPos G ℓ ((kernel G).head ((arcs G R)[j])) = b ∧
      emitE G R ℓ e = [b, recordRank G x ((kernel G).head ((arcs G R)[j]))] := by
    intro e he
    simp only [grp, List.mem_filter, List.mem_range, decide_eq_true_eq] at he
    obtain ⟨heN, h1, h2⟩ := he
    have hu : ¬ e < numAmbiguous G ℓ := fun h => by
      rw [(k_vertex (R := R) h).2.1] at h2
      omega
    have hj : e - numAmbiguous G ℓ < (arcs G R).length := by omega
    rw [event_arc hu] at h1 h2 ⊢
    by_cases hr : (kernel G).vtx ((arcs G R)[e - numAmbiguous G ℓ]) ∈ ambiguousSet G ℓ ∧
        (kernel G).head ((arcs G R)[e - numAmbiguous G ℓ]) ∉ ambiguousSet G ℓ
    · obtain ⟨i, hi, h1', h2', he'⟩ := k_rel hj hr.1 hr.2
      have hia : i = ⟨a, ha⟩ := Fin.ext (h1'.symm.trans h1)
      subst hia
      refine ⟨_, hj, rfl, hi.symm, hr.2, by omega, ?_⟩
      rw [he', ← hi]
      congr 1
      omega
    · obtain ⟨h1', -, -⟩ := k_irr hj hr
      omega
  rcases hg : grp G R ℓ (a, b + 1) with _ | ⟨e, rest⟩
  · simp only [List.head?_nil, Option.toList_none, List.flatMap_nil]
    split_ifs with hc
    swap
    · rfl
    exfalso
    obtain ⟨y, hy, hpos, hrec⟩ := hc
    obtain ⟨h, hv, hh, -⟩ := (recordList_ne_nil_iff x y).1 hrec
    have hj := arcIdx_lt G hR h
    have hjh : (arcs G R)[arcIdx G R h] = h := List.getElem_idxOf hj
    have hxQ : x ∈ ambiguousSet G ℓ := qEnum_mem _
    obtain ⟨i, hi, h1, h2, -⟩ := k_rel hj (by rw [hjh, hv]; exact hxQ)
      (by rw [hjh, hh]; exact (mem_named G).1 hy)
    have hia : i = ⟨a, ha⟩ := ((ambiguousSet G ℓ).orderEmbOfFin rfl).injective
      (show qEnum G ℓ i = qEnum G ℓ ⟨a, ha⟩ by rw [hi, hjh, hv])
    have hmem : numAmbiguous G ℓ + arcIdx G R h ∈ grp G R ℓ (a, b + 1) := by
      simp only [grp, List.mem_filter, List.mem_range, decide_eq_true_eq]
      refine ⟨by omega, by rw [h1, hia], by rw [h2, hjh, hh, hpos]⟩
    rw [hg] at hmem
    exact List.not_mem_nil hmem
  · have he : e ∈ grp G R ℓ (a, b + 1) := by
      rw [hg]
      exact List.mem_cons_self
    obtain ⟨j, hj, rfl, hv, hy, hpos, hemit⟩ := hA e he
    simp only [List.head?_cons, Option.toList_some, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hemit]
    have hst : IsStored G ((arcs G R)[j]) := Or.inl fun e => hy (by
      rw [← e, hv]
      exact qEnum_mem _)
    have hex : ∃ y ∈ named G ℓ, namedPos G ℓ y = b ∧ recordList G x y ≠ [] :=
      ⟨_, (mem_named G).2 hy, hpos, (recordList_ne_nil_iff x _).2 ⟨_, hv, rfl, hst⟩⟩
    split_ifs with hc
    · rw [namedPos_injOn' hc.choose_spec.1 ((mem_named G).2 hy)
        (hc.choose_spec.2.1.trans hpos.symm)]
    · exact absurd hex hc

/-! ### The sorted events -/

theorem sorted_eq : sorted G R ℓ =
    (pairs (numAmbiguous G ℓ + 1) ((namedList G ℓ).length + 1)).flatMap (grp G R ℓ) :=
  csort_sortIdx_eq _ _ _ _ _

theorem kk_of_mem_grp {ab : ℕ × ℕ} {e : ℕ} (he : e ∈ grp G R ℓ ab) : kk G R ℓ e = ab := by
  simp only [grp, List.mem_filter, decide_eq_true_eq] at he
  exact Prod.ext he.2.1 he.2.2

theorem runHeads_pairs {x : ℕ} (hx : x ≤ numAmbiguous G ℓ + 1) :
    runHeads (kk G R ℓ) ((pairs x ((namedList G ℓ).length + 1)).flatMap (grp G R ℓ))
      (numAmbiguous G ℓ + 1, 0) =
      (pairs x ((namedList G ℓ).length + 1)).flatMap fun ab => (grp G R ℓ ab).head?.toList := by
  refine runHeads_flatMap _ _ _ id (fun ab _ e he => kk_of_mem_grp he)
    (by rw [List.map_id]; exact nodup_pairs _ _) _ fun ab hab e => ?_
  rw [mem_pairs] at hab
  have := congrArg Prod.fst e
  simp only [id] at this
  omega

/-- **The emissions before the vertex `x`** are the lists of the vertices before `x`. -/
theorem emit_prefix (hR : Peel.IsRowsOf G R) {x : ℕ} (hx : x ≤ numAmbiguous G ℓ) :
    (runHeads (kk G R ℓ) ((pairs x ((namedList G ℓ).length + 1)).flatMap (grp G R ℓ))
      (numAmbiguous G ℓ + 1, 0)).flatMap (emitE G R ℓ) =
      ((List.range x).map (qL G ℓ)).flatten := by
  rw [runHeads_pairs (by omega), List.flatMap_assoc, pairs, List.flatMap_assoc]
  simp only [List.flatMap_map]
  rw [← List.flatMap_def]
  refine List.flatMap_congr fun a ha => ?_
  exact block_emit (by have := List.mem_range.1 ha; omega) hR

theorem nodup_sorted : (sorted G R ℓ).Nodup := by
  have hk : ∀ e < numAmbiguous G ℓ + (arcs G R).length,
      k2 G R ℓ e < (namedList G ℓ).length + 1 := fun e he => (k_lt he).2
  refine ((csort_perm fun e he => ?_).nodup_iff).2 (nodup_sortIdx hk)
  exact (k_lt (List.mem_range.1 ((sortIdx_perm hk).subset he))).1

theorem length_sorted :
    (sorted G R ℓ).length = numAmbiguous G ℓ + (arcs G R).length := by
  have hk : ∀ e < numAmbiguous G ℓ + (arcs G R).length,
      k2 G R ℓ e < (namedList G ℓ).length + 1 := fun e he => (k_lt he).2
  rw [sorted, length_csort fun e he => ?_, length_sortIdx hk]
  exact (k_lt (List.mem_range.1 ((sortIdx_perm hk).subset he))).1

/-- **The emissions of the sorted events** are the lists of all ambiguous vertices. -/
theorem emit_all (hR : Peel.IsRowsOf G R) :
    (runHeads (kk G R ℓ) (sorted G R ℓ) (numAmbiguous G ℓ + 1, 0)).flatMap (emitE G R ℓ) =
      (qls G ℓ).flatten := by
  rw [sorted_eq, pairs_succ, List.flatMap_append, runHeads_append, List.flatMap_append,
    emit_prefix hR le_rfl, qls]
  refine (List.append_right_eq_self).2 (List.flatMap_eq_nil_iff.2 fun e he => ?_)
  have he' := (runHeads_sublist _ _ _).subset he
  obtain ⟨ab, hab, he''⟩ := List.mem_flatMap.1 he'
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hab
  have hk := congrArg Prod.fst (kk_of_mem_grp he'')
  simp only [kk] at hk
  simp [emitE, hk]

/-- The sorted events start with the events before the vertex `x`, then the vertex `x`. -/
theorem sorted_split {x : ℕ} (hx : x < numAmbiguous G ℓ) : ∃ T, sorted G R ℓ =
    (pairs x ((namedList G ℓ).length + 1)).flatMap (grp G R ℓ) ++ x :: T := by
  obtain ⟨P, hP⟩ := pairs_split (show x < numAmbiguous G ℓ + 1 by omega) (namedList G ℓ).length
  refine ⟨P.flatMap (grp G R ℓ), ?_⟩
  rw [sorted_eq, hP, List.flatMap_append, List.flatMap_cons, grp_vertex hx]
  rfl

theorem mem_runHeads_sorted {a : ℕ} (ha : a < numAmbiguous G ℓ) :
    a ∈ runHeads (kk G R ℓ) (sorted G R ℓ) (numAmbiguous G ℓ + 1, 0) := by
  rw [sorted_eq, runHeads_pairs le_rfl]
  refine List.mem_flatMap.2 ⟨(a, 0), mem_pairs.2 ⟨by omega, by omega⟩, ?_⟩
  simp [grp_vertex ha]

theorem length_flatten_qls_le (hR : Peel.IsRowsOf G R) :
    (qls G ℓ).flatten.length ≤ 2 * (numAmbiguous G ℓ + (arcs G R).length) := by
  rw [← emit_all hR]
  refine (length_flatMap_le_two (fun e => ?_) _).trans ?_
  · unfold emitE
    split_ifs <;> simp
  · have := (runHeads_sublist (kk G R ℓ) (sorted G R ℓ) (numAmbiguous G ℓ + 1, 0)).length_le
    rw [length_sorted] at this
    omega

theorem length_qls : (qls G ℓ).length = numAmbiguous G ℓ := by simp [qls]

theorem offs_qls {x : ℕ} (hx : x ≤ numAmbiguous G ℓ) :
    offs (qls G ℓ) x = ((List.range x).map (qL G ℓ)).flatten.length := by
  rw [offs, qls, List.length_flatten, List.map_map, List.map_map, ← List.map_take,
    List.take_range, Nat.min_eq_left hx]

/-- **The ranks of the lists are the vertex colours of the small relation.** -/
theorem tab_lsRank : tab (numAmbiguous G ℓ) (lsRank (qls G ℓ)) = List.ofFn (qInst G ℓ).vc := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [length_tab] at h1
  have hkey : ∀ j : Fin (numAmbiguous G ℓ), Lists.shortlexKey ((qls G ℓ).getD j []) =
      qKey G ℓ (qEnum G ℓ j) := fun j => by
    simp [qls, qL, j.2, qKey]
  simp only [tab, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [lsRank, length_qls, rankBy_range _ h1, Rank.denseRank]
  simp only [hkey]
  rw [show Lists.shortlexKey ((qls G ℓ).getD i []) = qKey G ℓ (qEnum G ℓ ⟨i, h1⟩) from
    hkey ⟨i, h1⟩]
  change _ = qRank G ℓ (qEnum G ℓ ⟨i, h1⟩)
  unfold qRank
  congr 1
  ext k
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, qEnum_mem j, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, rfl⟩ := exists_qEnum hx
    exact ⟨j, rfl⟩

end GraphLinear.KernelMachine.Small
