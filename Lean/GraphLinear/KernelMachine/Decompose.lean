import GraphLinear.Kernel.Decomposition
import GraphLinear.KernelMachine.Arcs
import GraphLinear.KernelMachine.Functional
import GraphLinear.Routines.CoreRun

/-!
# The decomposition on the machine: the suppressed paths

The walk `trace` from a dart at a branch vertex through the vertices of core degree two computes
the suppressed path of the kernel arc of that dart (`trace_spec`): the list of its internal
vertices, its head, and the last dart of the walk, whose reverse is the opposite arc. One step of
the walk is `nextCore`, the other core neighbour of a vertex of core degree two
(`nextCore_eq`).

Every internal path vertex lies on the suppressed paths of exactly two kernel arcs, an arc and
its opposite, so a weight on the vertices summed along all suppressed paths is at most twice
its total (`sum_ints_le`); in particular the lists of internal vertices have total length at
most `2 n`, and the number of kernel arcs is at most the number `2 m` of darts
(`arcs_length_le`).
-/

namespace GraphLinear.KernelMachine

open Finset Decomp HEGraph Kernel Routines Structured.Incidence

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

namespace Decompose

/-- The traversal from the second arc is the traversal from the first one, shifted. -/
theorem arcSeq_arcSeq_one {V H : Type*} (X : HEGraph V H) [DecidableEq V] [Fintype H]
    [DecidableEq H] (x : H) (k : ℕ) : X.arcSeq (X.arcSeq x 1) k = X.arcSeq x (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [arcSeq_succ, ih, ← arcSeq_succ]

/-- The head of a dart of the core graph in its dart multigraph is its second vertex. -/
theorem coreHE_head (d : (coreGraph G).Dart) : (coreHE G).head d = d.snd := rfl

/-- A vertex of the core is kept by the suppression exactly when its core degree is not two. -/
theorem kept_iff_of_mem_core {v : Fin n} (hv : v ∈ core G) :
    (coreHE G).Kept v ↔ coreDeg G v ≠ 2 := by
  have := two_le_coreDeg G hv
  rw [Kept, coreHE_degree]
  omega

/-- The core degree read from the table `ext0`. -/
theorem ext0_coreDeg (v : Fin n) : ext0 (coreDeg G) v.val = coreDeg G v := ext0_val _ v

variable {G}

/-- At the head `w` of a dart `(v, w)` of the core graph with core degree two, the entries of
the row of `w` in the core other than `v` are exactly the head of the next arc of the
traversal. -/
theorem mem_filter_nextCore_iff {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R)
    (y : (coreGraph G).Dart) (h2 : coreDeg G y.snd = 2) (x : ℕ) :
    x ∈ (R y.snd.val).filter (fun x => decide (ext0 (coreDeg G) x ≠ 0 ∧ x ≠ y.fst.val)) ↔
      x = ((coreHE G).arcSeq y 1).snd.val := by
  set d' := (coreHE G).arcSeq y 1 with hd'
  have hdeg : (coreHE G).degree ((coreHE G).vtx ((coreHE G).opp y)) = 2 := by
    rw [coreHE_degree]; exact h2
  have hd'e : (coreHE G).other ((coreHE G).opp y) = d' := rfl
  obtain ⟨hvtx, hne⟩ := ((coreHE G).other_eq_iff hdeg).1 hd'e
  have hfst : d'.fst = y.snd := hvtx
  have hsnd : d'.snd ≠ y.fst := by
    intro e
    exact hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst e))
  have hw : y.snd ∈ core G := y.adj.2.2
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hx, hc, hxv⟩
    obtain ⟨hxn, hadj⟩ := ((hG y.snd).2 x).1 hx
    have hc' : coreDeg G ⟨x, hxn⟩ ≠ 0 := by
      rwa [show x = (⟨x, hxn⟩ : Fin n).val from rfl, ext0_coreDeg] at hc
    have hxc := mem_core_of_coreDeg_ne_zero G hc'
    let e : (coreGraph G).Dart := ⟨(y.snd, ⟨x, hxn⟩), ⟨hadj, hw, hxc⟩⟩
    have he : (coreHE G).other ((coreHE G).opp y) = e := by
      refine ((coreHE G).other_eq_iff hdeg).2 ⟨rfl, fun h => hxv ?_⟩
      have := congrArg (fun d : (coreGraph G).Dart => d.snd.val) h
      exact this
    have : d' = e := hd'e.symm.trans he
    rw [this]
  · rintro rfl
    have hadj := d'.adj
    rw [hfst] at hadj
    refine ⟨((hG y.snd).2 _).2 ⟨d'.snd.2, hadj.1⟩, ?_, fun e => hsnd (Fin.ext e)⟩
    rw [ext0_coreDeg]
    have := two_le_coreDeg G hadj.2.2
    omega

/-- **One step of the walk**: at the head `w` of a dart `(v, w)` of the core graph with core
degree two, `nextCore` finds the other core neighbour of `w`, the head of the next arc of the
traversal. -/
theorem nextCore_eq {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) (y : (coreGraph G).Dart)
    (h2 : coreDeg G y.snd = 2) :
    nextCore R (ext0 (coreDeg G)) y.fst.val y.snd.val = ((coreHE G).arcSeq y 1).snd.val := by
  have hmem := mem_filter_nextCore_iff hG y h2
  unfold nextCore
  cases hL : (R y.snd.val).filter (fun x => decide
      (ext0 (coreDeg G) x ≠ 0 ∧ x ≠ y.fst.val)) with
  | nil =>
    have := (hmem ((coreHE G).arcSeq y 1).snd.val).2 rfl
    rw [hL] at this
    simp at this
  | cons x l =>
    have := (hmem x).1 (by rw [hL]; exact List.mem_cons_self ..)
    simp [this]

/-- **The walk along a traversal**: from a dart `y` of the core graph whose traversal passes
`N` vertices of core degree two and then reaches a vertex of another core degree, the walk with
fuel at least `N` lists the heads of the first `N` arcs and stops at the head of the arc `N`,
whose tail is the vertex before. -/
theorem trace_eq {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) :
    ∀ (N f : ℕ) (y : (coreGraph G).Dart), N ≤ f →
      (∀ i < N, coreDeg G ((coreHE G).arcSeq y i).snd = 2) →
      coreDeg G ((coreHE G).arcSeq y N).snd ≠ 2 →
      trace R (ext0 (coreDeg G)) f y.fst.val y.snd.val =
        ((List.range N).map fun i => ((coreHE G).arcSeq y i).snd.val,
          ((coreHE G).arcSeq y N).snd.val, ((coreHE G).arcSeq y N).fst.val)
  | 0, f, y, _, _, hN => by
    simp only [arcSeq_zero] at hN
    cases f with
    | zero => rfl
    | succ f => simp [trace, ext0_coreDeg, hN]
  | N + 1, f, y, hf, hi, hN => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have h0 := hi 0 (Nat.succ_pos N)
    simp only [arcSeq_zero] at h0
    have hn := nextCore_eq hG y h0
    have hfst : ((coreHE G).arcSeq y 1).fst = y.snd := (coreHE G).vtx_arcSeq_succ y 0
    have ih := trace_eq hG N f ((coreHE G).arcSeq y 1) (by omega)
      (fun i hi' => by rw [arcSeq_arcSeq_one]; exact hi (i + 1) (by omega))
      (by rw [arcSeq_arcSeq_one]; exact hN)
    rw [hfst] at ih
    simp only [arcSeq_arcSeq_one] at ih
    simp only [trace, ext0_coreDeg, h0, ↓reduceIte, hn, ih, List.range_succ_eq_map,
      List.map_cons, List.map_map, arcSeq_zero]
    rfl

end Decompose

open Decompose

/-- **The walk computes the suppressed path**: from the dart of a kernel arc it lists the
internal vertices of its path, stops at its head, and the last dart of the walk, reversed, is
the opposite arc. -/
theorem trace_spec {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) (h : KHalf G) :
    (trace R (ext0 (coreDeg G)) n h.1.fst.val h.1.snd.val).1 = (interior G h).map Fin.val ∧
      (trace R (ext0 (coreDeg G)) n h.1.fst.val h.1.snd.val).2.1 =
        vnum G ((kernel G).head h) ∧
      arc? G (trace R (ext0 (coreDeg G)) n h.1.fst.val h.1.snd.val).2.1
        (trace R (ext0 (coreDeg G)) n h.1.fst.val h.1.snd.val).2.2 =
          some ((kernel G).opp h) := by
  obtain ⟨x, hx⟩ := h
  have hs := (coreHE G).suppressLen_spec ((coreHE G).reaches_of_kept hx)
  set N := (coreHE G).suppressLen x with hNdef
  have hcore : ∀ i, ((coreHE G).arcSeq x i).snd ∈ core G := fun i =>
    ((coreHE G).arcSeq x i).adj.2.2
  have hlen : (interior G ⟨x, hx⟩).length = N := by
    simp [Kernel.interior, HEGraph.suppressInterior, hNdef]
  have hNn : N ≤ n := by
    rw [← hlen]
    simpa using (interior_spec G ⟨x, hx⟩).1.length_le_card
  have ht := trace_eq hG N n x hNn
    (fun i hi => by
      have := hs.2 i hi
      rw [coreHE_head, kept_iff_of_mem_core G (hcore i)] at this
      omega)
    (by have := hs.1; rwa [coreHE_head, kept_iff_of_mem_core G (hcore N)] at this)
  rw [ht]
  refine ⟨?_, rfl, ?_⟩
  · rw [Kernel.interior, HEGraph.suppressInterior, List.map_map]
    rfl
  · exact (arc?_eq_some_iff G).2 ⟨rfl, rfl⟩

namespace Decompose

variable {G}

/-- The kernel arcs with tail below `m` are at most as many as the entries of the rows of the
vertices below `m`. -/
theorem length_arcsBelow_le (R : ℕ → List ℕ) :
    ∀ m, ((List.range m).flatMap fun v => (R v).filterMap (arc? G v)).length ≤ Peel.ofs R m
  | 0 => by simp [Peel.ofs]
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, Peel.ofs_succ]
    have := length_arcsBelow_le R m
    have := List.length_filterMap_le (arc? G m) (R m)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

omit [DecidableRel G.Adj] in
/-- The rows of an edge list have total length `2 m`. -/
theorem ofs_rows (es : List (Fin n × Fin n)) : Peel.ofs (rows es) n = 2 * es.length := by
  have hes2 : ∀ e ∈ vals es, e.1 < n ∧ e.2 < n := by
    intro e he
    simp only [vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  rw [rows, Peel.ofs_row, off_eq_length (fst_mem_half hes2), length_half]
  simp [vals]

theorem sum_map_ite_eq {α : Type*} [DecidableEq α] (a : α) :
    ∀ L : List α, (L.map fun x => if x = a then 1 else 0).sum = L.count a
  | [] => rfl
  | x :: L => by
    rw [List.map_cons, List.sum_cons, sum_map_ite_eq a L, List.count_cons]
    by_cases h : x = a
    · simp [h]; omega
    · simp [h]

theorem count_le_one {α : Type*} [DecidableEq α] {L : List α} (h : L.Nodup) (a : α) :
    L.count a ≤ 1 :=
  List.nodup_iff_count_le_one.1 h a

/-- A vertex lies on the suppressed paths of at most two kernel arcs. -/
theorem count_ints_le {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) (u : ℕ) :
    (ints G R).flatten.count u ≤ 2 := by
  have hnd := (arcs_spec G hG).1
  rw [List.count_flatten, ints, List.map_map]
  by_cases hex : ∃ h : KHalf G, u ∈ (interior G h).map Fin.val
  · obtain ⟨h0, hh0⟩ := hex
    obtain ⟨v0, hv0, rfl⟩ := List.mem_map.1 hh0
    have hb : ∀ h ∈ arcs G R, (List.count v0.val ∘ fun h => (interior G h).map Fin.val) h ≤
        (fun h => (if h = h0 then 1 else 0) + if h = (kernel G).opp h0 then 1 else 0) h := by
      intro h _
      simp only [Function.comp]
      by_cases hu : v0.val ∈ (interior G h).map Fin.val
      · have h1 : ((interior G h).map Fin.val).count v0.val ≤ 1 :=
          List.nodup_iff_count_le_one.1
            ((interior_spec G h).1.map Fin.val_injective) _
        obtain ⟨v, hv, hvv⟩ := List.mem_map.1 hu
        obtain rfl := Fin.ext hvv
        rcases interior_unique G hv0 hv with rfl | rfl <;> simp <;> omega
      · rw [List.count_eq_zero.2 hu]
        exact Nat.zero_le _
    refine (List.sum_le_sum hb).trans ?_
    rw [List.sum_map_add, sum_map_ite_eq, sum_map_ite_eq]
    convert Nat.add_le_add (count_le_one hnd h0) (count_le_one hnd ((kernel G).opp h0))
  · push Not at hex
    have : ∀ h ∈ arcs G R, (List.count u ∘ fun h => (interior G h).map Fin.val) h = 0 :=
      fun h _ => List.count_eq_zero.2 (hex h)
    rw [List.map_congr_left this]
    simp

/-- **A weight summed along all suppressed paths is at most twice its total.** -/
theorem sum_ints_le {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) (f : ℕ → ℕ) :
    ((ints G R).flatten.map f).sum ≤ 2 * ∑ v ∈ range n, f v := by
  rw [Finset.sum_list_map_count, Finset.mul_sum]
  have hsub : (ints G R).flatten.toFinset ⊆ range n := by
    intro u hu
    simp only [List.mem_toFinset, List.mem_flatten, ints, List.mem_map] at hu
    obtain ⟨_, ⟨h, -, rfl⟩, hu⟩ := hu
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hu
    exact mem_range.2 v.2
  refine (sum_le_sum fun u _ => ?_).trans (sum_le_sum_of_subset hsub)
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (count_ints_le hG u)

end Decompose

open Decompose

/-- The number of kernel arcs is at most the number of darts, and the lists of internal
vertices have total length at most `2 n`. -/
theorem arcs_length_le {es : List (Fin n × Fin n)} (hes : Input.IsEdgeList G es) :
    (arcs G (rows es)).length ≤ 2 * es.length ∧ (ints G (rows es)).flatten.length ≤ 2 * n := by
  refine ⟨?_, ?_⟩
  · rw [← ofs_rows es]
    exact length_arcsBelow_le (rows es) n
  · have := sum_ints_le (R := rows es) (Peel.isRowsOf_row_half hes) (fun _ => 1)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, sum_const,
      card_range] at this
    exact this

end GraphLinear.KernelMachine
