import GraphLinear.KernelMachine.Arcs
import GraphLinear.KernelMachine.BallWalks
import GraphLinear.KernelMachine.Functional

/-!
# The kernel procedure on the machine: the search of the balls decides the tree balls

The numeric layers `layer` of the stage `balls` are the nonbacktracking walks by layers
(`BallWalks.walks`) read through a numbering of the vertices and of the arcs
(`BallWalks.layer_eq`), so the test `treeBall` decides the tree balls
(`BallWalks.treeBall_iff_isTreeBall`). For the kernel, numbered by `vnum` and `arcIdx`, the
incidence list `kout v` of a vertex lists its arcs in the order of the arcs and is the interval
of the arc indices from `koff v` to `koff (v + 1)` (`kout_eq_range'`); it has at most `Δ`
entries, so the layer of depth `i` has at most `Δ ^ (i + 1)` arcs (`layer_length_le`).
-/

namespace GraphLinear.KernelMachine

open Finset Decomp HEGraph Kernel Routines

namespace BallWalks

/-! ### Numbered layers -/

section Numbered

variable {V H : Type*} {X : HEGraph V H} [DecidableEq H] {outL : V → List H} {x : V}
  {num : V → ℕ} {idx : H → ℕ} {out : ℕ → List ℕ} {hd op : ℕ → ℕ}

/-- The number of the last arc of a walk. -/
def lastIdx (idx : H → ℕ) (p : List H) : ℕ :=
  match p.getLast? with
  | none => 0
  | some e => idx e

omit [DecidableEq H] in
theorem lastIdx_concat {p : List H} {e : H} : lastIdx idx (p ++ [e]) = idx e := by
  simp [lastIdx]

variable (hL : ∀ v, (outL v).Nodup ∧ ∀ e, e ∈ outL v ↔ X.vtx e = v)
  (hidx : Function.Injective idx) (hout : ∀ v, out (num v) = (outL v).map idx)
  (hhd : ∀ e, hd (idx e) = num (X.head e)) (hop : ∀ e, op (idx e) = idx (X.opp e))
include hL hidx hout hhd hop

/-- **The numeric layers are the numbered walks**: the layer of depth `i` lists the numbers of
the last arcs of the nonbacktracking walks of length `i + 1`. -/
theorem layer_eq : ∀ i, layer out hd op (num x) i = (walks X outL x i).map (lastIdx idx)
  | 0 => by simp [layer, walks, hout, lastIdx, Function.comp_def]
  | i + 1 => by
    rw [layer, layer_eq i, walks, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun p hp => ?_
    obtain ⟨hl, -, -⟩ := (mem_walks hL).1 hp
    rcases p.eq_nil_or_concat with rfl | ⟨q, e, rfl⟩
    · simp at hl
    · rw [List.concat_eq_append] at hp ⊢
      simp only [lastIdx_concat, hhd, hop, hout, ext, List.getLast?_concat,
        List.map_map, List.filter_map]
      simp only [Function.comp_def, lastIdx_concat]
      congr 1
      exact List.filter_congr fun e' _ => by simp [hidx.ne_iff]

omit hidx hout hop in
theorem map_hd_layer (i : ℕ) (hlay : layer out hd op (num x) i =
    (walks X outL x i).map (lastIdx idx)) :
    (layer out hd op (num x) i).map hd = (walks X outL x i).map fun p => num (endOf X x p) := by
  rw [hlay, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨hl, -, -⟩ := (mem_walks hL).1 hp
  rcases p.eq_nil_or_concat with rfl | ⟨q, e, rfl⟩
  · simp at hl
  · simp [lastIdx_concat, endOf_concat, hhd]

variable [DecidableEq V] [Fintype H]

/-- **The test of the balls decides the tree balls**, for injective numberings. -/
theorem treeBall_iff_isTreeBall (hnum : Function.Injective num) (d : ℕ) :
    treeBall out hd op (num x) d = true ↔ X.IsTreeBall x d := by
  have hE : (num x :: (List.range d).flatMap fun i => (layer out hd op (num x) i).map hd) =
      (ends X outL x d).map num := by
    rw [ends, walksLE, List.map_cons, List.map_cons, List.map_flatMap, List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun i _ => ?_
    rw [map_hd_layer hL hhd i (layer_eq hL hidx hout hhd hop i), List.map_map]
    rfl
  rw [← isTreeBall_iff_walks hL, treeBall, hE, Bool.and_eq_true, decide_eq_true_eq,
    List.nodup_map_iff hnum, List.all_eq_true]
  refine and_congr Iff.rfl ⟨fun h p hp => ?_, fun h j hj => ?_⟩
  · have := h (lastIdx idx p) (by rw [layer_eq hL hidx hout hhd hop]; exact List.mem_map_of_mem hp)
    obtain ⟨hl, -, -⟩ := (mem_walks hL).1 hp
    rcases p.eq_nil_or_concat with rfl | ⟨q, e, rfl⟩
    · simp at hl
    · rw [List.concat_eq_append, lastIdx_concat, hhd] at this
      rw [List.concat_eq_append, endOf_concat]
      simpa [List.mem_map_of_injective hnum] using this
  · rw [layer_eq hL hidx hout hhd hop, List.mem_map] at hj
    obtain ⟨p, hp, rfl⟩ := hj
    obtain ⟨hl, -, -⟩ := (mem_walks hL).1 hp
    rcases p.eq_nil_or_concat with rfl | ⟨q, e, rfl⟩
    · simp at hl
    · have := h _ hp
      rw [List.concat_eq_append, endOf_concat] at this
      rw [List.concat_eq_append, lastIdx_concat, hhd]
      simpa [List.mem_map_of_injective hnum] using this

end Numbered

/-- The layers of depth `i` have at most `D ^ (i + 1)` entries when every incidence list has at
most `D` entries. -/
theorem length_layer_le {out : ℕ → List ℕ} {hd op : ℕ → ℕ} {D : ℕ}
    (h : ∀ v, (out v).length ≤ D) (x : ℕ) : ∀ i, (layer out hd op x i).length ≤ D ^ (i + 1)
  | 0 => by simpa [layer] using h x
  | i + 1 => by
    have key : ∀ L : List ℕ, (L.flatMap fun j => (out (hd j)).filter (· ≠ op j)).length ≤
        L.length * D := by
      intro L
      induction L with
      | nil => simp
      | cons j L ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have := (List.length_filter_le (· ≠ op j) (out (hd j))).trans (h (hd j))
        omega
    rw [layer, pow_succ]
    exact (key _).trans (Nat.mul_le_mul_right D (length_layer_le h x i))

/-- The positions of the entries of a list without repetitions that satisfy a test are their
indices. -/
theorem filter_range_eq_map_idxOf {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.Nodup → ∀ (p : α → Bool) (g : ℕ → Bool),
      (∀ j (h : j < l.length), g j = p l[j]) →
      (List.range l.length).filter g = (l.filter p).map fun a => l.idxOf a
  | [], _, _, _, _ => by simp
  | a :: l, hnd, p, g, hg => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hnd
    have ih : (List.range l.length).filter (g ∘ Nat.succ) = (l.filter p).map fun a => l.idxOf a :=
      filter_range_eq_map_idxOf l hl p (g ∘ Nat.succ) fun j h => by
        rw [Function.comp_apply, hg (j + 1) (by simp; omega)]
        rfl
    have hm : ((l.filter p).map fun b => (a :: l).idxOf b) =
        ((l.filter p).map fun b => l.idxOf b).map (· + 1) := by
      rw [List.map_map]
      refine List.map_congr_left fun b hb => ?_
      have hba : b ≠ a := fun h => ha (h ▸ (List.mem_filter.1 hb).1)
      simp [hba.symm]
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, ih,
      hg 0 (by simp)]
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte, List.filter_cons, List.map_cons, List.idxOf_cons_self,
        List.getElem_cons_zero, hm]
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.getElem_cons_zero,
        hm]

end BallWalks

/-! ### The kernel incidence lists -/

namespace BallLink

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] {R : ℕ → List ℕ}

theorem anum_of_lt {f : KHalf G → ℕ} {j : ℕ} (hj : j < (arcs G R).length) :
    anum G R f j = f (arcs G R)[j] := by
  simp [anum, atab, hj]

theorem vnum_injective : Function.Injective (vnum G) := fun _ _ h => Subtype.ext (Fin.ext h)

variable {G} (hG : Peel.IsRowsOf G R)
include hG

/-- The kernel incidence list of `v` lists the indices of the arcs with tail `v`, in order. -/
theorem kout_eq_map (v : ℕ) :
    kout G R v = ((arcs G R).filter fun h => decide (h.1.fst.val = v)).map (arcIdx G R) := by
  unfold kout arcIdx
  exact BallWalks.filter_range_eq_map_idxOf _ (arcs_spec G hG).1 _ _ fun j hj => by
    simp [anum_of_lt G hj]

omit hG in
/-- The arcs of a kernel vertex, in the order of the arcs. -/
noncomputable def koutL (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) (x : KVert G) :
    List (KHalf G) :=
  (arcs G R).filter fun h => decide (h.1.fst.val = vnum G x)

theorem koutL_spec (x : KVert G) :
    (koutL G R x).Nodup ∧ ∀ e, e ∈ koutL G R x ↔ (kernel G).vtx e = x := by
  refine ⟨(arcs_spec G hG).1.filter _, fun e => ?_⟩
  simp only [koutL, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨-, h⟩
    exact Subtype.ext (Fin.ext h)
  · intro h
    exact ⟨(arcs_spec G hG).2 e, by rw [← h]; rfl⟩

theorem arcIdx_injective : Function.Injective (arcIdx G R) := fun h h' e => by
  have h1 := List.getElem?_idxOf ((arcs_spec G hG).2 h)
  have h2 := List.getElem?_idxOf ((arcs_spec G hG).2 h')
  unfold arcIdx at e
  rw [e] at h1
  exact Option.some.inj (h1.symm.trans h2)

theorem anum_arcIdx (f : KHalf G → ℕ) (h : KHalf G) : anum G R f (arcIdx G R h) = f h := by
  rw [anum_of_lt G (arcIdx_lt G hG h)]
  congr 1
  exact List.getElem_idxOf _

/-- The incidence list of a kernel vertex has its degree as length. -/
theorem length_koutL (x : KVert G) : (koutL G R x).length = (kernel G).degree x := by
  rw [← List.toFinset_card_of_nodup (koutL_spec hG x).1, degree]
  congr 1
  ext e
  simp [(koutL_spec hG x).2 e]

/-- The incidence lists have at most `Δ` entries. -/
theorem length_kout_le (v : ℕ) : (kout G R v).length ≤ kernelMaxDegree G := by
  rw [kout_eq_map hG, List.length_map]
  by_cases h : ∃ e ∈ arcs G R, e.1.fst.val = v
  · obtain ⟨e, -, rfl⟩ := h
    have := length_koutL hG ((kernel G).vtx e)
    rw [koutL] at this
    rw [show e.1.fst.val = vnum G ((kernel G).vtx e) from rfl, this]
    exact degree_le_maxDegree _ _
  · push Not at h
    rw [List.filter_eq_nil_iff.2 fun e he => by simpa using h e he]
    exact Nat.zero_le _

omit hG in
/-- The arcs listed for the row of `u` have tail `u`. -/
theorem tail_of_mem_block {u : ℕ} {h : KHalf G} (hh : h ∈ (R u).filterMap (arc? G u)) :
    h.1.fst.val = u := by
  obtain ⟨w, -, e⟩ := List.mem_filterMap.1 hh
  exact ((arc?_eq_some_iff G).1 e).1

omit hG in
theorem koff_succ (v : ℕ) :
    koff G R (v + 1) = koff G R v + ((R v).filterMap (arc? G v)).length := by
  simp [koff, List.range_succ, List.flatMap_append]

omit hG in
/-- The arcs with tail `v` are found from the index `koff v` to the index `koff (v + 1)`. -/
theorem exists_getElem?_arcs_iff {v : ℕ} (hv : v < n) (j : ℕ) :
    (∃ h, (arcs G R)[j]? = some h ∧ h.1.fst.val = v) ↔
      koff G R v ≤ j ∧ j < koff G R (v + 1) := by
  have hn : List.range n = List.range v ++ [v] ++ (List.range (n - (v + 1))).map (v + 1 + ·) := by
    rw [← List.range_succ, ← List.range_add]
    congr 1
    omega
  rw [koff_succ]
  set B : ℕ → List (KHalf G) := fun u => (R u).filterMap (arc? G u) with hB
  have hdec : arcs G R = (List.range v).flatMap B ++
      (B v ++ ((List.range (n - (v + 1))).map (v + 1 + ·)).flatMap B) := by
    unfold arcs
    rw [hn, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  have hk : koff G R v = ((List.range v).flatMap B).length := rfl
  have hBv : (B v).length = ((R v).filterMap (arc? G v)).length := rfl
  rw [hk, hdec]
  set A₀ := (List.range v).flatMap B
  set C := ((List.range (n - (v + 1))).map (v + 1 + ·)).flatMap B
  have hA₀ : ∀ h ∈ A₀, h.1.fst.val < v := fun h hh => by
    obtain ⟨u, hu, hh⟩ := List.mem_flatMap.1 hh
    rw [tail_of_mem_block hh]
    exact List.mem_range.1 hu
  have hC : ∀ h ∈ C, v < h.1.fst.val := fun h hh => by
    obtain ⟨u, hu, hh⟩ := List.mem_flatMap.1 hh
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hu
    rw [tail_of_mem_block hh]
    omega
  constructor
  · rintro ⟨h, hj, hv'⟩
    by_cases h1 : j < A₀.length
    · rw [List.getElem?_append_left h1] at hj
      have := hA₀ h (List.mem_of_getElem? hj)
      omega
    · rw [List.getElem?_append_right (by omega)] at hj
      by_cases h2 : j - A₀.length < (B v).length
      · exact ⟨by omega, by omega⟩
      · rw [List.getElem?_append_right (by omega)] at hj
        have := hC h (List.mem_of_getElem? hj)
        omega
  · rintro ⟨h1, h2⟩
    rw [List.getElem?_append_right h1, List.getElem?_append_left (by omega)]
    refine ⟨(B v)[j - A₀.length]'(by omega), by simp, tail_of_mem_block (List.getElem_mem _)⟩

omit hG in
/-- **The kernel incidence list of a vertex is an interval of arc indices**, from `koff v` to
`koff (v + 1)`. -/
theorem kout_eq_range' {v : ℕ} (hv : v < n) :
    kout G R v = List.range' (koff G R v) (koff G R (v + 1) - koff G R v) := by
  have hle : koff G R v ≤ koff G R (v + 1) := by rw [koff_succ]; omega
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 => le_antisymm h1 h2)
    (((List.pairwise_lt_range (n := (arcs G R).length)).imp le_of_lt).filter _)
    ((List.pairwise_lt_range' (s := koff G R v)).imp le_of_lt) ?_
  refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) List.nodup_range').2
    fun j => ?_
  rw [List.mem_range'_1, show koff G R v + (koff G R (v + 1) - koff G R v) = koff G R (v + 1)
    by omega, ← exists_getElem?_arcs_iff hv]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hj, he⟩
    exact ⟨_, List.getElem?_eq_getElem hj, by rw [anum_of_lt G hj] at he; exact he⟩
  · rintro ⟨h, hj, he⟩
    have hlt : j < (arcs G R).length := (List.getElem?_eq_some_iff.1 hj).1
    refine ⟨hlt, ?_⟩
    rw [anum_of_lt G hlt, (List.getElem?_eq_some_iff.1 hj).2, he]

end BallLink

open BallLink

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- **The search decides the tree balls.** -/
theorem treeBall_iff {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) (x : KVert G) (d : ℕ) :
    treeBall (kout G R) (anum G R fun h => vnum G ((kernel G).head h))
      (anum G R fun h => arcIdx G R ((kernel G).opp h)) (vnum G x) d = true ↔
        (kernel G).IsTreeBall x d := by
  classical
  exact BallWalks.treeBall_iff_isTreeBall (koutL_spec hG) (arcIdx_injective hG)
    (fun v => kout_eq_map hG _) (fun e => anum_arcIdx hG _ e) (fun e => anum_arcIdx hG _ e)
    (vnum_injective G) d

/-- The number of arcs at depth `i` of an unfolding is at most `Δ ^ (i + 1)`; with the first
test this bounds the work of the searches of all candidates by a multiple of `n`. -/
theorem layer_length_le {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) (x : KVert G) (i : ℕ) :
    (layer (kout G R) (anum G R fun h => vnum G ((kernel G).head h))
      (anum G R fun h => arcIdx G R ((kernel G).opp h)) (vnum G x) i).length ≤
        (kernelMaxDegree G) ^ (i + 1) :=
  BallWalks.length_layer_le (length_kout_le hG) _ i

end GraphLinear.KernelMachine
