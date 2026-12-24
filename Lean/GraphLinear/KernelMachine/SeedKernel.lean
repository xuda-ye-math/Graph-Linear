import GraphLinear.Kernel.Naming
import GraphLinear.KernelMachine.Arcs
import GraphLinear.KernelMachine.SeedForestCode

/-!
# The forest of the unfoldings in the kernel

The model of the stage `seedNames` for the kernel `J` of a graph with rows `R` (`kmodel`): the
arcs leaving a vertex `v` are the indices `koff v, …, koff (v + 1) - 1` of the kernel arcs (the
kernel arcs are numbered by tail, `mem_out`), heads and opposite arcs are read from the tables of
the arcs, the mark of a vertex is `1` when it has a neighbour of degree one, and the depth is
`r = ℓ²`. At most `Δ` arcs leave a vertex (`length_out_le`), and the code `codeT` of the
unfolding at a kernel vertex is the type `ballCode` of `kernel def::seeds` (`codeT_ballCode`).
-/

namespace GraphLinear.KernelMachine.SeedKernel

open Finset Decomp HEGraph Kernel SeedForest Routines

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ)

/-! ### The blocks of the kernel arcs -/

/-- The kernel arcs with tail `u`, in the order of the row of `u`. -/
noncomputable def blk (u : ℕ) : List (KHalf G) := (R u).filterMap (arc? G u)

theorem koff_succ (v : ℕ) : koff G R (v + 1) = koff G R v + (blk G R v).length := by
  simp [koff, blk, List.range_succ]

theorem fst_of_mem_blk {u : ℕ} {h : KHalf G} (hh : h ∈ blk G R u) : h.1.fst.val = u := by
  obtain ⟨w, -, e⟩ := List.mem_filterMap.1 hh
  exact ((arc?_eq_some_iff G).1 e).1

theorem blk_eq_nil {u : ℕ} (hu : n ≤ u) : blk G R u = [] := by
  rw [blk, List.filterMap_eq_nil_iff]
  intro w _
  cases e : arc? G u w with
  | none => rfl
  | some h =>
    have := ((arc?_eq_some_iff G).1 e).1
    have := h.1.fst.2
    omega

theorem koff_mono : Monotone (koff G R) :=
  monotone_nat_of_le_succ fun v => by rw [koff_succ]; omega

theorem koff_le_length {v : ℕ} (hv : v ≤ n) : koff G R v ≤ (arcs G R).length := by
  have : koff G R n = (arcs G R).length := rfl
  rw [← this]
  exact koff_mono G R hv

/-- The element at a position of a concatenation of blocks lies in the block of its key. -/
theorem flatMap_key {α : Type*} {B : ℕ → List α} {key : α → ℕ}
    (hB : ∀ u, ∀ a ∈ B u, key a = u) : ∀ (m j : ℕ) (hj : j < ((List.range m).flatMap B).length),
      ((List.range (key ((List.range m).flatMap B)[j])).flatMap B).length ≤ j ∧
        j < ((List.range (key ((List.range m).flatMap B)[j] + 1)).flatMap B).length
  | 0, j, hj => by simp at hj
  | m + 1, j, hj => by
    have e : (List.range (m + 1)).flatMap B = (List.range m).flatMap B ++ B m := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hjm : j < ((List.range m).flatMap B).length
    · have := flatMap_key hB m j hjm
      simp only [e, List.getElem_append_left hjm]
      exact this
    · have hj' : j - ((List.range m).flatMap B).length < (B m).length := by
        rw [e, List.length_append] at hj
        omega
      have hk : key ((List.range (m + 1)).flatMap B)[j] = m := by
        simp only [e, List.getElem_append_right (Nat.le_of_not_lt hjm)]
        exact hB m _ (List.getElem_mem hj')
      rw [hk]
      exact ⟨by omega, hj⟩

theorem koff_le_of_lt {j : ℕ} (hj : j < (arcs G R).length) :
    koff G R (arcs G R)[j].1.fst.val ≤ j ∧ j < koff G R ((arcs G R)[j].1.fst.val + 1) :=
  flatMap_key (B := blk G R) (key := fun h => h.1.fst.val) (fun _ _ hh => fst_of_mem_blk G R hh)
    n j hj

/-- **The arcs leaving `v`**: the indices from `koff v` to `koff (v + 1) - 1` are the kernel
arcs with tail `v`. -/
theorem mem_out {v j : ℕ} :
    j ∈ List.range' (koff G R v) (koff G R (v + 1) - koff G R v) ↔
      ∃ hj : j < (arcs G R).length, (arcs G R)[j].1.fst.val = v := by
  rw [List.mem_range'_1]
  constructor
  · rintro ⟨h1, h2⟩
    have hv : v < n := by
      by_contra hv
      rw [koff_succ, blk_eq_nil G R (by omega)] at h2
      simp at h2
      omega
    have hjA : j < (arcs G R).length := by
      have := koff_le_length G R (v := v + 1) (by omega)
      omega
    refine ⟨hjA, ?_⟩
    obtain ⟨k1, k2⟩ := koff_le_of_lt G R hjA
    set u := (arcs G R)[j].1.fst.val
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := koff_mono G R (show u + 1 ≤ v by omega)
      omega
    · have := koff_mono G R (show v + 1 ≤ u by omega)
      omega
  · rintro ⟨hj, rfl⟩
    have := koff_le_of_lt G R hj
    omega

/-! ### The model -/

/-- **The model of the stage `seedNames`** for the kernel of `G` with rows `R` and the scale
`ℓ`. -/
noncomputable def kmodel (ℓ : ℕ) : Model where
  out v := List.range' (koff G R v) (koff G R (v + 1) - koff G R v)
  hd := anum G R fun h => vnum G ((kernel G).head h)
  op := anum G R fun h => arcIdx G R ((kernel G).opp h)
  mark v := if 0 < (List.ofFn fun u => leafCount G u)[v]?.getD 0 then 1 else 0
  r := seedRadius ℓ

variable {G R}

theorem getElem_arcIdx (hG : Peel.IsRowsOf G R) (h : KHalf G) :
    (arcs G R)[arcIdx G R h]'(arcIdx_lt G hG h) = h :=
  List.getElem_idxOf (arcIdx_lt G hG h)

theorem arcIdx_getElem (hG : Peel.IsRowsOf G R) {j : ℕ} (hj : j < (arcs G R).length) :
    arcIdx G R (arcs G R)[j] = j :=
  (arcs_spec G hG).1.idxOf_getElem j hj

theorem anum_arcIdx (hG : Peel.IsRowsOf G R) (f : KHalf G → ℕ) (h : KHalf G) :
    anum G R f (arcIdx G R h) = f h := by
  rw [anum, atab, List.getElem?_map, List.getElem?_eq_getElem (arcIdx_lt G hG h),
    getElem_arcIdx hG h]
  rfl

theorem arcIdx_inj (hG : Peel.IsRowsOf G R) {h h' : KHalf G} :
    arcIdx G R h = arcIdx G R h' ↔ h = h' := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  rw [← getElem_arcIdx hG h, ← getElem_arcIdx hG h']
  simp only [e]

theorem vnum_inj {x y : KVert G} : vnum G x = vnum G y ↔ x = y :=
  ⟨fun e => Subtype.ext (Fin.ext e), fun e => e ▸ rfl⟩

theorem vnum_vtx (h : KHalf G) : vnum G ((kernel G).vtx h) = h.1.fst.val := rfl

/-- At most `Δ` arcs leave a vertex. -/
theorem length_out_le (hG : Peel.IsRowsOf G R) (ℓ v : ℕ) :
    ((kmodel G R ℓ).out v).length ≤ kernelMaxDegree G := by
  change (List.range' _ _).length ≤ _
  rw [List.length_range', koff_succ, Nat.add_sub_cancel_left]
  by_cases hv : n ≤ v
  · rw [blk_eq_nil G R hv]
    simp
  cases hb : blk G R v with
  | nil => simp
  | cons h₀ t =>
    have hnd : (blk G R v).Nodup := by
      have := (arcs_spec G hG).1
      rw [arcs, List.nodup_flatMap] at this
      exact this.1 v (List.mem_range.2 (by omega))
    have hsub : (blk G R v).toFinset ⊆ univ.filter fun h => (kernel G).vtx h = (kernel G).vtx h₀ :=
      fun h hh => by
        have e1 := fst_of_mem_blk G R (List.mem_toFinset.1 hh)
        have e2 := fst_of_mem_blk G R (show h₀ ∈ blk G R v by rw [hb]; exact List.mem_cons_self ..)
        simp only [mem_filter, mem_univ, true_and]
        rw [← vnum_inj, vnum_vtx, vnum_vtx, e1, e2]
    rw [← hb, ← List.toFinset_card_of_nodup hnd]
    exact (card_le_card hsub).trans ((kernel G).degree_le_maxDegree _)

theorem mark_vnum (ℓ : ℕ) (x : KVert G) :
    (kmodel G R ℓ).mark (vnum G x) = (Kernel.mark G x).toNat := by
  have e : (List.ofFn fun u => leafCount G u)[vnum G x]?.getD 0 = leafCount G x.1 := by
    simp [vnum]
  change (if 0 < _ then 1 else 0) = _
  rw [e]
  unfold Kernel.mark markOf kLeafCount
  by_cases h : 0 < leafCount G x.1 <;> simp [h]

/-- The arcs with tail `v` that satisfy `P`, as the multiset of the indices of the kernel arcs
with tail `v` whose index satisfies `P`. -/
theorem map_arcIdx_filter (hG : Peel.IsRowsOf G R) (ℓ v : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun h : KHalf G => h.1.fst.val = v ∧ P (arcIdx G R h)).val.map (arcIdx G R) =
      (((kmodel G R ℓ).out v).filter fun j => decide (P j) : List ℕ) := by
  refine (Multiset.Nodup.ext ((nodup _).map fun a b e => (arcIdx_inj hG).1 e)
    (Multiset.coe_nodup.2 (List.Nodup.filter _ (List.nodup_range' ..)))).2 fun j => ?_
  simp only [Multiset.mem_map, mem_val, mem_filter, mem_univ, true_and, Multiset.mem_coe,
    List.mem_filter, decide_eq_true_eq]
  rw [mem_out]
  constructor
  · rintro ⟨h, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨arcIdx_lt G hG h, by rw [getElem_arcIdx hG h]; exact h1⟩, h2⟩
  · rintro ⟨⟨hj, h1⟩, h2⟩
    refine ⟨(arcs G R)[j], ⟨h1, ?_⟩, arcIdx_getElem hG hj⟩
    rw [arcIdx_getElem hG hj]
    exact h2

/-- The code of the unfolding below an arc is the code `arcNodeCode` of the kernel. -/
theorem codeT_arc (hG : Peel.IsRowsOf G R) (ℓ : ℕ) : ∀ (k : ℕ) (h : KHalf G),
    (kmodel G R ℓ).codeT k ((kmodel G R ℓ).hd (arcIdx G R h))
        ((kmodel G R ℓ).op (arcIdx G R h) + 1) =
      (kernel G).arcNodeCode (fun y => (Kernel.mark G y).toNat) k h
  | 0, h => by
    change Forest.node ((kmodel G R ℓ).mark (anum G R _ (arcIdx G R h))) 0 = _
    rw [anum_arcIdx hG, mark_vnum]
    rfl
  | k + 1, h => by
    rw [Model.codeT, HEGraph.arcNodeCode]
    change Forest.node ((kmodel G R ℓ).mark (anum G R _ (arcIdx G R h))) _ = _
    rw [anum_arcIdx hG, mark_vnum]
    congr 1
    have hf : (univ.filter fun k' : KHalf G => (kernel G).vtx k' = (kernel G).head h ∧
        k' ≠ (kernel G).opp h) = univ.filter fun k' : KHalf G =>
          k'.1.fst.val = (kmodel G R ℓ).hd (arcIdx G R h) ∧
            arcIdx G R k' + 1 ≠ (kmodel G R ℓ).op (arcIdx G R h) + 1 := by
      refine filter_congr fun k' _ => ?_
      change _ ↔ k'.1.fst.val = anum G R _ (arcIdx G R h) ∧
        arcIdx G R k' + 1 ≠ anum G R _ (arcIdx G R h) + 1
      rw [anum_arcIdx hG, anum_arcIdx hG, ← vnum_inj, vnum_vtx, Ne, Ne,
        Nat.add_right_cancel_iff, arcIdx_inj hG]
    rw [hf, Multiset.map_congr rfl fun k' _ => (codeT_arc hG ℓ k k').symm,
      ← Multiset.map_coe, ← map_arcIdx_filter hG ℓ ((kmodel G R ℓ).hd (arcIdx G R h))
        (fun j => j + 1 ≠ (kmodel G R ℓ).op (arcIdx G R h) + 1), Multiset.map_map]
    rfl

/-- The code of the unfolding at a kernel vertex is the code `nodeCode` of the kernel. -/
theorem codeT_vert (hG : Peel.IsRowsOf G R) (ℓ k : ℕ) (x : KVert G) :
    (kmodel G R ℓ).codeT k (vnum G x) 0 =
      (kernel G).nodeCode (fun y => (Kernel.mark G y).toNat) k x := by
  cases k with
  | zero =>
    rw [Model.codeT, HEGraph.nodeCode, mark_vnum]
  | succ k =>
    rw [Model.codeT, HEGraph.nodeCode, mark_vnum]
    congr 1
    have hf : (univ.filter fun h : KHalf G => (kernel G).vtx h = x) = univ.filter
        fun h : KHalf G => h.1.fst.val = vnum G x ∧ arcIdx G R h + 1 ≠ 0 := by
      refine filter_congr fun h _ => ?_
      rw [← vnum_inj, vnum_vtx]
      omega
    rw [hf, Multiset.map_congr rfl fun h _ => (codeT_arc hG ℓ k h).symm,
      ← Multiset.map_coe, ← map_arcIdx_filter hG ℓ (vnum G x) (fun j => j + 1 ≠ 0),
      Multiset.map_map]
    rfl

/-- **The code of the unfolding of depth `r` at a kernel vertex is its type**
(`kernel def::seeds`). -/
theorem codeT_ballCode (hG : Peel.IsRowsOf G R) (ℓ : ℕ) (x : KVert G) :
    (kmodel G R ℓ).codeT (kmodel G R ℓ).r (vnum G x) 0 = ballCode G ℓ x :=
  codeT_vert hG ℓ _ x

end GraphLinear.KernelMachine.SeedKernel
