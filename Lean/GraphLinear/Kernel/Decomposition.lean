import GraphLinear.Kernel.Basic
import GraphLinear.HEGraph.SuppressPath

/-!
# The suppressed paths of the kernel

The internal vertices of the suppressed path of a kernel arc are distinct internal path vertices;
every internal path vertex lies on the suppressed path of exactly one kernel edge; and the darts of
`G[C]` outside the pure cycles are partitioned by the suppressed paths of the kernel arcs
(`kernel lem::decomposition`).
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The tail of a traversal of `G[C]` reaches the head of each of its arcs in `G[C]`. -/
theorem reachable_head_arcSeq (x : (coreGraph G).Dart) (k : ℕ) :
    (coreGraph G).Reachable x.fst ((coreHE G).head ((coreHE G).arcSeq x k)) := by
  induction k with
  | zero => exact x.adj.reachable
  | succ k ih =>
    refine ih.trans ?_
    have hadj := ((coreHE G).arcSeq x (k + 1)).adj
    have hv : ((coreHE G).arcSeq x (k + 1)).fst = (coreHE G).head ((coreHE G).arcSeq x k) :=
      (coreHE G).vtx_arcSeq_succ x k
    rw [hv] at hadj
    exact hadj.reachable

/-- A traversal of `G[C]` that never reaches a branch vertex starts on a pure cycle. -/
theorem isCycleVertex_of_not_reaches {d : (coreGraph G).Dart} (hr : ¬ (coreHE G).Reaches d) :
    IsCycleVertex G d.fst := by
  obtain ⟨hdeg, hcl⟩ := (coreHE G).closed_of_not_reaches hr
  have hwalk : ∀ u w (q : (coreGraph G).Walk u w),
      (∃ m, u = (coreHE G).vtx ((coreHE G).arcSeq d m)) →
        ∃ m, w = (coreHE G).vtx ((coreHE G).arcSeq d m) := by
    intro u w q
    induction q with
    | nil => exact id
    | @cons a b c hadj q ih =>
      rintro ⟨m, rfl⟩
      obtain ⟨m', hm'⟩ := hcl m (⟨(_, b), hadj⟩ : (coreGraph G).Dart) rfl
      exact ih ⟨m', hm'⟩
  refine ⟨d.adj.2.1, fun w ⟨q⟩ => ?_⟩
  obtain ⟨m, rfl⟩ := hwalk _ w q ⟨0, rfl⟩
  rw [← coreHE_degree]
  exact hdeg m

/-- The internal vertices of a suppressed path are distinct internal path vertices. -/
theorem interior_spec (h : KHalf G) :
    (interior G h).Nodup ∧ ∀ v ∈ interior G h, IsPathVertex G v := by
  obtain ⟨x, hx⟩ := h
  have hs := (coreHE G).suppressLen_spec ((coreHE G).reaches_of_kept hx)
  constructor
  · refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    rcases (coreHE G).head_arcSeq_eq_head hx hx hi hj hij.symm with ⟨-, e⟩ | ⟨e, -⟩
    · exact e.symm
    · exact absurd e.symm ((coreHE G).suppressOpp_ne hx)
  · intro v hv
    simp only [interior, suppressInterior, List.mem_map, List.mem_range] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    have hd : coreDeg G ((coreHE G).head ((coreHE G).arcSeq x i)) = 2 := by
      rw [← coreHE_degree]
      exact (coreHE G).degree_head_eq_two (hs.2 i hi)
    refine ⟨mem_core_of_coreDeg_ne_zero G (by omega), hd, fun hc => ?_⟩
    have h2 := hc.2 x.fst (reachable_head_arcSeq G x i).symm
    rw [← coreHE_degree] at h2
    exact hx.2 h2

/-- Every internal path vertex lies on the suppressed path of some kernel arc. -/
theorem exists_interior {v : V} (hv : IsPathVertex G v) : ∃ h : KHalf G, v ∈ interior G h := by
  obtain ⟨-, hv2, hnc⟩ := hv
  obtain ⟨w, hw⟩ := ((coreGraph G).degree_pos_iff_exists_adj v).mp
    (by rw [← coreDeg]; omega)
  let d : (coreGraph G).Dart := ⟨(v, w), hw⟩
  have hnk : ¬ (coreHE G).Kept ((coreHE G).vtx d) := fun hk =>
    hk.2 (by rw [coreHE_degree]; exact hv2)
  have hr : (coreHE G).Reaches d := by
    by_contra hr
    exact hnc (isCycleVertex_of_not_reaches G hr)
  obtain ⟨hk, hback, hlt⟩ := (coreHE G).suppressOpp_of_reaches hnk hr
  refine ⟨⟨_, hk⟩, ?_⟩
  simp only [interior, suppressInterior, List.mem_map, List.mem_range]
  refine ⟨_, hlt, ?_⟩
  rw [hback, head_opp]
  rfl

/-- An internal path vertex lies on the paths of at most one kernel edge: two kernel arcs whose
paths pass through it are equal or reverse to each other. -/
theorem interior_unique {v : V} {h h' : KHalf G} (hh : v ∈ interior G h)
    (hh' : v ∈ interior G h') : h' = h ∨ h' = (kernel G).opp h := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  simp only [interior, suppressInterior, List.mem_map, List.mem_range] at hh hh'
  obtain ⟨i, hi, rfl⟩ := hh
  obtain ⟨j, hj, hji⟩ := hh'
  rcases (coreHE G).head_arcSeq_eq_head hx hy hi hj hji with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Edge partition of `G[C]`: every dart of `G[C]` outside the pure cycles lies on the suppressed
path of exactly one kernel arc. -/
theorem existsUnique_pathDarts (d : (coreGraph G).Dart) (hd : ¬ IsCycleVertex G d.toProd.1) :
    ∃! h : KHalf G, d ∈ pathDarts G h := by
  have hmem : ∀ {x : (coreGraph G).Dart} {k : ℕ}, k ≤ (coreHE G).suppressLen x →
      (coreHE G).arcSeq x k ∈ (coreHE G).suppressArcs x := fun hk =>
    List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  have hex : ∃ h : KHalf G, d ∈ pathDarts G h := by
    by_cases hk : (coreHE G).Kept ((coreHE G).vtx d)
    · exact ⟨⟨d, hk⟩, hmem (Nat.zero_le _)⟩
    · have hve : (coreHE G).vtx ((coreHE G).other d) = (coreHE G).vtx d := (coreHE G).vtx_other d
      have hr : (coreHE G).Reaches ((coreHE G).other d) := by
        by_contra hr
        have hc := isCycleVertex_of_not_reaches G hr
        have hve' : ((coreHE G).other d).fst = d.fst := hve
        rw [hve'] at hc
        exact hd hc
      obtain ⟨hk', hback, hlt⟩ := (coreHE G).suppressOpp_of_reaches (by rwa [hve]) hr
      refine ⟨⟨_, hk'⟩, ?_⟩
      have hd' : (coreHE G).arcSeq ((coreHE G).suppressOpp ((coreHE G).other d))
          ((coreHE G).suppressLen ((coreHE G).other d) + 1) = d := by
        rw [arcSeq_succ, hback, opp_opp, other_other]
      have := hmem (x := (coreHE G).suppressOpp ((coreHE G).other d)) hlt
      rw [hd'] at this
      exact this
  obtain ⟨h, hh⟩ := hex
  refine ⟨h, hh, fun h' hh' => ?_⟩
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  simp only [pathDarts, suppressArcs, List.mem_map, List.mem_range] at hh hh'
  obtain ⟨i, hi, rfl⟩ := hh
  obtain ⟨j, hj, hji⟩ := hh'
  obtain ⟨rfl, -⟩ := (coreHE G).arcSeq_eq_arcSeq hy hx (by omega) (by omega) hji
  rfl

end GraphLinear.Kernel
