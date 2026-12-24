import GraphLinear.KernelMachine.FreeData

/-!
# The roots, the partners and the lead centres of the free trees

The graph `freeGraph G` of the free trees is a forest (`freeGraph_isAcyclic`). When the forest of
the parents computed from the rounds is the rooted forest of `freeMG G` (every free tree rooted at
its centres, the other vertices isolated roots), the parent table vanishes exactly at the
per-component centres (`fPar_eq_zero_iff`). The partner of a free centre is then the other centre
of its tree plus one, or `0` when the tree has one centre (`freePt_spec`); every free tree has
exactly one lead centre (`exists_freeLead`, `eq_of_freeLead`); and the centres listed for a lead
centre by `freeBlk` are the centres of its tree (`mem_freeBlk_iff`).
-/

namespace GraphLinear.KernelMachine

open Finset Decomp Kernel Routines Forest

namespace FreeRoots

/-- A fold that records the last element with a property, plus one, records one when some
element has the property. -/
theorem foldl_of_exists {P : ℕ → Prop} [DecidablePred P] :
    ∀ {R : List ℕ} (p : ℕ), (∃ u ∈ R, P u) →
      ∃ u ∈ R, P u ∧ R.foldl (fun q u => if P u then u + 1 else q) p = u + 1
  | [], _, ⟨_, hu, _⟩ => absurd hu (List.not_mem_nil)
  | x :: R, p, h => by
    simp only [List.foldl_cons, List.mem_cons]
    by_cases hR : ∃ u ∈ R, P u
    · obtain ⟨u, hu, hP, he⟩ := foldl_of_exists (if P x then x + 1 else p) hR
      exact ⟨u, Or.inr hu, hP, he⟩
    · have hx : P x := by
        obtain ⟨u, hu, hP⟩ := h
        rcases List.mem_cons.1 hu with rfl | hu
        · exact hP
        · exact absurd ⟨u, hu, hP⟩ hR
      simp only [hx, ↓reduceIte]
      rcases FreeData.foldl_last (R := R) (P := P) (x + 1) with he | ⟨u, hu, hP, -⟩
      · exact ⟨x, Or.inl rfl, hx, he⟩
      · exact absurd ⟨u, hu, hP⟩ hR

/-- A fold that records the last element with a property keeps its start when no element has
the property. -/
theorem foldl_of_forall_not {P : ℕ → Prop} [DecidablePred P] {R : List ℕ} (h : ∀ u ∈ R, ¬ P u)
    (p : ℕ) : R.foldl (fun q u => if P u then u + 1 else q) p = p := by
  rcases FreeData.foldl_last (R := R) (P := P) p with he | ⟨u, hu, hP, -⟩
  · exact he
  · exact absurd hP (h u hu)

end FreeRoots

open FreeRoots

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-! ### The graph of the free trees -/

section Graph

theorem isFreeVertex_of_freeGraph_adj {a b : Fin n} (h : (freeGraph G).Adj a b) :
    IsFreeVertex G a ∧ IsFreeVertex G b :=
  ⟨h.2, isFreeVertex_of_adj h.2 h.1⟩

theorem freeGraph_adj_iff {a b : Fin n} (ha : IsFreeVertex G a) :
    (freeGraph G).Adj a b ↔ G.Adj a b :=
  ⟨And.left, fun h => ⟨h, ha⟩⟩

/-- The graph of the free trees is a forest: its edges lie outside the core. -/
theorem freeGraph_isAcyclic : (freeGraph G).IsAcyclic :=
  (extGraph_isAcyclic G).anti fun a b (h : (freeGraph G).Adj a b) =>
    show (extGraph G).Adj a b from ⟨h.1, h.2.1, (isFreeVertex_of_adj h.2 h.1).1⟩

/-- The vertices joined to a free vertex in the graph of the free trees are free. -/
theorem isFreeVertex_of_reachable {a b : Fin n} (h : (freeGraph G).Reachable a b)
    (ha : IsFreeVertex G a) : IsFreeVertex G b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | cons hab _ ih => exact ih (isFreeVertex_of_freeGraph_adj hab).2

/-- The vertices joined to another vertex in the graph of the free trees are free. -/
theorem isFreeVertex_of_reachable_ne {a b : Fin n} (h : (freeGraph G).Reachable a b)
    (hne : a ≠ b) : IsFreeVertex G a := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl hne
  | cons hab _ => exact hab.2

end Graph

/-! ### Roots, partners and leads -/

section Roots

variable (hR : Peel.IsRowsOf G R)
  (hF : fForest n R (ext0 (kind G)) = rootedForest (freeMG G))
include hR hF

/-- The parent table vanishes exactly at the per-component centres of the free trees. -/
theorem fPar_eq_zero_iff (v : Fin n) :
    fPar n R (ext0 (kind G)) v = 0 ↔ v ∈ forestCentre (freeGraph G) := by
  have hlt : fPar n R (ext0 (kind G)) v < n + 1 := freePar_lt hR.symRows.lt _ v.2
  have hroots : (rootedForest (freeMG G)).roots = forestCentre (freeGraph G) :=
    (rootedForest_spec (X := freeMG G) freeGraph_isAcyclic).2
  rw [← hroots, RForest.mem_roots, ← hF]
  change _ ↔ (if h : 0 < fPar n R (ext0 (kind G)) v ∧ fPar n R (ext0 (kind G)) v - 1 < n then
    some (⟨_, h.2⟩ : Fin n) else none) = none
  rw [dite_eq_right_iff]
  constructor
  · intro h0 h
    omega
  · intro h
    by_contra h0
    exact absurd (h ⟨by omega, by omega⟩) (by simp)

/-- **The partner of a free centre**: `0` when its tree has one centre, the other centre plus one
otherwise. -/
theorem freePt_spec {v : Fin n} (hv : IsFreeVertex G v) (hc : v ∈ forestCentre (freeGraph G)) :
    (freePt R (ext0 (kind G)) (fPar n R (ext0 (kind G))) v = 0 ∧
        centresOf (freeGraph G) v = {v}) ∨
      ∃ w : Fin n, w ≠ v ∧ freePt R (ext0 (kind G)) (fPar n R (ext0 (kind G))) v = w.val + 1 ∧
        centresOf (freeGraph G) v = {v, w} := by
  set par := fPar n R (ext0 (kind G))
  have hpt : freePt R (ext0 (kind G)) par v =
      (R v).foldl (fun p u => if par u = 0 then u + 1 else p) 0 := by
    have h1 : ext0 (kind G) v = 1 := (ext0_kind_eq_one_iff v.2).2 hv
    have h2 : par v = 0 := (fPar_eq_zero_iff hR hF v).2 hc
    simp [freePt, h1, h2]
  -- the entries of the row with parent `0` are the other centres of the tree
  have hrow : ∀ u ∈ R v, par u = 0 ↔ ∃ hu : u < n, (⟨u, hu⟩ : Fin n) ∈ centresOf (freeGraph G) v
      ∧ (⟨u, hu⟩ : Fin n) ≠ v := by
    intro u hu
    obtain ⟨hu', hadj⟩ := ((hR v).2 u).1 hu
    have hadj' : (freeGraph G).Adj v ⟨u, hu'⟩ := (freeGraph_adj_iff hv).2 hadj
    rw [show par u = par (⟨u, hu'⟩ : Fin n) from rfl, fPar_eq_zero_iff hR hF]
    exact ⟨fun h => ⟨hu', mem_centresOf.2 ⟨h, hadj'.reachable⟩, hadj'.ne.symm⟩,
      fun ⟨_, h, _⟩ => (mem_centresOf.1 h).1⟩
  have hvc : v ∈ centresOf (freeGraph G) v := mem_centresOf.2 ⟨hc, .refl v⟩
  rcases centresOf_card (freeGraph_isAcyclic (G := G)) v with h1 | ⟨h2, hadj⟩
  · obtain ⟨c, hcv⟩ := card_eq_one.1 h1
    rw [hcv, mem_singleton] at hvc
    subst hvc
    refine Or.inl ⟨?_, hcv⟩
    rw [hpt]
    refine foldl_of_forall_not (fun u hu hP => ?_) 0
    obtain ⟨hu', hm, hne⟩ := (hrow u hu).1 hP
    rw [hcv, mem_singleton] at hm
    exact hne hm
  · obtain ⟨w, hw, hwv⟩ : ∃ w ∈ centresOf (freeGraph G) v, w ≠ v := by
      by_contra hn
      push Not at hn
      have : centresOf (freeGraph G) v ⊆ {v} := fun x hx => mem_singleton.2 (hn x hx)
      have := card_le_card this
      simp at this
      omega
    have hset : centresOf (freeGraph G) v = {v, w} := by
      symm
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · rcases mem_insert.1 hx with rfl | hx
        · exact hvc
        · rw [mem_singleton.1 hx]; exact hw
      · rw [h2, card_pair hwv.symm]
    have hwr : w.val ∈ R v := ((hR v).2 w).2 ⟨w.2, (hadj v hvc w hw hwv.symm).1⟩
    obtain ⟨u, hu, hP, he⟩ := foldl_of_exists (P := fun u => par u = 0) (R := R v) 0
      ⟨w, hwr, (hrow w hwr).2 ⟨w.2, hw, hwv⟩⟩
    obtain ⟨hu', hm, hne⟩ := (hrow u hu).1 hP
    rw [hset, mem_insert, mem_singleton] at hm
    have huw : (⟨u, hu'⟩ : Fin n) = w := hm.resolve_left hne
    refine Or.inr ⟨w, hwv, ?_, hset⟩
    rw [hpt, he, ← huw]

/-- The lead centres: free centres without partner, or of smaller rank (ties by number) than
their partner. -/
theorem freeLead_iff {rk : ℕ → ℕ} (v : Fin n) :
    freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) rk v = true ↔
      IsFreeVertex G v ∧ v ∈ forestCentre (freeGraph G) ∧
        (freePt R (ext0 (kind G)) (fPar n R (ext0 (kind G))) v = 0 ∨
          rk v < rk (freePt R (ext0 (kind G)) (fPar n R (ext0 (kind G))) v - 1) ∨
          (rk v = rk (freePt R (ext0 (kind G)) (fPar n R (ext0 (kind G))) v - 1) ∧
            v.val < freePt R (ext0 (kind G)) (fPar n R (ext0 (kind G))) v - 1)) := by
  rw [freeLead, decide_eq_true_iff, ext0_kind_eq_one_iff v.2, fPar_eq_zero_iff hR hF]

/-- **Every free tree has at most one lead centre.** -/
theorem eq_of_freeLead {rk : ℕ → ℕ} {l l' : Fin n}
    (hl : freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) rk l = true)
    (hl' : freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) rk l' = true)
    (hr : (freeGraph G).Reachable l l') : l = l' := by
  rw [freeLead_iff hR hF] at hl hl'
  have hm : l' ∈ centresOf (freeGraph G) l := mem_centresOf.2 ⟨hl'.2.1, hr⟩
  have hm' : l ∈ centresOf (freeGraph G) l' := mem_centresOf.2 ⟨hl.2.1, hr.symm⟩
  by_contra hne
  rcases freePt_spec hR hF hl.1 hl.2.1 with ⟨-, h1⟩ | ⟨w, hwl, hpw, h2⟩
  · rw [h1, mem_singleton] at hm
    exact hne hm.symm
  rcases freePt_spec hR hF hl'.1 hl'.2.1 with ⟨-, h1'⟩ | ⟨w', hwl', hpw', h2'⟩
  · rw [h1', mem_singleton] at hm'
    exact hne hm'
  rw [h2, mem_insert, mem_singleton] at hm
  rw [h2', mem_insert, mem_singleton] at hm'
  have e1 : l' = w := hm.resolve_left (Ne.symm hne)
  have e2 : l = w' := hm'.resolve_left hne
  rw [hpw, ← e1, Nat.add_sub_cancel] at hl
  rw [hpw', ← e2, Nat.add_sub_cancel] at hl'
  have hlv : l.val ≠ l'.val := fun h => hne (Fin.ext h)
  obtain ⟨-, -, h | h | h⟩ := hl <;> obtain ⟨-, -, h' | h' | h'⟩ := hl' <;> omega

/-- **Every free tree has a lead centre.** -/
theorem exists_freeLead (rk : ℕ → ℕ) {c : Fin n} (hv : IsFreeVertex G c)
    (hc : c ∈ forestCentre (freeGraph G)) :
    ∃ l : Fin n, freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) rk l = true ∧
      c ∈ centresOf (freeGraph G) l := by
  have hcc : c ∈ centresOf (freeGraph G) c := mem_centresOf.2 ⟨hc, .refl c⟩
  rcases freePt_spec hR hF hv hc with ⟨h0, -⟩ | ⟨w, hwc, hpw, h2⟩
  · exact ⟨c, (freeLead_iff hR hF c).2 ⟨hv, hc, Or.inl h0⟩, hcc⟩
  have hw : w ∈ centresOf (freeGraph G) c := by rw [h2]; simp
  have hwr := (mem_centresOf.1 hw).2
  have hwf : IsFreeVertex G w := isFreeVertex_of_reachable hwr hv
  rcases freePt_spec hR hF hwf (mem_centresOf.1 hw).1 with ⟨-, h1⟩ | ⟨w', hw'w, hpw', h2'⟩
  · rw [centresOf_eq_of_reachable hwr, h1] at hcc
    exact absurd (mem_singleton.1 hcc) hwc.symm
  have hw' : w' = c := by
    have : c ∈ centresOf (freeGraph G) w := by rw [centresOf_eq_of_reachable hwr.symm]; exact hcc
    rw [h2', mem_insert, mem_singleton] at this
    exact (this.resolve_left hwc.symm).symm
  rw [hw'] at hpw'
  have hval : c.val ≠ w.val := fun h => hwc (Fin.ext h).symm
  rcases lt_trichotomy (rk c) (rk w) with hlt | heq | hgt
  · exact ⟨c, (freeLead_iff hR hF c).2 ⟨hv, hc, Or.inr (Or.inl (by
      rw [hpw, Nat.add_sub_cancel]; exact hlt))⟩, hcc⟩
  · rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact ⟨c, (freeLead_iff hR hF c).2 ⟨hv, hc, Or.inr (Or.inr (by
        rw [hpw, Nat.add_sub_cancel]; exact ⟨heq, hlt⟩))⟩, hcc⟩
    · refine ⟨w, (freeLead_iff hR hF w).2 ⟨hwf, (mem_centresOf.1 hw).1, Or.inr (Or.inr (by
        rw [hpw', Nat.add_sub_cancel]; exact ⟨heq.symm, hgt⟩))⟩, ?_⟩
      rw [centresOf_eq_of_reachable hwr.symm]; exact hcc
  · refine ⟨w, (freeLead_iff hR hF w).2 ⟨hwf, (mem_centresOf.1 hw).1, Or.inr (Or.inl (by
      rw [hpw', Nat.add_sub_cancel]; exact hgt))⟩, ?_⟩
    rw [centresOf_eq_of_reachable hwr.symm]; exact hcc

/-- **The centres listed for a lead centre are the centres of its tree.** -/
theorem mem_freeBlk_iff {rk : ℕ → ℕ} {l : Fin n}
    (hl : freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) rk l = true) (x : Fin n) :
    x.val ∈ freeBlk (freePt R (ext0 (kind G)) (fPar n R (ext0 (kind G)))) l ↔
      x ∈ centresOf (freeGraph G) l := by
  rw [freeLead_iff hR hF] at hl
  rcases freePt_spec hR hF hl.1 hl.2.1 with ⟨h0, h1⟩ | ⟨w, -, hpw, h2⟩
  · rw [h1, mem_singleton, freeBlk, h0]
    simp [Fin.ext_iff]
  · rw [h2, mem_insert, mem_singleton, freeBlk, hpw]
    simp [Fin.ext_iff]

theorem nodup_freeBlk {rk : ℕ → ℕ} {l : Fin n}
    (hl : freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) rk l = true) :
    (freeBlk (freePt R (ext0 (kind G)) (fPar n R (ext0 (kind G)))) l).Nodup := by
  rw [freeLead_iff hR hF] at hl
  rcases freePt_spec hR hF hl.1 hl.2.1 with ⟨h0, -⟩ | ⟨w, hwl, hpw, -⟩
  · simp [freeBlk, h0]
  · have : l.val ≠ w.val := fun h => hwl (Fin.ext h).symm
    simp [freeBlk, hpw, this]

end Roots

end GraphLinear.KernelMachine
