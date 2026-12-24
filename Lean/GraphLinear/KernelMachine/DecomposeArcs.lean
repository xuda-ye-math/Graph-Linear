import GraphLinear.Kernel.PathMap
import GraphLinear.KernelMachine.DecomposeDeco
import GraphLinear.KernelMachine.DecomposeWalk

/-!
# The decomposition on the machine: the numbering of the kernel arcs

The kernel arcs are numbered by tail and then by the position of their first vertex in the row
of the tail: the arcs with tail below `m` (`arcsBelow`) are a prefix of all arcs, and the arcs
with tail `v` are the core neighbours of a branch vertex `v` in the order of its row
(`arc?_isSome_iff`), `coreDeg v` of them (`length_filterMap_arc?`). So the offsets `koff` of the
kernel incidence lists are prefix sums of the core degrees of the branch vertices.

For the opposite arcs: the walk along a kernel arc ends with the dart `(pv, hd)` whose reverse
starts the opposite arc (`arc?_hdf_pvf`); the arcs with a given head therefore have distinct
last vertices (`pvf_injOn`) and are at most as many as the entries of the row of the head
(`length_heads_le`). Finally the kinds of the vertices are read off the core degrees, the
decoration parents and the internal vertices of the suppressed paths (`kind_eq`).
-/

namespace GraphLinear.KernelMachine

open Finset Decomp HEGraph Kernel Routines

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

namespace Decompose

variable (G) in
/-- The kernel arcs with tail below `m`, in the order of the rows `R`. -/
noncomputable def arcsBelow (R : ℕ → List ℕ) (m : ℕ) : List (KHalf G) :=
  (List.range m).flatMap fun v => (R v).filterMap (arc? G v)

theorem arcsBelow_succ (m : ℕ) :
    arcsBelow G R (m + 1) = arcsBelow G R m ++ (R m).filterMap (arc? G m) := by
  simp [arcsBelow, List.range_succ, List.flatMap_append]

theorem arcs_eq_arcsBelow : arcs G R = arcsBelow G R n := rfl

theorem koff_eq_length (v : ℕ) : koff G R v = (arcsBelow G R v).length := rfl

theorem arcsBelow_prefix {m m' : ℕ} (h : m ≤ m') : arcsBelow G R m <+: arcsBelow G R m' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    rw [arcsBelow_succ]
    exact ih.trans (List.prefix_append _ _)

/-- No kernel arc starts at a vertex that is not a branch vertex. -/
theorem arc?_eq_none {v w : ℕ} (hv : ∀ hv : v < n, (⟨v, hv⟩ : Fin n) ∉ branchSet G) :
    arc? G v w = none := by
  cases e : arc? G v w with
  | none => rfl
  | some h =>
    obtain ⟨hf, -⟩ := (arc?_eq_some_iff G).1 e
    subst hf
    exact absurd ((kept_iff_mem_branchSet G _).1 h.2) (hv h.1.fst.2)

/-- At a branch vertex `v`, an entry `w` of the row of `v` starts a kernel arc exactly when it
lies in the core. -/
theorem arc?_isSome_iff (hG : Peel.IsRowsOf G R) {v : Fin n} (hv : v ∈ branchSet G) {w : ℕ}
    (hw : w ∈ R v.val) : (arc? G v.val w).isSome ↔ ext0 (coreDeg G) w ≠ 0 := by
  obtain ⟨hwn, hadj⟩ := ((hG v).2 w).1 hw
  rw [show w = (⟨w, hwn⟩ : Fin n).val from rfl, ext0_val]
  constructor
  · intro hs
    obtain ⟨h, e⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨-, hs'⟩ := (arc?_eq_some_iff G).1 e
    have hc : h.1.snd ∈ core G := h.1.adj.2.2
    have : h.1.snd = ⟨w, hwn⟩ := Fin.ext hs'
    rw [this] at hc
    have := two_le_coreDeg G hc
    omega
  · intro hc
    have hwc := mem_core_of_coreDeg_ne_zero G hc
    have hvc : v ∈ core G := (mem_filter.1 hv).1
    have hk : (coreHE G).Kept v := (kept_iff_mem_branchSet G v).2 hv
    let h : KHalf G := ⟨⟨(v, ⟨w, hwn⟩), hadj, hvc, hwc⟩, hk⟩
    exact Option.isSome_iff_exists.2 ⟨h, (arc?_eq_some_iff G).2 ⟨rfl, rfl⟩⟩

/-- **The number of kernel arcs with tail `v`**: the core degree of a branch vertex, and zero
elsewhere. -/
theorem length_filterMap_arc? (hG : Peel.IsRowsOf G R) (v : Fin n) :
    ((R v.val).filterMap (arc? G v.val)).length =
      if v ∈ branchSet G then coreDeg G v else 0 := by
  split_ifs with hb
  · have hvc : v ∈ core G := (mem_filter.1 hb).1
    rw [List.length_filterMap_eq_countP]
    rw [List.countP_congr (q := fun w => decide (ext0 (coreDeg G) w ≠ 0))
      fun w hw => by rw [arc?_isSome_iff hG hb hw]; simp]
    rw [List.countP_eq_length_filter]
    have hnd : ((R v.val).filter fun w => decide (ext0 (coreDeg G) w ≠ 0)).Nodup :=
      (hG v).1.filter _
    rw [← List.toFinset_card_of_nodup hnd, coreDeg, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← card_map Fin.valEmbedding]
    congr 1
    ext u
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_map,
      SimpleGraph.mem_neighborFinset, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨hu, hc⟩
      obtain ⟨hun, hadj⟩ := ((hG v).2 u).1 hu
      rw [show u = (⟨u, hun⟩ : Fin n).val from rfl, ext0_val] at hc
      exact ⟨⟨u, hun⟩, ⟨hadj, hvc, mem_core_of_coreDeg_ne_zero G hc⟩, rfl⟩
    · rintro ⟨x, ⟨hadj, -, hxc⟩, rfl⟩
      refine ⟨((hG v).2 x.val).2 ⟨x.2, hadj⟩, ?_⟩
      rw [ext0_val]
      have := two_le_coreDeg G hxc
      omega
  · rw [List.length_eq_zero_iff, List.filterMap_eq_nil_iff]
    intro w _
    exact arc?_eq_none fun hv' => by simpa using hb

/-- The offsets of the kernel incidence lists are prefix sums of the core degrees of the branch
vertices. -/
theorem koff_succ (hG : Peel.IsRowsOf G R) (v : Fin n) :
    koff G R (v.val + 1) = koff G R v.val + if v ∈ branchSet G then coreDeg G v else 0 := by
  rw [koff_eq_length, koff_eq_length, arcsBelow_succ, List.length_append,
    length_filterMap_arc? hG v]

/-- The arcs with tail below `v` are the first `koff v` arcs. -/
theorem koff_le {v : ℕ} (hv : v ≤ n) : koff G R v ≤ (arcs G R).length :=
  (arcsBelow_prefix hv).length_le

/-- The arcs with tail `v` follow the arcs with tail below `v`. -/
theorem arcs_getElem?_koff {v c : ℕ} (hv : v < n)
    (hc : c < ((R v).filterMap (arc? G v)).length) :
    (arcs G R)[koff G R v + c]? = ((R v).filterMap (arc? G v))[c]? := by
  obtain ⟨tl, htl⟩ := arcsBelow_prefix (G := G) (R := R) (show v + 1 ≤ n from hv)
  rw [arcs_eq_arcsBelow, ← htl, List.getElem?_append_left
    (by rw [arcsBelow_succ]; simp [koff_eq_length, hc]),
    arcsBelow_succ, koff_eq_length, List.getElem?_append_right (by omega)]
  simp

/-! ### Heads and last vertices -/

/-- The head of a kernel arc, as a number. -/
noncomputable def hdf (h : KHalf G) : ℕ := vnum G ((kernel G).head h)

/-- The vertex before the head on the suppressed path of a kernel arc (the tail itself for a
path without internal vertices). -/
noncomputable def pvf (h : KHalf G) : ℕ :=
  ((coreHE G).arcSeq h.1 ((coreHE G).suppressLen h.1)).fst.val

theorem hdf_eq (h : KHalf G) :
    hdf h = ((coreHE G).arcSeq h.1 ((coreHE G).suppressLen h.1)).snd.val := rfl

/-- The reverse of the last dart of a suppressed path starts the opposite arc. -/
theorem arc?_hdf_pvf (h : KHalf G) : arc? G (hdf h) (pvf h) = some ((kernel G).opp h) :=
  (arc?_eq_some_iff G).2 ⟨rfl, rfl⟩

/-- A kernel arc is determined by its head and its last vertex. -/
theorem eq_of_hdf_pvf {h h' : KHalf G} (e1 : hdf h = hdf h') (e2 : pvf h = pvf h') : h = h' := by
  have e : some ((kernel G).opp h) = some ((kernel G).opp h') := by
    rw [← arc?_hdf_pvf h, ← arc?_hdf_pvf h', e1, e2]
  have e' := congrArg (kernel G).opp (Option.some.inj e)
  rwa [(kernel G).opp_opp, (kernel G).opp_opp] at e'

/-- The opposite arc ends at the tail of the arc, after its first vertex. -/
theorem hdf_pvf_opp (h : KHalf G) :
    hdf ((kernel G).opp h) = h.1.fst.val ∧ pvf ((kernel G).opp h) = h.1.snd.val := by
  have := arc?_hdf_pvf ((kernel G).opp h)
  rw [(kernel G).opp_opp] at this
  exact ((arc?_eq_some_iff G).1 this).imp Eq.symm Eq.symm

/-- The last vertex of a kernel arc is a neighbour of its head. -/
theorem pvf_mem (hG : Peel.IsRowsOf G R) (h : KHalf G) : pvf h ∈ R (hdf h) := by
  have hadj := ((kernel G).opp h).1.adj
  have e : ((kernel G).opp h).1.fst.val = hdf h := rfl
  have e' : ((kernel G).opp h).1.snd.val = pvf h := rfl
  have := ((hG ((kernel G).opp h).1.fst).2 (((kernel G).opp h).1.snd.val)).2
    ⟨((kernel G).opp h).1.snd.2, hadj.1⟩
  rwa [e, e'] at this

/-! ### Functions of the arc indices -/

theorem anum_of_lt (f : KHalf G → ℕ) {j : ℕ} (hj : j < (arcs G R).length) :
    anum G R f j = f ((arcs G R)[j]) := by
  simp [anum, atab, List.getElem?_map, List.getElem?_eq_getElem hj]

theorem getElem_arcIdx (hG : Peel.IsRowsOf G R) (h : KHalf G) :
    (arcs G R)[arcIdx G R h]'(arcIdx_lt G hG h) = h :=
  List.getElem_idxOf (arcIdx_lt G hG h)

/-- Arcs with equal heads and last vertices have equal indices. -/
theorem eq_of_hdA_pvA (hG : Peel.IsRowsOf G R) {j₁ j₂ : ℕ} (h₁ : j₁ < (arcs G R).length)
    (h₂ : j₂ < (arcs G R).length) (e1 : anum G R hdf j₁ = anum G R hdf j₂)
    (e2 : anum G R pvf j₁ = anum G R pvf j₂) : j₁ = j₂ := by
  rw [anum_of_lt _ h₁, anum_of_lt _ h₂] at e1 e2
  exact ((arcs_spec G hG).1.getElem_inj_iff).1 (eq_of_hdf_pvf e1 e2)

/-- **The arcs with a given head**, among the first `j`, are at most as many as the entries of
the row of the head. -/
theorem length_heads_le (hG : Peel.IsRowsOf G R) {j : ℕ} (hj : j ≤ (arcs G R).length) (x : ℕ) :
    ((List.range j).filter fun j' => anum G R hdf j' = x).length ≤ (R x).length := by
  set L := (List.range j).filter fun j' => anum G R hdf j' = x with hL
  have hlt : ∀ j' ∈ L, j' < (arcs G R).length ∧ anum G R hdf j' = x := fun j' hj' => by
    rw [hL, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj'
    exact ⟨by omega, hj'.2⟩
  have hnd : (L.map (anum G R pvf)).Nodup := by
    refine (List.nodup_range.filter _).map_on fun j₁ h₁ j₂ h₂ e => ?_
    obtain ⟨l₁, x₁⟩ := hlt j₁ h₁
    obtain ⟨l₂, x₂⟩ := hlt j₂ h₂
    exact eq_of_hdA_pvA hG l₁ l₂ (x₁.trans x₂.symm) e
  have hsub : L.map (anum G R pvf) ⊆ R x := by
    intro u hu
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hu
    obtain ⟨l, hx⟩ := hlt j' hj'
    rw [anum_of_lt _ l] at hx ⊢
    rw [← hx]
    exact pvf_mem hG _
  have := (hnd.subperm hsub).length_le
  rwa [List.length_map] at this

/-- The opposite arc of the arc `j` has the tail of `j` as its head and the first vertex of `j`
as its last vertex. -/
theorem opp_facts (hG : Peel.IsRowsOf G R) {j : ℕ} (hj : j < (arcs G R).length) :
    anum G R (fun h => arcIdx G R ((kernel G).opp h)) j < (arcs G R).length ∧
      anum G R hdf (anum G R (fun h => arcIdx G R ((kernel G).opp h)) j) =
        anum G R (fun h => h.1.fst.val) j ∧
      anum G R pvf (anum G R (fun h => arcIdx G R ((kernel G).opp h)) j) =
        anum G R (fun h => h.1.snd.val) j := by
  rw [anum_of_lt _ hj, anum_of_lt _ hj, anum_of_lt _ hj]
  set h := (arcs G R)[j]
  have hl := arcIdx_lt G hG ((kernel G).opp h)
  refine ⟨hl, ?_, ?_⟩
  · rw [anum_of_lt _ hl, getElem_arcIdx hG]; exact (hdf_pvf_opp h).1
  · rw [anum_of_lt _ hl, getElem_arcIdx hG]; exact (hdf_pvf_opp h).2

/-- The head of the arc `j` is the tail of its opposite arc. -/
theorem hdA_eq_tl_opp (hG : Peel.IsRowsOf G R) {j : ℕ} (hj : j < (arcs G R).length) :
    anum G R hdf j = anum G R (fun h => h.1.fst.val)
      (anum G R (fun h => arcIdx G R ((kernel G).opp h)) j) := by
  rw [anum_of_lt _ hj, anum_of_lt _ hj, anum_of_lt _ (arcIdx_lt G hG _), getElem_arcIdx hG]
  rfl

/-! ### The kinds -/

/-- The kind of a vertex from its core degree `c` and its decoration parent `e`, for a vertex
on no suppressed path. -/
def kind0 (c e : ℕ) : ℕ :=
  (if 2 < c then 1 else 0) * 2 + (if c = 2 then 1 else 0) * 4 +
    (if c = 0 then 1 else 0) * (if e = 0 then 1 else 0)

/-- **The kinds of the vertices**: `3` on the suppressed paths, otherwise read off the core
degree and the decoration parent. -/
theorem kind_eq (hG : Peel.IsRowsOf G R) (v : Fin n) :
    kind G v = if v.val ∈ (ints G R).flatten then 3 else kind0 (coreDeg G v) (dpar G v) := by
  have hmem : v.val ∈ (ints G R).flatten ↔ IsPathVertex G v := by
    simp only [ints, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨h, -, rfl⟩, hv⟩
      obtain ⟨u, hu, e⟩ := List.mem_map.1 hv
      obtain rfl := Fin.ext e
      exact (interior_spec G h).2 u hu
    · intro hp
      obtain ⟨h, hh⟩ := exists_interior G hp
      exact ⟨_, ⟨h, (arcs_spec G hG).2 h, rfl⟩, List.mem_map.2 ⟨v, hh, rfl⟩⟩
  rw [kind]
  by_cases hp : IsPathVertex G v
  · have hb : v ∉ branchSet G := fun hb => by
      have := (mem_branchSet_iff G).1 hb
      have := hp.2.1
      omega
    simp [hb, hp, hmem.2 hp]
  · simp only [hp, ↓reduceIte, show v.val ∉ (ints G R).flatten from fun h => hp (hmem.1 h)]
    by_cases hc : v ∈ core G
    · have h2 := two_le_coreDeg G hc
      by_cases h3 : 3 ≤ coreDeg G v
      · simp [(mem_branchSet_iff G).2 h3, kind0, show 2 < coreDeg G v by omega,
          show coreDeg G v ≠ 2 by omega, show coreDeg G v ≠ 0 by omega]
      · have hb : v ∉ branchSet G := fun hb => h3 ((mem_branchSet_iff G).1 hb)
        have hcy : IsCycleVertex G v := by
          by_contra hcy
          exact hp ⟨hc, by omega, hcy⟩
        simp [hb, hcy, kind0, show coreDeg G v = 2 by omega]
    · have hz := coreDeg_eq_zero G hc
      have hb : v ∉ branchSet G := fun hb => hc (mem_filter.1 hb).1
      have hcy : ¬ IsCycleVertex G v := fun h => hc h.1
      have hfree : IsFreeVertex G v ↔ dpar G v = 0 := by
        rw [dpar]
        constructor
        · intro hf
          have : (decoForest G).parent v = none := by
            rw [← Forest.RForest.mem_roots, decoForest_roots]
            exact mem_union_right _ ((mem_freePart G).2 hf)
          rw [this]; rfl
        · intro h0
          have hr : v ∈ (decoForest G).roots := by
            rw [Forest.RForest.mem_roots]
            cases e : (decoForest G).parent v with
            | none => rfl
            | some u => rw [e] at h0; simp at h0
          rw [decoForest_roots, mem_union, mem_freePart] at hr
          exact hr.resolve_left hc
      by_cases hf : IsFreeVertex G v
      · simp [hb, hcy, hf, kind0, hz, hfree.1 hf]
      · simp [hb, hcy, hf, kind0, hz, show dpar G v ≠ 0 from fun h => hf (hfree.2 h)]

/-! ### The decoration parents from the attachments -/

section Deco

variable {d : List ℕ} {par : ℕ → ℕ} (hG : Peel.IsRowsOf G R) (hd : Peel.IsMaxPeel n R 2 d)
  (hp : Peel.ParOK R d par)
include hG hd hp

omit hG hd in
/-- Outside the removed vertices (in the core) `dparOf` vanishes. -/
theorem dparOf_of_not_mem {x : ℕ} (hx : x ∉ d) : dparOf par (ext0 (coreDeg G)) n x = 0 := by
  unfold dparOf
  split_ifs with h
  · exact hp.1 x hx
  · rfl

/-- **One step of the computation of the decoration parents**, in the reverse order of the
removals: the parent of the removed vertex `d[i]` is its attachment `u + 1` when `u` lies in the
core or has a parent itself (and `u` is removed after `d[i]`). -/
theorem dparOf_step {i : ℕ} (hi : i < d.length) :
    dparOf par (ext0 (coreDeg G)) n d[i] =
      if par d[i] ≠ 0 ∧ (ext0 (coreDeg G) (par d[i] - 1) ≠ 0 ∨
        (par d[i] - 1 ∈ d.drop (i + 1) ∧ dparOf par (ext0 (coreDeg G)) n (par d[i] - 1) ≠ 0))
      then par d[i] else 0 := by
  have hvn : d[i] < n := hd.lt _ (List.getElem_mem hi)
  have hidx : d.idxOf d[i] = i := hd.nodup.idxOf_getElem i hi
  have hvd : d[i] ∈ d := List.getElem_mem hi
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v.val = d[i] := ⟨⟨d[i], hvn⟩, rfl⟩
  rw [← hv] at hidx hvd ⊢
  have hvc : v ∉ core G := fun h => (Peel.mem_core_iff hG hd).1 h hvd
  -- `dparOf` at an exterior vertex
  have hext : ∀ x : Fin n, x ∉ core G →
      (dparOf par (ext0 (coreDeg G)) n x ≠ 0 ↔
        ∃ c ∈ core G, Relation.ReflTransGen (Peel.Parent par) x c) := by
    intro x hx
    have hcx : ext0 (coreDeg G) x.val = 0 := by rw [ext0_val]; exact coreDeg_eq_zero G hx
    rw [← hangs_iff hG hd hp]
    unfold dparOf
    rw [hcx]
    by_cases hh : hangs par (ext0 (coreDeg G)) n x.val = true
    · obtain ⟨c, hc, hr⟩ := (hangs_iff hG hd hp x).1 hh
      have hne : x ≠ c := fun e => hx (e ▸ hc)
      obtain ⟨u, hxu, -⟩ := (Relation.ReflTransGen.cases_head hr).resolve_left hne
      have hxu' : par x.val = u.val + 1 := hxu
      simp only [hh, and_self, ↓reduceIte, hxu']
      exact ⟨fun _ => trivial, fun _ => by omega⟩
    · simp [hh]
  by_cases hp0 : par v.val = 0
  · have : dparOf par (ext0 (coreDeg G)) n v.val = 0 := by
      by_contra hne
      obtain ⟨c, hc, hr⟩ := (hext v hvc).1 hne
      have hne' : v ≠ c := fun e => hvc (e ▸ hc)
      obtain ⟨u, hvu, -⟩ := (Relation.ReflTransGen.cases_head hr).resolve_left hne'
      rw [Peel.Parent] at hvu
      omega
    rw [this]
    simp [hp0]
  · obtain ⟨u, hvu⟩ := Peel.exists_parent hG hp hp0
    have hpu : par v.val - 1 = u.val := by rw [hvu]; rfl
    rw [hpu]
    have hreach : (∃ c ∈ core G, Relation.ReflTransGen (Peel.Parent par) v c) ↔
        ∃ c ∈ core G, Relation.ReflTransGen (Peel.Parent par) u c := by
      constructor
      · rintro ⟨c, hc, hr⟩
        have hne' : v ≠ c := fun e => hvc (e ▸ hc)
        obtain ⟨u', hvu', hr'⟩ := (Relation.ReflTransGen.cases_head hr).resolve_left hne'
        have : u' = u := Fin.ext (by
          have e : u'.val + 1 = u.val + 1 := (show par v.val = u'.val + 1 from hvu').symm.trans hvu
          omega)
        exact ⟨c, hc, this ▸ hr'⟩
      · rintro ⟨c, hc, hr⟩
        exact ⟨c, hc, Relation.ReflTransGen.head hvu hr⟩
    by_cases huc : u ∈ core G
    · have hcu : ext0 (coreDeg G) u.val ≠ 0 := by
        rw [ext0_val]; have := two_le_coreDeg G huc; omega
      have : dparOf par (ext0 (coreDeg G)) n v.val ≠ 0 :=
        (hext v hvc).2 (hreach.2 ⟨u, huc, Relation.ReflTransGen.refl⟩)
      have e : dparOf par (ext0 (coreDeg G)) n v.val = par v.val := by
        unfold dparOf at this ⊢
        split_ifs at this ⊢ with h
        · rfl
        · exact absurd rfl this
      rw [e]
      simp [hp0, hcu]
    · have hcu : ext0 (coreDeg G) u.val = 0 := by rw [ext0_val]; exact coreDeg_eq_zero G huc
      have hud : u.val ∈ d.drop (i + 1) := by
        have hud' : u.val ∈ d := by
          by_contra h; exact huc ((Peel.mem_core_iff hG hd).2 h)
        obtain ⟨-, -, hlt⟩ := Peel.Parent.spec hG hd hp hvu
        rw [hidx] at hlt
        rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hud')]
        refine List.mem_iff_getElem.2 ⟨d.idxOf u.val - (i + 1), ?_, ?_⟩
        · simp only [List.length_drop]
          have := List.idxOf_lt_length_of_mem hud'
          omega
        · rw [List.getElem_drop]
          congr 1
          omega
      by_cases hhu : dparOf par (ext0 (coreDeg G)) n u.val ≠ 0
      · have hr := (hext u huc).1 hhu
        have : dparOf par (ext0 (coreDeg G)) n v.val ≠ 0 := (hext v hvc).2 (hreach.2 hr)
        have e : dparOf par (ext0 (coreDeg G)) n v.val = par v.val := by
          unfold dparOf at this ⊢
          split_ifs at this ⊢ with h
          · rfl
          · exact absurd rfl this
        rw [e]
        simp [hp0, hud, hhu]
      · have : dparOf par (ext0 (coreDeg G)) n v.val = 0 := by
          by_contra hne
          exact hhu ((hext u huc).2 (hreach.1 ((hext v hvc).1 hne)))
        rw [this]
        simp [hcu, hhu]

end Deco

end Decompose

end GraphLinear.KernelMachine
