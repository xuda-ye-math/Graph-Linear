import GraphLinear.KernelMachine.FreeData

/-!
# The traversals of a forest of parents along children sorted by level rank

For a table of parents `par` (`u + 1` for the parent `u`, `0` at a root) of an acyclic forest
`forestOf N par 1` and a table of ranks `rk` below `N`, the children lists `kidsOf par rk N` are
the blocks of the two-key radix sort by parents and ranks (`childTab_kidsOf`), and the
traversals `freeTr` satisfy the recursion of the stack routine `dfsProg` (`freeTr_eq`). For the
level ranks, the traversal at a root is a canonical traversal (`exists_isCanonTrav_freeTr`): the
siblings have one depth, and at one depth the order of the level ranks is the order of the
codes. These are the forms for an arbitrary table of parents of the lemmas of
`KernelMachine.CycTrav` on the decoration forest.
-/

namespace GraphLinear.KernelMachine

open Finset Routines Structured Structured.Incidence Forest Forest.RForest

variable {N : ℕ} {par rk : ℕ → ℕ}

namespace FreeTrav

theorem mem_sortIdx (hrk : ∀ i < N, rk i < N) {x : ℕ} : x ∈ sortIdx rk N N ↔ x < N := by
  rw [(sortIdx_perm hrk).mem_iff, List.mem_range]

theorem mem_kidsOf (hrk : ∀ i < N, rk i < N) {v x : ℕ} :
    x ∈ kidsOf par rk N v ↔ x < N ∧ par x = v + 1 := by
  rw [kidsOf, List.mem_filter, mem_sortIdx hrk, decide_eq_true_iff]

theorem forestOf_parent_eq_some {x : ℕ} (hx : x < N) (v : Fin N) :
    (forestOf N par fun _ => 1).parent ⟨x, hx⟩ = some v ↔ par x = v.val + 1 := by
  simp only [forestOf]
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · simp only [false_iff]
    omega

theorem mem_kidsOf_iff (hrk : ∀ i < N, rk i < N) {v : Fin N} {x : ℕ} :
    x ∈ kidsOf par rk N v ↔
      ∃ c : Fin N, c.val = x ∧ (forestOf N par fun _ => 1).parent c = some v := by
  rw [mem_kidsOf hrk]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, rfl, (forestOf_parent_eq_some hx v).2 h⟩
  · rintro ⟨c, rfl, hc⟩
    exact ⟨c.2, (forestOf_parent_eq_some c.2 v).1 hc⟩

theorem nodup_kidsOf (hrk : ∀ i < N, rk i < N) (v : ℕ) : (kidsOf par rk N v).Nodup :=
  (nodup_sortIdx hrk).filter _

theorem pairwise_kidsOf (v : ℕ) : ((kidsOf par rk N v).map rk).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  refine (pairwise_sortIdx.filter _).imp fun {x y} h => ?_
  rcases h with h | ⟨h, -⟩ <;> omega

end FreeTrav

open FreeTrav

/-- **The children lists are the blocks of the radix sort** by parents and ranks. -/
theorem childTab_kidsOf (hpar : ∀ i < N, par i < N + 1) (hrk : ∀ i < N, rk i < N) :
    ChildTab (kidsOf par rk N) (csort par (N + 1) (sortIdx rk N N))
      (tab (N + 1) fun c => off (keyed par (sortIdx rk N N)) (c + 1)) (· < N) := by
  set l := sortIdx rk N N
  set H := keyed par l
  have hl : ∀ x ∈ l, x < N := fun x hx => (mem_sortIdx hrk).1 hx
  have hH : ∀ p ∈ H, p.1 < N + 1 := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact hpar x (hl x hx)
  have hE : ∀ c, c < N + 1 →
      (tab (N + 1) fun c => off H (c + 1))[c]?.getD 0 = off H (c + 1) := fun c hc => by
    simp [tab, hc]
  have hlen : (csort par (N + 1) l).length = H.length := by
    rw [length_csort fun x hx => hpar x (hl x hx), length_keyed]
  refine ⟨fun v hv => by simp [tab]; omega, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
    fun v _ c hc => ((mem_kidsOf hrk).1 hc).1⟩
  · rw [hE v (by omega), hE (v + 1) (by omega)]
    exact off_mono H (by omega)
  · rw [hE (v + 1) (by omega), hlen]
    exact off_le_length hH (by omega)
  · rw [hE v (by omega), hE (v + 1) (by omega), off_succ H (v + 1), Nat.add_sub_cancel_left,
      csort_eq_rows, CycTrav.flatMap_range_drop_take (by omega), row_keyed]
    rfl

/-- The traversals satisfy the recursion of the stack routine. -/
theorem freeTr_eq (hac : (forestOf N par fun _ => 1).Acyclic) (hrk : ∀ i < N, rk i < N)
    {v : ℕ} (hv : v < N) :
    freeTr N par rk v = v :: (kidsOf par rk N v).flatMap (freeTr N par rk) := by
  have hd : ∀ c ∈ kidsOf par rk N v, ext0 (forestOf N par fun _ => 1).depth c =
      ext0 (forestOf N par fun _ => 1).depth v + 1 ∧
      ext0 (forestOf N par fun _ => 1).depth c < N := by
    intro c hc
    obtain ⟨c', rfl, hc'⟩ := (mem_kidsOf_iff hrk (v := ⟨v, hv⟩)).1 hc
    simp only [ext0, c'.2, hv, ↓reduceDIte]
    exact ⟨depth_of_parent hac hc', depth_lt hac c'⟩
  unfold freeTr
  rcases Nat.eq_zero_or_pos (N - 1 - ext0 (forestOf N par fun _ => 1).depth v) with h0 | hpos
  · rw [h0, dfsT]
    have : kidsOf par rk N v = [] := List.eq_nil_iff_forall_not_mem.2 fun c hc => by
      have := hd c hc
      omega
    simp [this]
  · obtain ⟨f, hf⟩ : ∃ f, N - 1 - ext0 (forestOf N par fun _ => 1).depth v = f + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hf, dfsT]
    congr 1
    simp only [List.flatMap]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    congr 1
    have := hd c hc
    omega

/-- **The traversal along the children lists sorted by level rank is canonical.** -/
theorem exists_travAux_dfsT_kidsOf (hac : (forestOf N par fun _ => 1).Acyclic) :
    ∀ (j : ℕ) (v : Fin N), (∀ x, (forestOf N par fun _ => 1).anc x (j + 1) ≠ some v) →
      ∃ τ : List (Fin N), τ.map Fin.val =
          dfsT (kidsOf par (ext0 (forestOf N par fun _ => 1).levelRank) N) j v ∧
        (forestOf N par fun _ => 1).travAux (j + 1) v τ := by
  set F := forestOf N par fun _ => 1
  have hrk : ∀ i < N, ext0 F.levelRank i < N := fun i hi => by
    simp only [ext0, hi, ↓reduceDIte]
    exact (levelRank_lt_card _).trans_le ((card_le_univ _).trans (by simp))
  intro j
  induction j with
  | zero =>
    intro v hv
    refine ⟨[v], rfl, [], [], List.nodup_nil, fun c => ?_, List.Pairwise.nil, .nil, rfl⟩
    simp only [List.not_mem_nil, false_iff, mem_children]
    intro hc
    exact hv c (by rw [anc_succ, anc_zero]; exact hc)
  | succ j ih =>
    intro v hv
    obtain ⟨cs, hcs⟩ : ∃ cs : List (Fin N), cs.map Fin.val = kidsOf par (ext0 F.levelRank) N v :=
      CycLink.exists_map_eq fun x hx => by
        obtain ⟨c, rfl, -⟩ := (mem_kidsOf_iff hrk).1 hx
        exact ⟨c, rfl⟩
    have hmem : ∀ c, c ∈ cs ↔ c ∈ F.children v := fun c => by
      rw [mem_children]
      constructor
      · intro hc
        obtain ⟨c', e, hc'⟩ := (mem_kidsOf_iff hrk).1 (hcs ▸ List.mem_map_of_mem hc)
        exact Fin.ext e ▸ hc'
      · intro hc
        have := (mem_kidsOf_iff hrk).2 ⟨c, rfl, hc⟩
        rw [← hcs, List.mem_map] at this
        obtain ⟨c', hc', e⟩ := this
        exact Fin.ext e ▸ hc'
    have hex : ∀ c ∈ cs, ∃ τ : List (Fin N), τ.map Fin.val =
        dfsT (kidsOf par (ext0 F.levelRank) N) j c ∧ F.travAux (j + 1) c τ := fun c hc =>
      ih c (forall_anc_ne_of_parent hv (mem_children.1 ((hmem c).1 hc)))
    obtain ⟨ts, hts⟩ := exists_forall₂ hex
    refine ⟨v :: ts.flatten, ?_, cs, ts, ?_, hmem, ?_, hts.imp fun _ _ h => h.2, rfl⟩
    · rw [dfsT, List.map_cons, ← hcs, List.map_flatten]
      congr 1
      rw [List.flatMap_map, ← List.map_flatten]
      exact CycTrav.flatten_map_of_forall₂ hts
    · exact List.Nodup.of_map _ (hcs ▸ nodup_kidsOf hrk v)
    · rw [pairwise_code_iff_levelRank hac cs fun c hc c' hc' => by
        rw [depth_of_parent hac (mem_children.1 ((hmem c).1 hc)),
          depth_of_parent hac (mem_children.1 ((hmem c').1 hc'))]]
      have := pairwise_kidsOf (par := par) (rk := ext0 F.levelRank) (N := N) v
      rw [← hcs, List.map_map] at this
      simpa [Function.comp_def, ext0] using this

/-- **The traversal at a root is canonical**, for the level ranks. -/
theorem exists_isCanonTrav_freeTr (hac : (forestOf N par fun _ => 1).Acyclic) (v : Fin N)
    (hv : (forestOf N par fun _ => 1).parent v = none) :
    ∃ τ : List (Fin N),
      τ.map Fin.val = freeTr N par (ext0 (forestOf N par fun _ => 1).levelRank) v ∧
      (forestOf N par fun _ => 1).IsCanonTrav v τ := by
  set F := forestOf N par fun _ => 1
  have hd : ext0 F.depth v = 0 := by
    simp only [ext0, v.2, ↓reduceDIte]
    exact depth_eq_zero_iff.2 hv
  have hn : N - 1 + 1 = N := by have := v.2; omega
  obtain ⟨τ, h1, h2⟩ := exists_travAux_dfsT_kidsOf hac (N - 1) v fun x => by
    rw [hn]; exact hac.anc_ne v x
  refine ⟨τ, by rw [h1, freeTr, hd, Nat.sub_zero], ?_⟩
  unfold IsCanonTrav
  rwa [hn] at h2

/-- The traversal at a root lists at most `N` vertices. -/
theorem length_freeTr_le (hac : (forestOf N par fun _ => 1).Acyclic) (v : Fin N)
    (hv : (forestOf N par fun _ => 1).parent v = none) :
    (freeTr N par (ext0 (forestOf N par fun _ => 1).levelRank) v).length ≤ N := by
  obtain ⟨τ, h1, h2⟩ := exists_isCanonTrav_freeTr hac v hv
  rw [← h1, List.length_map]
  simpa using ((IsCanonTrav.nodup_mem hac h2).1).length_le_card

end GraphLinear.KernelMachine
