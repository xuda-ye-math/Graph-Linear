import GraphLinear.Forest.CanonTrav
import GraphLinear.Forest.Ranks
import GraphLinear.KernelMachine.CycDfs
import GraphLinear.KernelMachine.CycLink
import GraphLinear.KernelMachine.Functional
import GraphLinear.Routines.SortSpec

/-!
# The traversals of the decorated trees computed by the machine

The children lists of the decoration forest are read from a stable sort of the vertices by their
level ranks, split by parents (`kids`): the children of `v` in nondecreasing order of level rank,
equal ranks in increasing order of their numbers. The preorder traversal `dfsT` along these lists
is a canonical traversal (`exists_travAux_dfsT`), since siblings have one depth and at one depth
the order of the level ranks is the order of the codes (`RForest.pairwise_code_iff_levelRank`).
With the fuel given by the depth (`travOf`), the traversals satisfy the recursion of the stack
routine `dfsProg` (`travOf_eq`), and the children lists are the blocks of the two-key radix sort
by parents and level ranks (`childTab_kids`).
-/

namespace GraphLinear.KernelMachine

open Finset Routines Structured Structured.Incidence Kernel Forest Forest.RForest

/-- The preorder traversal along the children lists `K`, with fuel. -/
def dfsT (K : ℕ → List ℕ) : ℕ → ℕ → List ℕ
  | 0, v => [v]
  | j + 1, v => v :: (K v).flatMap (dfsT K j)

/-- The children lists from a table of parents (`u + 1` for the parent `u`) and of ranks: the
vertices of parent `v`, in a stable order of the ranks. -/
def kidsOf (par rk : ℕ → ℕ) (N v : ℕ) : List ℕ := (sortIdx rk N N).filter fun x => par x = v + 1

namespace CycTrav

theorem flatMap_range_drop_take {H : List (ℕ × ℕ)} {K v : ℕ} (hv : v < K) :
    (((List.range K).flatMap (row H)).drop (off H v)).take (deg H v) = row H v := by
  obtain ⟨d, rfl⟩ : ∃ d, K = v + 1 + d := ⟨K - v - 1, by omega⟩
  rw [List.range_add, List.flatMap_append, List.range_succ, List.flatMap_append,
    List.flatMap_singleton, List.append_assoc]
  have hlen : ((List.range v).flatMap (row H)).length = off H v := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega), off_succ]
      simp [deg]
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
    List.nil_append, List.take_append_of_le_length (by rfl)]
  exact List.take_of_length_le (by rfl)

theorem flatten_map_of_forall₂ {α β : Type*} {f : α → β} {g : α → List β} {R : α → List α → Prop}
    {cs : List α} {ts : List (List α)}
    (h : List.Forall₂ (fun c τ => τ.map f = g c ∧ R c τ) cs ts) :
    ts.flatten.map f = cs.flatMap g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [List.map_append, hab.1, ih]

end CycTrav

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The children lists of the decoration forest. -/
noncomputable def kids : ℕ → List ℕ :=
  kidsOf (ext0 (dpar G)) (ext0 (decoForest G).levelRank) n

theorem decoLevelRank_lt (v : Fin n) : (decoForest G).levelRank v < n :=
  (levelRank_lt_card v).trans_le (card_le_univ _ |>.trans (by simp))

theorem ext0_levelRank_lt {i : ℕ} (hi : i < n) : ext0 (decoForest G).levelRank i < n := by
  simp only [ext0, hi, ↓reduceDIte]
  exact decoLevelRank_lt G _

theorem mem_sortIdx_levelRank {x : ℕ} :
    x ∈ sortIdx (ext0 (decoForest G).levelRank) n n ↔ x < n := by
  rw [(sortIdx_perm fun i hi => ext0_levelRank_lt G hi).mem_iff, List.mem_range]

theorem ext0_dpar_eq_iff {x : ℕ} (hx : x < n) (v : Fin n) :
    ext0 (dpar G) x = v.val + 1 ↔ (decoForest G).parent ⟨x, hx⟩ = some v := by
  simp only [ext0, hx, ↓reduceDIte, dpar]
  cases (decoForest G).parent ⟨x, hx⟩ with
  | none => simp
  | some u => simp [Fin.ext_iff]

theorem mem_kids {v : Fin n} {x : ℕ} :
    x ∈ kids G v ↔ ∃ c : Fin n, c.val = x ∧ (decoForest G).parent c = some v := by
  rw [kids, kidsOf, List.mem_filter, mem_sortIdx_levelRank]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, rfl, (ext0_dpar_eq_iff G hx v).1 (by simpa using h)⟩
  · rintro ⟨c, rfl, hc⟩
    exact ⟨c.2, by simpa using (ext0_dpar_eq_iff G c.2 v).2 hc⟩

theorem nodup_kids (v : ℕ) : (kids G v).Nodup :=
  (nodup_sortIdx fun _ hi => ext0_levelRank_lt G hi).filter _

theorem pairwise_kids (v : ℕ) :
    ((kids G v).map (ext0 (decoForest G).levelRank)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  refine (pairwise_sortIdx.filter _).imp fun {x y} h => ?_
  rcases h with h | ⟨h, -⟩ <;> omega

theorem lt_of_mem_kids {v x : ℕ} (hx : x ∈ kids G v) : x < n :=
  (mem_sortIdx_levelRank G).1 (List.mem_filter.1 hx).1

/-- **The traversal along the children lists is canonical.** -/
theorem exists_travAux_dfsT :
    ∀ (j : ℕ) (v : Fin n), (∀ x, (decoForest G).anc x (j + 1) ≠ some v) →
      ∃ τ : List (Fin n), τ.map Fin.val = dfsT (kids G) j v ∧
        (decoForest G).travAux (j + 1) v τ := by
  have hF := decoForest_acyclic G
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
    obtain ⟨cs, hcs⟩ : ∃ cs : List (Fin n), cs.map Fin.val = kids G v :=
      CycLink.exists_map_eq fun x hx => by
        obtain ⟨c, rfl, -⟩ := (mem_kids G).1 hx
        exact ⟨c, rfl⟩
    have hmem : ∀ c, c ∈ cs ↔ c ∈ (decoForest G).children v := fun c => by
      rw [mem_children]
      constructor
      · intro hc
        obtain ⟨c', e, hc'⟩ := (mem_kids G).1 (hcs ▸ List.mem_map_of_mem hc)
        exact Fin.ext e ▸ hc'
      · intro hc
        have := (mem_kids G).2 ⟨c, rfl, hc⟩
        rw [← hcs, List.mem_map] at this
        obtain ⟨c', hc', e⟩ := this
        exact Fin.ext e ▸ hc'
    have hex : ∀ c ∈ cs, ∃ τ : List (Fin n), τ.map Fin.val = dfsT (kids G) j c ∧
        (decoForest G).travAux (j + 1) c τ := fun c hc =>
      ih c (forall_anc_ne_of_parent hv (mem_children.1 ((hmem c).1 hc)))
    obtain ⟨ts, hts⟩ := exists_forall₂ hex
    refine ⟨v :: ts.flatten, ?_, cs, ts, ?_, hmem, ?_, hts.imp fun _ _ h => h.2, rfl⟩
    · rw [dfsT, List.map_cons, ← hcs, List.map_flatten]
      congr 1
      rw [List.flatMap_map, ← List.map_flatten]
      exact CycTrav.flatten_map_of_forall₂ hts
    · exact List.Nodup.of_map _ (hcs ▸ nodup_kids G v)
    · rw [pairwise_code_iff_levelRank hF cs fun c hc c' hc' => by
        rw [depth_of_parent hF (mem_children.1 ((hmem c).1 hc)),
          depth_of_parent hF (mem_children.1 ((hmem c').1 hc'))]]
      have := pairwise_kids G v
      rw [← hcs, List.map_map] at this
      simpa [Function.comp_def, ext0] using this

/-- The traversal of the decorated tree at `v` with the fuel given by its depth. -/
noncomputable def travOf (v : ℕ) : List ℕ :=
  dfsT (kids G) (n - 1 - ext0 (decoForest G).depth v) v

/-- The traversals satisfy the recursion of the stack routine. -/
theorem travOf_eq {v : ℕ} (hv : v < n) : travOf G v = v :: (kids G v).flatMap (travOf G) := by
  have hF := decoForest_acyclic G
  have hd : ∀ c ∈ kids G v, ext0 (decoForest G).depth c = ext0 (decoForest G).depth v + 1 ∧
      ext0 (decoForest G).depth c < n := by
    intro c hc
    obtain ⟨c', rfl, hc'⟩ := (mem_kids G (v := ⟨v, hv⟩)).1 hc
    simp only [ext0, c'.2, hv, ↓reduceDIte]
    exact ⟨depth_of_parent hF hc', depth_lt hF c'⟩
  unfold travOf
  rcases Nat.eq_zero_or_pos (n - 1 - ext0 (decoForest G).depth v) with h0 | hpos
  · rw [h0, dfsT]
    have : kids G v = [] := List.eq_nil_iff_forall_not_mem.2 fun c hc => by
      have := hd c hc
      omega
    simp [this]
  · obtain ⟨f, hf⟩ : ∃ f, n - 1 - ext0 (decoForest G).depth v = f + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hf, dfsT]
    congr 1
    simp only [List.flatMap]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    congr 1
    have := hd c hc
    omega

/-- **The traversal at a root of the decoration forest is canonical.** -/
theorem exists_isCanonTrav_travOf (v : Fin n) (hv : (decoForest G).parent v = none) :
    ∃ τ : List (Fin n), τ.map Fin.val = travOf G v ∧ (decoForest G).IsCanonTrav v τ := by
  have hF := decoForest_acyclic G
  have hd : ext0 (decoForest G).depth v = 0 := by
    simp only [ext0, v.2, ↓reduceDIte]
    exact depth_eq_zero_iff.2 hv
  have hn : n - 1 + 1 = n := by have := v.2; omega
  obtain ⟨τ, h1, h2⟩ := exists_travAux_dfsT G (n - 1) v fun x => by
    rw [hn]; exact hF.anc_ne v x
  refine ⟨τ, by rw [h1, travOf, hd, Nat.sub_zero], ?_⟩
  unfold IsCanonTrav
  rwa [hn] at h2

theorem ext0_dpar_lt (x : ℕ) : ext0 (dpar G) x < n + 1 := by
  unfold ext0 dpar
  split_ifs
  · cases (decoForest G).parent _ with
    | none => simp
    | some u => simp [u.2]
  · omega

/-- **The children lists are the blocks of the radix sort** by parents and level ranks. -/
theorem childTab_kids :
    ChildTab (kids G) (csort (ext0 (dpar G)) (n + 1) (sortIdx (ext0 (decoForest G).levelRank) n n))
      (tab (n + 1) fun c => off (keyed (ext0 (dpar G))
        (sortIdx (ext0 (decoForest G).levelRank) n n)) (c + 1)) (· < n) := by
  set l := sortIdx (ext0 (decoForest G).levelRank) n n
  set H := keyed (ext0 (dpar G)) l
  have hH : ∀ p ∈ H, p.1 < n + 1 := by
    intro p hp
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    exact ext0_dpar_lt G x
  have hE : ∀ c, c < n + 1 →
      (tab (n + 1) fun c => off H (c + 1))[c]?.getD 0 = off H (c + 1) := fun c hc => by
    simp [tab, hc]
  have hlen : (csort (ext0 (dpar G)) (n + 1) l).length = H.length := by
    rw [length_csort fun x _ => ext0_dpar_lt G x, length_keyed]
  refine ⟨fun v hv => by simp [tab]; omega, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
    fun v _ c hc => lt_of_mem_kids G hc⟩
  · rw [hE v (by omega), hE (v + 1) (by omega)]
    exact off_mono H (by omega)
  · rw [hE (v + 1) (by omega), hlen]
    exact off_le_length hH (by omega)
  · rw [hE v (by omega), hE (v + 1) (by omega), off_succ H (v + 1), Nat.add_sub_cancel_left,
      csort_eq_rows, CycTrav.flatMap_range_drop_take (by omega), row_keyed]
    rfl

end GraphLinear.KernelMachine
