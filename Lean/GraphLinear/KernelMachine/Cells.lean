import GraphLinear.KernelMachine.Branch
import GraphLinear.Kernel.Partition
import GraphLinear.Kernel.Parts
import GraphLinear.KernelMachine.Arcs
import GraphLinear.KernelMachine.Functional
import GraphLinear.Routines.CoreRun

/-!
# The kernel procedure on the machine: the cells of the branch

The kernel branch needs at most `(cS + 600) X + 3 (u + 1)² + locPeak u` free cells, where
`X = n + m + 1` and `u` is the number of ambiguous vertices (`capOf_stagesG_le`,
`capOf_stagesH_le`). The number of cells of a list of stages is at most the cells kept by its
stages plus a bound on their peaks (`capOf_le_keepOf_add`); the peaks are at most
`(cS + 512) X + 2 (u + 1)² + locPeak u`, and the kept cells at most `24 X + (u + 1)²`, by the
sizes of the objects of the kernel procedure:

* at most `2 m` kernel arcs and `2 n` internal vertices over all suppressed paths
  (`arcs_length_le_two_mul`, `ints_length_le`);
* at most `n` candidates, named and ambiguous vertices, branch vertices
  (`numCandidates_le`, `namedList_length_add_le`, `branchList_length_le`);
* the traversals of the decorated trees list every vertex at most once (`trs_length_le`);
* the parts of the pure cycles and of the free trees are disjoint (`card_cycPart_add_le`).
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input External Structured Structured.Incidence Decomp HEGraph Kernel
  Routines

namespace Cells

/-! ### The cells of a list of stages -/

/-- The cells needed by a list of stages are at most the cells kept by its stages plus a bound
on the peaks of its stages. -/
theorem capOf_le_keepOf_add {M : ℕ} :
    ∀ {Ss : List Stage}, (∀ S ∈ Ss, S.peak ≤ M) → capOf Ss ≤ keepOf Ss + M
  | [], _ => by simp [capOf]
  | S :: Ss, h => by
    have h1 := h S List.mem_cons_self
    have h2 := capOf_le_keepOf_add fun T hT => h T (List.mem_cons_of_mem _ hT)
    have e : keepOf (S :: Ss) = S.keep + keepOf Ss := by simp [keepOf]
    rw [capOf, e]
    omega

theorem keepOf_append (Ss Ts : List Stage) : keepOf (Ss ++ Ts) = keepOf Ss + keepOf Ts := by
  simp [keepOf]

/-- A list of distinct numbers below `N` has at most `N` entries. -/
theorem length_le_of_nodup {L : List ℕ} {N : ℕ} (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < N) :
    L.length ≤ N := by
  rw [← List.toFinset_card_of_nodup hnd]
  calc #L.toFinset ≤ #(range N) :=
        card_le_card fun x hx => mem_range.2 (hlt x (List.mem_toFinset.1 hx))
    _ = N := card_range N

/-- Lists of distinct numbers below `N`, indexed by distinct objects of which at most two
contain any given number, have total length at most `2 N`. -/
theorem length_flatten_le {α : Type*} [DecidableEq α] {l : List α} {f : α → List ℕ} {N : ℕ}
    (hl : l.Nodup) (hnd : ∀ c ∈ l, (f c).Nodup) (hlt : ∀ c ∈ l, ∀ x ∈ f c, x < N)
    (hfew : ∀ x, ∀ c ∈ l, x ∈ f c → ∃ a b, ∀ c' ∈ l, x ∈ f c' → c' = a ∨ c' = b) :
    (l.map f).flatten.length ≤ 2 * N := by
  set L := (l.map f).flatten with hL
  have hcount : ∀ x, L.count x ≤ 2 := by
    intro x
    rw [hL, List.count_flatten, List.map_map, ← List.sum_toFinset _ hl]
    by_cases hx : ∃ c ∈ l, x ∈ f c
    · obtain ⟨c, hc, hxc⟩ := hx
      obtain ⟨p, q, hpq⟩ := hfew x c hc hxc
      calc ∑ c ∈ l.toFinset, (List.count x ∘ f) c
          ≤ ∑ c ∈ l.toFinset, if c ∈ ({p, q} : Finset α) then 1 else 0 := by
            refine sum_le_sum fun c hc => ?_
            have hc' := List.mem_toFinset.1 hc
            have h1 : List.count x (f c) ≤ 1 := List.nodup_iff_count_le_one.1 (hnd c hc') x
            by_cases hxc : x ∈ f c
            · have : c ∈ ({p, q} : Finset α) := by
                rcases hpq c hc' hxc with rfl | rfl <;> simp
              simp only [Function.comp_apply, this, ite_true]
              exact h1
            · simp [List.count_eq_zero_of_not_mem hxc]
        _ = #(l.toFinset.filter (· ∈ ({p, q} : Finset α))) := by rw [sum_boole]; rfl
        _ ≤ #({p, q} : Finset α) := card_le_card fun c hc => (mem_filter.1 hc).2
        _ ≤ 2 := card_le_two
    · push Not at hx
      exact (sum_eq_zero fun c hc => List.count_eq_zero_of_not_mem
        (hx c (List.mem_toFinset.1 hc))).le.trans (by omega)
  have hlt' : ∀ x ∈ L, x < N := by
    intro x hx
    obtain ⟨_, hm, hx⟩ := List.mem_flatten.1 hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
    exact hlt c hc x hx
  rw [← List.sum_toFinset_count_eq_length]
  calc ∑ x ∈ L.toFinset, L.count x ≤ ∑ x ∈ L.toFinset, 2 := sum_le_sum fun x _ => hcount x
    _ = 2 * #L.toFinset := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * N := by
      refine Nat.mul_le_mul_left 2 ?_
      calc #L.toFinset ≤ #(range N) :=
            card_le_card fun x hx => mem_range.2 (hlt' x (List.mem_toFinset.1 hx))
        _ = N := card_range N

theorem sum_range_list (f : ℕ → ℕ) : ∀ N, ((List.range N).map f).sum = ∑ v ∈ range N, f v
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_list f N, sum_range_succ]
    simp

/-! ### The sizes of the objects of the kernel procedure -/

section Sizes

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- There are at most `2 m` kernel arcs. -/
theorem arcs_length_le_two_mul (es : List (Fin n × Fin n)) :
    (arcs G (rows es)).length ≤ 2 * es.length := by
  have hes2 : ∀ e ∈ vals es, e.1 < n ∧ e.2 < n := by
    intro e he
    simp only [vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  have hofs : Peel.ofs (rows es) n = 2 * es.length := by
    rw [rows, Peel.ofs_row, off_eq_length (fst_mem_half hes2), length_half]
    simp [vals]
  rw [← hofs, Peel.ofs, ← sum_range_list, arcs, List.length_flatMap]
  exact List.sum_le_sum fun v _ => List.length_filterMap_le _ _

/-- The lists of internal vertices of the suppressed paths have total length at most `2 n`:
an internal vertex lies on the paths of one kernel edge, read in two directions. -/
theorem ints_length_le (R : ℕ → List ℕ) {es : List (Fin n × Fin n)} (hR : R = rows es)
    (hes : IsEdgeList G es) : (ints G R).flatten.length ≤ 2 * n := by
  classical
  subst hR
  have hG := Peel.isRowsOf_row_half hes
  refine length_flatten_le (arcs_spec G hG).1
    (fun h _ => (interior_spec G h).1.map Fin.val_injective)
    (fun h _ x hx => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
      exact v.2) fun x h _ hx => ⟨h, (kernel G).opp h, fun h' _ hx' => ?_⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
  obtain ⟨v', hv', e⟩ := List.mem_map.1 hx'
  rw [Fin.ext e] at hv'
  exact interior_unique G hv hv'

/-- There are at most `n` candidates. -/
theorem numCandidates_le (ℓ : ℕ) : numCandidates G ℓ ≤ n :=
  calc numCandidates G ℓ ≤ Fintype.card (KVert G) := Finset.card_le_univ _
    _ ≤ #(core G) := card_kVert_le G
    _ ≤ n := by simpa using Finset.card_le_univ (core G)

/-- The branch list has at most `n` entries. -/
theorem branchList_length_le (loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k)) (ℓ : ℕ) :
    (branchList G loc ℓ).length ≤ n :=
  calc (branchList G loc ℓ).length ≤ Fintype.card (KVert G) :=
        (branchList_nodup G loc ℓ).1.length_le_card
    _ ≤ #(core G) := card_kVert_le G
    _ ≤ n := by simpa using Finset.card_le_univ (core G)

/-- The named and the ambiguous vertices are at most `n`. -/
theorem namedList_length_add_le (loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k)) (ℓ : ℕ) :
    (namedList G ℓ).length + numAmbiguous G ℓ ≤ n := by
  have h := branchList_length_le G loc ℓ
  rwa [branchList, List.length_append, qOrder, List.length_ofFn] at h

/-- The path list has at most as many entries as there are kernel arcs. -/
theorem pathList_length_le (R : ℕ → List ℕ) (B : List (KVert G)) :
    (pathList G R B).length ≤ (arcs G R).length := by
  rw [pathList, List.length_mergeSort]
  exact List.length_filter_le _ _

/-- The parts of the pure cycles and of the free trees are disjoint. -/
theorem card_cycPart_add_le : #(cycPart G) + #(freePart G) ≤ n := by
  have hd : Disjoint (cycPart G) (freePart G) := disjoint_left.2 fun v hc hf =>
    notMem_cycPart_of_isFreeVertex ((mem_freePart G).1 hf) hc
  rw [← card_union_of_disjoint hd]
  simpa using Finset.card_le_univ (cycPart G ∪ freePart G)

/-- The traversal of a subtree of an acyclic forest lists distinct vertices of the subtree. -/
theorem trav_nodup_subset {F : Forest.RForest n} (hF : F.Acyclic) :
    ∀ k v, (trav F k v).Nodup ∧ ∀ x ∈ trav F k v, x ∈ F.desc v
  | 0, v => ⟨List.nodup_singleton v, fun x hx => by
      have e : trav F 0 v = [v] := rfl
      rw [e, List.mem_singleton] at hx
      exact (Forest.RForest.mem_desc_iff_eq_or hF).2 (Or.inl hx)⟩
  | k + 1, v => by
    set cs := ((F.children v).sort (· ≤ ·)).mergeSort
      fun c d => decide (F.levelRank c ≤ F.levelRank d) with hcs
    have hperm : cs.Perm ((F.children v).sort (· ≤ ·)) := List.mergeSort_perm _ _
    have hcnd : cs.Nodup := hperm.nodup_iff.2 (Finset.sort_nodup _ _)
    have hcmem : ∀ c ∈ cs, F.parent c = some v := fun c hc =>
      Forest.RForest.mem_children.1 ((Finset.mem_sort _).1 (hperm.mem_iff.1 hc))
    have ih := trav_nodup_subset hF k
    have hsub : ∀ x ∈ cs.flatMap (trav F k), ∃ c ∈ cs, x ∈ F.desc c := by
      intro x hx
      obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.1 hx
      exact ⟨c, hc, (ih c).2 x hxc⟩
    have e : trav F (k + 1) v = v :: cs.flatMap (trav F k) := rfl
    rw [e]
    refine ⟨List.nodup_cons.2 ⟨fun hv => ?_, List.nodup_flatMap.2 ⟨fun c _ => (ih c).1, ?_⟩⟩,
      fun x hx => ?_⟩
    · obtain ⟨c, hc, hvc⟩ := hsub v hv
      exact Forest.RForest.parent_not_mem_desc hF (hcmem c hc) hvc
    · refine hcnd.pairwise_of_forall_ne fun c hc c' hc' hne => ?_
      have hd := Forest.RForest.disjoint_desc_of_parent hF (hcmem c hc) (hcmem c' hc') hne
      exact List.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hd ((ih c).2 x hx) ((ih c').2 x hx')
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact (Forest.RForest.mem_desc_iff_eq_or hF).2 (Or.inl rfl)
      · obtain ⟨c, hc, hxc⟩ := hsub x hx
        exact (Forest.RForest.mem_desc_iff_eq_or hF).2
          (Or.inr ⟨c, Forest.RForest.mem_children.2 (hcmem c hc), hxc⟩)

/-- The traversals of the decorated trees list every vertex at most once. -/
theorem trs_length_le : (trs G).flatten.length ≤ n := by
  classical
  have hT := trav_nodup_subset (decoForest_acyclic G) n
  refine length_le_of_nodup (List.nodup_flatten.2 ⟨fun l hl => ?_, ?_⟩) fun x hx => ?_
  · obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hl
    split_ifs
    · exact (hT v).1.map Fin.val_injective
    · exact List.nodup_nil
  · refine List.pairwise_ofFn.2 fun i j hij => ?_
    split_ifs with hi hj hj
    · refine List.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y', hy', e⟩ := List.mem_map.1 hx'
      rw [Fin.ext e] at hy'
      have h1 := (mem_desc_decoForest G hi y).1 ((hT i).2 y hy)
      have h2 := (mem_desc_decoForest G hj y).1 ((hT j).2 y hy')
      exact absurd (eq_of_eq_or_isAttachedAt hi hj h1 h2) (ne_of_lt hij)
    all_goals simp
  · obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
    obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hl
    split_ifs at hx
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact y.2
    · simp at hx

end Sizes

/-! ### The cells of the branch -/

section Branch

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {es : List (Fin n × Fin n)} {ℓ U : ℕ}
  {loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k)} {R : Procs} {W : Program} {A j cS : ℕ}
  {S : Program} {t a : ℕ}

/-- The peak of every stage of the branch is at most
`(cS + 512) X + 2 (u + 1)² + locPeak u`. -/
theorem peak_le {T : Stage}
    (hT : T ∈ frontStages G es ℓ R t a ++ backStages G es ℓ loc R W A j cS S t a) :
    T.peak ≤ (cS + 512) * (n + es.length + 1) + 2 * (numAmbiguous G ℓ + 1) ^ 2 +
      locPeak (numAmbiguous G ℓ) := by
  have hX : 512 * (n + es.length + 1) ≤ (cS + 512) * (n + es.length + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  revert T
  simp only [frontStages, backStages, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, decompose, leaves, firstTest,
    testStage, balls, seedNames, messages, colours, decoRanks, words, records, small, localStage,
    positions, treeTrav, pathSort, cycBlock, freeBlock, emit]
  rw [Nat.add_comm cS 512] at hX ⊢
  generalize (512 + cS) * (n + es.length + 1) = P at hX ⊢
  generalize (numAmbiguous G ℓ + 1) ^ 2 = Q
  omega

/-- The stages of the branch keep at most `24 X + (u + 1)²` cells. -/
theorem keepOf_le (hes : IsEdgeList G es) :
    keepOf (frontStages G es ℓ R t a) + keepOf (backStages G es ℓ loc R W A j cS S t a) ≤
      24 * (n + es.length + 1) + (numAmbiguous G ℓ + 1) ^ 2 := by
  have h1 := arcs_length_le_two_mul G es
  have h2 := ints_length_le G (rows es) rfl hes
  have h3 := numCandidates_le G ℓ
  have h4 := namedList_length_add_le G loc ℓ
  have h5 := branchList_length_le G loc ℓ
  have h6 := pathList_length_le G (rows es) (branchList G loc ℓ)
  have h7 := card_cycPart_add_le G
  have h8 := trs_length_le G
  have e : (numAmbiguous G ℓ + 1) ^ 2 = numAmbiguous G ℓ * numAmbiguous G ℓ +
      2 * numAmbiguous G ℓ + 1 := by ring
  simp only [keepOf, frontStages, backStages, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, decompose, leaves, firstTest, testStage, balls, seedNames, messages, colours,
    decoRanks, words, records, small, localStage, positions, treeTrav, pathSort, cycBlock,
    freeBlock, emit]
  rw [e]
  generalize numAmbiguous G ℓ * numAmbiguous G ℓ = Q
  omega

end Branch

end Cells

section Branch

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {es : List (Fin n × Fin n)} {ℓ U : ℕ}
  {loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k)} {R : Procs} {W : Program} {A j cS : ℕ}
  {S : Program} {t a : ℕ}

/-- **The cells of the branch**: linear in `n + m`, plus the table and the cells of the local
canonization. -/
theorem capOf_stagesG_le (hes : IsEdgeList G es) :
    capOf (stagesG G es ℓ loc R W A j cS S t a) ≤
      (cS + 600) * (n + es.length + 1) + 3 * (numAmbiguous G ℓ + 1) ^ 2 +
        locPeak (numAmbiguous G ℓ) := by
  have hc := Cells.capOf_le_keepOf_add (Ss := stagesG G es ℓ loc R W A j cS S t a)
    fun T hT => Cells.peak_le hT
  have hk := Cells.keepOf_le (ℓ := ℓ) (loc := loc) (R := R) (W := W) (A := A) (j := j) (cS := cS)
    (S := S) (t := t) (a := a) hes
  have e1 : keepOf (stagesG G es ℓ loc R W A j cS S t a) =
      keepOf (frontStages G es ℓ R t a) + keepOf (backStages G es ℓ loc R W A j cS S t a) :=
    Cells.keepOf_append _ _
  have e2 : (cS + 600) * (n + es.length + 1) =
      (512 + cS) * (n + es.length + 1) + 88 * (n + es.length + 1) := by ring
  rw [e1, Nat.add_comm cS 512] at hc
  rw [e2]
  generalize (512 + cS) * (n + es.length + 1) = P at hc ⊢
  generalize (numAmbiguous G ℓ + 1) ^ 2 = Q at hc hk ⊢
  omega

/-- The comparison mode needs the same number of cells. -/
theorem capOf_stagesH_le (hes : IsEdgeList G es) :
    capOf (stagesH G es ℓ U loc R W A j cS S t a) ≤
      (cS + 600) * (n + es.length + 1) + 3 * (numAmbiguous G ℓ + 1) ^ 2 +
        locPeak (numAmbiguous G ℓ) := by
  have hc := Cells.capOf_le_keepOf_add (Ss := stagesH G es ℓ U loc R W A j cS S t a)
    (M := (cS + 512) * (n + es.length + 1) + 2 * (numAmbiguous G ℓ + 1) ^ 2 +
      locPeak (numAmbiguous G ℓ)) fun T hT => by
    rcases List.mem_append.1 hT with hT | hT
    · exact Cells.peak_le
        (List.mem_append_left (backStages G es ℓ loc R W A j cS S t a) hT)
    · rcases List.mem_cons.1 hT with rfl | hT
      · exact Nat.zero_le _
      · exact Cells.peak_le (List.mem_append_right _ hT)
  have hk := Cells.keepOf_le (ℓ := ℓ) (loc := loc) (R := R) (W := W) (A := A) (j := j) (cS := cS)
    (S := S) (t := t) (a := a) hes
  have e1 : keepOf (stagesH G es ℓ U loc R W A j cS S t a) =
      keepOf (frontStages G es ℓ R t a) + keepOf (backStages G es ℓ loc R W A j cS S t a) := by
    rw [stagesH, Cells.keepOf_append]
    simp [keepOf, guardStage]
  have e2 : (cS + 600) * (n + es.length + 1) =
      (512 + cS) * (n + es.length + 1) + 88 * (n + es.length + 1) := by ring
  rw [e1, Nat.add_comm cS 512] at hc
  rw [e2]
  generalize (512 + cS) * (n + es.length + 1) = P at hc ⊢
  generalize (numAmbiguous G ℓ + 1) ^ 2 = Q at hc hk ⊢
  omega

end Branch

end GraphLinear.KernelMachine
