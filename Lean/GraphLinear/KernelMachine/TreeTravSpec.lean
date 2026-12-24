import GraphLinear.Forest.CanonTrav
import GraphLinear.Forest.Ranks
import GraphLinear.Forest.RootSet
import GraphLinear.KernelMachine.Functional
import GraphLinear.Routines.SortSpec

/-!
# The stable traversals of the decorated trees

The traversal `trav F k v` of the kernel encodings visits the children of a vertex in the order
of a stable sort by level rank. This module proves the facts about it that the machine needs:

* `pairwise_mergeSort_key`: a stable sort of a strictly increasing list by a key orders it by
  the key, equal keys in increasing order (`Routines.ByKey`);
* `travAux_trav`, `isCanonTrav_trav`: the traversal is canonical (`Forest.RForest.IsCanonTrav`),
  since sorting siblings by level rank sorts them by code
  (`Forest.RForest.pairwise_code_iff_levelRank`);
* `trav_full`: with the fuel `N`, the traversal at `v` is `v` followed by the traversals at its
  sorted children;
* `kids_eq_filter`: the sorted children of `v` are the block of the key `v + 1` in the indices
  sorted by level rank and then stably by parent number (`Routines.sortIdx`, `Routines.csort`);
* `length_flatten_trs`: the traversals of the trees at the core vertices list the vertices that
  lie in the core or have a parent, so their total length is the number of these vertices.
-/

namespace GraphLinear.KernelMachine

open Finset Decomp HEGraph Kernel Routines

namespace TreeTrav

/-- **A stable sort orders by the key, equal keys by their order.** -/
theorem pairwise_mergeSort_key {α β : Type*} [LinearOrder α] [LinearOrder β] (f : α → β)
    {l : List α} (hl : l.Pairwise (· < ·)) :
    (l.mergeSort fun a b => decide (f a ≤ f b)).Pairwise
      (fun a b => f a < f b ∨ (f a = f b ∧ a < b)) := by
  have trans : ∀ a b c : α, decide (f a ≤ f b) = true → decide (f b ≤ f c) = true →
      decide (f a ≤ f c) = true := fun a b c hab hbc => by
    simp only [decide_eq_true_eq] at *
    exact le_trans hab hbc
  have total : ∀ a b : α, (decide (f a ≤ f b) || decide (f b ≤ f a)) = true := fun a b => by
    simpa using le_total (f a) (f b)
  set M := l.mergeSort fun a b => decide (f a ≤ f b) with hM
  have hle : M.Pairwise (fun a b => f a ≤ f b) :=
    (List.pairwise_mergeSort trans total l).imp fun h => by simpa using h
  have hfil : ∀ c, M.filter (fun x => decide (f x = c)) =
      l.filter (fun x => decide (f x = c)) := by
    intro c
    have hpw : (l.filter fun x => decide (f x = c)).Pairwise
        (fun a b => decide (f a ≤ f b) = true) := by
      refine List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun {a b} ha hb _ => ?_)
        (List.pairwise_of_forall fun _ _ => trivial)
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      simp [ha.2, hb.2]
    have hsub := (List.sublist_mergeSort trans total hpw (List.filter_sublist (l := l))).filter
      (fun x => decide (f x = c))
    rw [List.filter_filter] at hsub
    simp only [Bool.and_self] at hsub
    refine (hsub.eq_of_length ?_).symm
    exact (((List.mergeSort_perm l _).filter _).length_eq).symm
  rw [List.pairwise_iff_forall_sublist]
  intro a b hab
  have h := List.pairwise_iff_forall_sublist.1 hle hab
  rcases lt_or_eq_of_le h with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have hs : List.Sublist [a, b] (l.filter fun x => decide (f x = f a)) := by
      rw [← hfil]
      have := hab.filter fun x => decide (f x = f a)
      simpa [h] using this
    exact List.pairwise_iff_forall_sublist.1 (hl.filter _) hs

/-- Two permutations of each other ordered by one key, equal keys in increasing order, are
equal. -/
theorem eq_of_byKey {key : ℕ → ℕ} {l l' : List ℕ} (h : l.Perm l')
    (hl : l.Pairwise (ByKey key (· < ·))) (hl' : l'.Pairwise (ByKey key (· < ·))) : l = l' :=
  List.Perm.eq_of_pairwise (le := ByKey key (· < ·))
    (fun a b _ _ h₁ h₂ => by unfold ByKey at h₁ h₂; omega) hl hl' h

variable {N : ℕ} (F : Forest.RForest N)

/-- The children of `v` in the order of the traversal. -/
def kids (v : Fin N) : List (Fin N) :=
  ((F.children v).sort (· ≤ ·)).mergeSort fun c d => decide (F.levelRank c ≤ F.levelRank d)

theorem trav_succ (k : ℕ) (v : Fin N) : trav F (k + 1) v = v :: (kids F v).flatMap (trav F k) :=
  rfl

theorem mem_kids {v c : Fin N} : c ∈ kids F v ↔ F.parent c = some v := by
  simp [kids]

theorem nodup_kids (v : Fin N) : (kids F v).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (Finset.sort_nodup _ _)

variable {F}

/-- The traversal does not depend on the fuel once the fuel exceeds the height. -/
theorem trav_eq_trav (hF : F.Acyclic) : ∀ (k k' : ℕ) (v : Fin N), N ≤ F.depth v + k →
    N ≤ F.depth v + k' → trav F k v = trav F k' v
  | 0, _, v, h, _ => absurd (Forest.RForest.depth_lt hF v) (by omega)
  | _ + 1, 0, v, _, h => absurd (Forest.RForest.depth_lt hF v) (by omega)
  | k + 1, k' + 1, v, h, h' => by
    rw [trav_succ, trav_succ]
    refine congrArg _ (List.flatMap_congr fun c hc => ?_)
    have hd := Forest.RForest.depth_of_parent hF ((mem_kids F).1 hc)
    exact trav_eq_trav hF k k' c (by omega) (by omega)

/-- **With full fuel, the traversal at `v` is `v` and the traversals at its sorted
children.** -/
theorem trav_full (hF : F.Acyclic) (v : Fin N) :
    trav F N v = v :: (kids F v).flatMap (trav F N) := by
  have hN : N = N - 1 + 1 := by have := v.pos; omega
  rw [congrArg (fun k => trav F k v) hN, trav_succ]
  refine congrArg _ (List.flatMap_congr fun c hc => ?_)
  have hd := Forest.RForest.depth_of_parent hF ((mem_kids F).1 hc)
  exact trav_eq_trav hF (N - 1) N c (by omega) (by omega)

theorem head_trav (k : ℕ) (v : Fin N) : ∃ l, trav F k v = v :: l := by
  cases k with
  | zero => exact ⟨[], rfl⟩
  | succ k => exact ⟨_, trav_succ F k v⟩

/-- **The traversal is canonical**, with enough fuel. -/
theorem travAux_trav (hF : F.Acyclic) : ∀ (k : ℕ) (v : Fin N), N ≤ F.depth v + k →
    F.travAux k v (trav F k v)
  | 0, v, h => absurd (Forest.RForest.depth_lt hF v) (by omega)
  | k + 1, v, h => by
    have hdep : ∀ c ∈ kids F v, F.depth c = F.depth v + 1 := fun c hc =>
      Forest.RForest.depth_of_parent hF ((mem_kids F).1 hc)
    refine ⟨kids F v, (kids F v).map (trav F k), nodup_kids F v,
      fun c => by rw [mem_kids, Forest.RForest.mem_children], ?_, ?_, ?_⟩
    · refine (Forest.RForest.pairwise_code_iff_levelRank hF _ fun c hc c' hc' => ?_).2 ?_
      · rw [hdep c hc, hdep c' hc']
      · rw [List.pairwise_map]
        exact (List.pairwise_mergeSort
          (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
          (fun a b => by simpa using le_total (F.levelRank a) (F.levelRank b)) _).imp
          fun h => by simpa using h
    · rw [List.forall₂_map_right_iff, List.forall₂_same]
      intro c hc
      exact travAux_trav hF k c (by have := hdep c hc; omega)
    · rw [trav_succ]
      rfl

/-- A parent pointer as a number is `v + 1` exactly at the parent `v`. -/
theorem elim_eq_succ_iff {o : Option (Fin N)} {v : Fin N} :
    (o.elim 0 fun u => u.val + 1) = v.val + 1 ↔ o = some v := by
  cases o with
  | none => simp
  | some u => simp [Fin.ext_iff]

/-- **The sorted children are a block of the stable sort**: the indices sorted by level rank
(below `K₂`), then stably by parent number, list the children of `v` as the block of the key
`v + 1`, in the order of the traversal. -/
theorem kids_eq_filter (v : Fin N) {K₂ : ℕ} (hK₂ : ∀ i < N, ext0 F.levelRank i < K₂) :
    (kids F v).map Fin.val = (sortIdx (ext0 F.levelRank) K₂ N).filter
      (fun i => ext0 (fun u => (F.parent u).elim 0 fun p => p.val + 1) i = v.val + 1) := by
  set S := (F.children v).sort (· ≤ ·) with hS
  have hSlt : (S.map Fin.val).Pairwise (· < ·) := by
    refine List.Pairwise.map (R := fun a b : Fin N => a < b) _ (fun a b h => h) ?_
    exact ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
      fun h => lt_of_le_of_ne h.1 h.2
  have hmap : (kids F v).map Fin.val =
      (S.map Fin.val).mergeSort fun a b => decide (ext0 F.levelRank a ≤ ext0 F.levelRank b) :=
    List.map_mergeSort fun a _ b _ => by simp [ext0_val]
  refine eq_of_byKey ?_ ?_ ((pairwise_sortIdx).filter _)
  · refine ((List.mergeSort_perm _ _).map Fin.val).trans ?_
    refine ((List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).map Fin.val_injective)
      (List.nodup_range.filter _)).2 fun x => ?_).trans ((sortIdx_perm hK₂).filter _).symm
    simp only [List.mem_map, Finset.mem_sort, Forest.RForest.mem_children, List.mem_filter,
      List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c.2, ?_⟩
      rw [ext0_val]
      exact elim_eq_succ_iff.2 hc
    · rintro ⟨hx, hp⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      rw [show x = (⟨x, hx⟩ : Fin N).val from rfl, ext0_val] at hp
      exact elim_eq_succ_iff.1 hp
  · rw [hmap]
    exact pairwise_mergeSort_key _ hSlt

open Structured.Incidence in
theorem length_flatMap_row (H : List (ℕ × ℕ)) :
    ∀ c, ((List.range c).flatMap (row H)).length = off H c
  | 0 => by simp [off]
  | c + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_row H c,
      off_succ]
    simp [deg]

open Structured.Incidence in
/-- The rows concatenated in key order hold the row of `c` at the offset of `c`. -/
theorem getElem?_flatMap_row {H : List (ℕ × ℕ)} {K c j : ℕ} (hc : c < K)
    (hj : j < deg H c) :
    ((List.range K).flatMap (row H))[off H c + j]? = (row H c)[j]? := by
  obtain ⟨d, rfl⟩ : ∃ d, K = c + (d + 1) := ⟨K - c - 1, by omega⟩
  rw [List.range_add, List.flatMap_append, List.range_succ_eq_map, List.map_cons,
    List.flatMap_cons, Nat.add_zero, ← List.append_assoc,
    List.getElem?_append_left
      (by rw [List.length_append, length_flatMap_row]; unfold deg at hj; omega),
    List.getElem?_append_right (by rw [length_flatMap_row]; omega), length_flatMap_row,
    Nat.add_sub_cancel_left]

end TreeTrav

open TreeTrav

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- **The stable traversal is canonical**: sorting the children by level rank visits them in
nondecreasing order of their codes (`RForest.pairwise_code_iff_levelRank`). -/
theorem isCanonTrav_trav (v : Fin n) :
    (decoForest G).IsCanonTrav v (trav (decoForest G) n v) :=
  travAux_trav (decoForest_acyclic G) n v (by omega)

/-- **The total length of the traversals**: the traversals of the trees at the core vertices
list exactly the vertices that lie in the core or have a parent in the decoration forest. -/
theorem length_flatten_trs :
    (trs G).flatten.length = #(univ.filter fun v => v ∈ core G ∨ dpar G v ≠ 0) := by
  have hF := decoForest_acyclic G
  have hroot : ∀ c ∈ core G, (decoForest G).parent c = none := fun c hc =>
    Forest.RForest.mem_roots.1 (by rw [decoForest_roots]; exact mem_union_left _ hc)
  have hlen : ∀ c, (trav (decoForest G) n c).length = #((decoForest G).desc c) := fun c => by
    obtain ⟨hnd, hmem, -⟩ := (isCanonTrav_trav G c).nodup_mem hF
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    rw [List.mem_toFinset, hmem]
  have hsum : (trs G).flatten.length = ∑ c ∈ core G, #((decoForest G).desc c) := by
    rw [List.length_flatten, trs, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, apply_ite List.length, List.length_map, List.length_nil]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr (by ext; simp) fun c _ => hlen c
  rw [hsum, ← Finset.card_biUnion fun c hc c' hc' hne =>
    Forest.RForest.disjoint_desc_of_roots hF (hroot c hc) (hroot c' hc') hne]
  congr 1
  ext x
  simp only [mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, hx⟩
    by_cases hxc : x ∈ core G
    · exact Or.inl hxc
    · refine Or.inr fun h0 => ?_
      have hp : (decoForest G).parent x = none := by
        cases hpx : (decoForest G).parent x with
        | none => rfl
        | some u => simp [dpar, hpx] at h0
      obtain ⟨p, hp', -⟩ := Forest.RForest.exists_parent_mem_desc hF hx
        (by rintro rfl; exact hxc hc)
      rw [hp] at hp'
      cases hp'
  · rintro (hx | hx)
    · exact ⟨x, hx, Forest.RForest.mem_desc_self x⟩
    · obtain ⟨w, hw⟩ : ∃ w, (decoForest G).parent x = some w := by
        cases hpx : (decoForest G).parent x with
        | none => simp [dpar, hpx] at hx
        | some u => exact ⟨u, rfl⟩
      have hd := (Forest.rootAt_parent_eq_some hw).2.2
      have hreach : ∃ c ∈ core G, (decoGraph G).Reachable x c := by
        by_contra hno
        rw [Forest.setDist_eq_zero_of_not_reachable hno] at hd
        exact Nat.not_lt_zero _ hd
      obtain ⟨c, hc, hxc⟩ := hreach
      refine ⟨c, hc, ?_⟩
      rw [decoForest, Forest.mem_desc_rootAt_iff (core_meets_decoGraph G) _ hc]
      exact hxc

end GraphLinear.KernelMachine
