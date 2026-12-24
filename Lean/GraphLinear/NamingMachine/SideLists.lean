import GraphLinear.NamingMachine.ContractsSide
import GraphLinear.NamingMachine.Links

/-!
# The classes of a key on lists: block ends, prefixes and offsets

anchors def::sides, the rankings of a side on lists. For a key on a list of vertices, the class
of a value `k` (`cls`) and the number of entries below `k` (`below`). The rankings
`keyCellsL` are the nonempty classes in increasing order of the key (`keyCellsL_eq`); the block
ends of the stable index sort are the numbers `below (k + 1)` (`off_keyed_range`); the shortest
prefix by the size rule `reachL` keeps the nonempty classes `k` with `m · below k < N` and leaves
those with `N ≤ m · below k` (`reach_split`); the offsets of the classes are the partial sums of
their sizes (`cellOffs_map_cls`). The values of a side are read in `VS` from its start
(`getElem?_sideOrder`).
-/

namespace GraphLinear.NamingMachine.SideLists

open Finset Structured Routines GraphLinear.Refine
open Naming (sideOf sideSet)

variable {n : ℕ}

/-- The class of the key value `k` on the list `l`. -/
def cls (key : Fin n → ℕ) (l : List (Fin n)) (k : ℕ) : List (Fin n) :=
  l.filter fun x => key x = k

/-- The number of entries of `l` whose key is below `k`. -/
def below (key : Fin n → ℕ) (l : List (Fin n)) (k : ℕ) : ℕ :=
  (l.filter fun x => key x < k).length

variable {key : Fin n → ℕ} {l : List (Fin n)}

@[simp] theorem below_zero : below key l 0 = 0 := by simp [below]

theorem below_succ (k : ℕ) : below key l (k + 1) = below key l k + (cls key l k).length := by
  simp only [below, cls, ← List.countP_eq_length_filter]
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons, ih]
    rcases lt_trichotomy (key x) k with h | h | h
    · simp [h, show key x < k + 1 by omega, show key x ≠ k by omega]; omega
    · simp [h]; omega
    · simp [show ¬ key x < k by omega, show ¬ key x < k + 1 by omega,
        show key x ≠ k by omega]

theorem below_mono {k k' : ℕ} (h : k ≤ k') : below key l k ≤ below key l k' := by
  simp only [below, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun x _ hx => by simp at hx ⊢; omega

theorem below_le_length (k : ℕ) : below key l k ≤ l.length := List.length_filter_le _ _

/-- The rankings are the nonempty classes in increasing order of the key. -/
theorem keyCellsL_eq (K : ℕ) :
    keyCellsL key K l = ((List.range K).filter fun k => cls key l k ≠ []).map (cls key l) := by
  rw [keyCellsL, List.filter_map]
  rfl

/-- The shortest prefix by the size rule keeps the nonempty classes `k` with `m · below k < N`,
and the classes after it are those with `N ≤ m · below k`. -/
theorem reach_split (N m : ℕ) : ∀ (j s : ℕ),
    reachL N m (((List.range' s j).filter fun k => cls key l k ≠ []).map (cls key l))
        (below key l s) =
      ((List.range' s j).filter fun k => cls key l k ≠ [] ∧ ¬ N ≤ m * below key l k).map
        (cls key l) ∧
    (((List.range' s j).filter fun k => cls key l k ≠ []).map (cls key l)).drop
        (reachL N m (((List.range' s j).filter fun k => cls key l k ≠ []).map (cls key l))
          (below key l s)).length =
      ((List.range' s j).filter fun k => cls key l k ≠ [] ∧ N ≤ m * below key l k).map
        (cls key l)
  | 0, s => by simp [reachL]
  | j + 1, s => by
    obtain ⟨ih1, ih2⟩ := reach_split N m j (s + 1)
    have hge : ∀ k ∈ List.range' (s + 1) j, below key l s ≤ below key l k := fun k hk =>
      below_mono (by rw [List.mem_range'_1] at hk; omega)
    rw [List.range'_succ]
    by_cases hg : cls key l s = []
    · have hb : below key l (s + 1) = below key l s := by rw [below_succ, hg]; rfl
      rw [hb] at ih1 ih2
      simp only [List.filter_cons, hg, ne_eq, not_true_eq_false, decide_false, false_and,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨ih1, ih2⟩
    · have hb : below key l (s + 1) = below key l s + (cls key l s).length := below_succ s
      by_cases hN : N ≤ m * below key l s
      · have e1 : ((List.range' (s + 1) j).filter fun k =>
            cls key l k ≠ [] ∧ ¬ N ≤ m * below key l k) = [] :=
          List.filter_eq_nil_iff.2 fun k hk => by
            have := Nat.mul_le_mul_left m (hge k hk)
            simp only [decide_eq_true_eq, not_and, not_not]
            intro _; omega
        have e2 : ((List.range' (s + 1) j).filter fun k =>
            cls key l k ≠ [] ∧ N ≤ m * below key l k) =
            (List.range' (s + 1) j).filter fun k => cls key l k ≠ [] :=
          List.filter_congr fun k hk => by
            have := Nat.mul_le_mul_left m (hge k hk)
            simp only [decide_eq_decide]
            constructor
            · exact fun h => h.1
            · exact fun h => ⟨h, by omega⟩
        simp only [ne_eq] at e1 e2 ih1 ih2 ⊢
        simp only [List.filter_cons, hg, hN, not_false_eq_true, decide_true, and_self,
          not_true_eq_false, and_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, reachL, e1, List.map_nil, List.length_nil, List.drop_zero, e2]
      · rw [hb] at ih1 ih2
        rw [ih1] at ih2
        simp only [ne_eq] at ih1 ih2 ⊢
        simp only [List.filter_cons, hg, hN, not_false_eq_true, decide_true, and_self,
          ↓reduceIte, and_false, decide_false, Bool.false_eq_true, List.map_cons, reachL,
          List.length_cons, List.drop_succ_cons, ih1, true_and]
        exact ih2

/-- `reachL` is a prefix of its list. -/
theorem reachL_prefix (N m : ℕ) : ∀ (ls : CellsL n) (acc : ℕ), reachL N m ls acc <+: ls
  | [], _ => List.prefix_refl _
  | C :: Cs, acc => by
    unfold reachL
    split_ifs
    · exact List.nil_prefix
    · obtain ⟨t, ht⟩ := reachL_prefix N m Cs (acc + C.length)
      exact ⟨t, by rw [List.cons_append, ht]⟩

/-- The offsets of a list of classes are the partial sums of their sizes. -/
theorem cellOffs_map_cls (ks : List ℕ) (i : ℕ) :
    cellOffs (ks.map (cls key l)) i = ((ks.map fun k => (cls key l k).length).take i).sum := by
  simp [cellOffs, offs, List.map_map, Function.comp_def]

/-- Classes of distinct values have no common vertex. -/
theorem wf_map_cls {ks : List ℕ} (hl : l.Nodup) (hks : ks.Nodup) : WF (ks.map (cls key l)) := by
  unfold WF
  rw [List.nodup_flatten]
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
    exact hl.filter _
  · rw [List.pairwise_map]
    refine hks.imp fun {k k'} hkk => ?_
    rw [List.disjoint_left]
    intro x hx hx'
    simp only [cls, List.mem_filter, decide_eq_true_eq] at hx hx'
    exact hkk (hx.2.symm.trans hx'.2)

/-- The vertices of a list of cells. -/
theorem verts_toCells (ls : CellsL n) : Naming.verts (toCells ls) = ls.flatten.toFinset := by
  ext x
  simp [Naming.mem_verts, toCells, List.mem_flatten]

/-- The size of the class `k` is the number of indices of the key `k`. -/
theorem length_filter_range_key (k : ℕ) :
    ((List.range l.length).filter fun i => (l.map key).getD i 0 = k).length =
      (cls key l k).length := by
  have h := map_getD_filter_range key key (fun c => decide (c = k)) l
  have h2 := congrArg List.length h
  simp only [List.length_map] at h2
  exact h2

/-- **The block ends of the index sort**: the offsets of the keyed indices are the numbers of
entries below a key. -/
theorem off_keyed_range (k : ℕ) :
    Incidence.off (keyed (fun i => (l.map key).getD i 0) (List.range l.length)) k =
      below key l k := by
  induction k with
  | zero => simp [Incidence.off]
  | succ k ih =>
    rw [Incidence.off_succ, ih, below_succ, Incidence.deg, row_keyed, length_filter_range_key]

/-- The values of side `i` are read in `VS` from the start of the side. -/
theorem getElem?_sideOrder (X : Graph n) {i j : ℕ} (hi : i < 2)
    (hl : j < (sideList X i).length) :
    (sideOrder X)[sideStart X i + j]? = some ((sideList X i)[j]).val := by
  have h0 := length_sideList X 0
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [sideOrder, List.getElem?_map, sideStart, ↓reduceIte, Nat.zero_add]
    rw [List.getElem?_append_left hl, List.getElem?_eq_getElem hl]
    rfl
  · simp only [sideOrder, List.getElem?_map, sideStart, one_ne_zero, ↓reduceIte]
    rw [← h0, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hl]
    rfl

end GraphLinear.NamingMachine.SideLists
