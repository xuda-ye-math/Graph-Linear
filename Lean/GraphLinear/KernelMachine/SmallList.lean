import GraphLinear.Routines.ListFamily
import GraphLinear.Routines.SortSpec

/-!
# Runs of equal keys

A list read in order, with a key for every entry, splits into runs of consecutive entries with
the same key. `runHeads κ l p` lists the first entry of every run of `l`, when the entry before
`l` has the key `p`; `lastKey κ l p` is the key of the last entry (`p` for the empty list). A
single pass over a sorted list with one variable for the last key finds the run heads
(`runHeads_append_singleton`), and on a list made of groups with distinct constant keys the run
heads are the first entries of the nonempty groups (`runHeads_flatMap`).

The radix sort by two keys is such a list of groups (`csort_sortIdx_eq`), and in a list without
repetitions the entries before an entry `x` are the prefix up to `x` (`take_eq_of_getElem`).
-/

namespace GraphLinear.KernelMachine.SmallList

open Routines

variable (κ : ℕ → ℕ × ℕ)

/-- The first entries of the runs of equal keys of `l`, after an entry of key `p`. -/
def runHeads : List ℕ → ℕ × ℕ → List ℕ
  | [], _ => []
  | x :: xs, p => if κ x = p then runHeads xs p else x :: runHeads xs (κ x)

/-- The key of the last entry of `l`, and `p` for the empty list. -/
def lastKey (l : List ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (l.getLast?.map κ).getD p

@[simp] theorem runHeads_nil (p : ℕ × ℕ) : runHeads κ [] p = [] := rfl

@[simp] theorem lastKey_nil (p : ℕ × ℕ) : lastKey κ [] p = p := rfl

theorem lastKey_cons (x : ℕ) (xs : List ℕ) (p : ℕ × ℕ) :
    lastKey κ (x :: xs) p = lastKey κ xs (κ x) := by
  simp only [lastKey, List.getLast?_cons, Option.map_some, Option.getD_some]
  cases xs.getLast? <;> rfl

theorem lastKey_append_singleton (l : List ℕ) (x : ℕ) (p : ℕ × ℕ) :
    lastKey κ (l ++ [x]) p = κ x := by
  simp [lastKey]

theorem runHeads_append (l₁ l₂ : List ℕ) (p : ℕ × ℕ) :
    runHeads κ (l₁ ++ l₂) p = runHeads κ l₁ p ++ runHeads κ l₂ (lastKey κ l₁ p) := by
  induction l₁ generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, runHeads, lastKey_cons]
    split_ifs with h
    · rw [ih, h]
    · rw [ih, List.cons_append]

/-- **One step of the pass**: the next entry is a run head exactly when its key differs from the
last key. -/
theorem runHeads_append_singleton (l : List ℕ) (x : ℕ) (p : ℕ × ℕ) :
    runHeads κ (l ++ [x]) p =
      runHeads κ l p ++ if κ x = lastKey κ l p then [] else [x] := by
  rw [runHeads_append]
  simp only [runHeads]

theorem runHeads_sublist (l : List ℕ) (p : ℕ × ℕ) : (runHeads κ l p).Sublist l := by
  induction l generalizing p with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    simp only [runHeads]
    split_ifs
    · exact (ih p).cons x
    · exact (ih (κ x)).cons_cons x

theorem runHeads_self {l : List ℕ} {k : ℕ × ℕ} (hl : ∀ x ∈ l, κ x = k) : runHeads κ l k = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [runHeads, hl x List.mem_cons_self, ↓reduceIte]
    exact ih fun y hy => hl y (List.mem_cons_of_mem _ hy)

theorem lastKey_self {l : List ℕ} {k : ℕ × ℕ} (hl : ∀ x ∈ l, κ x = k) (p : ℕ × ℕ) :
    lastKey κ l p = if l = [] then p else k := by
  rcases List.eq_nil_or_concat l with rfl | ⟨L, x, rfl⟩
  · rfl
  · rw [List.concat_eq_append, lastKey_append_singleton, hl x (by simp)]
    simp

/-- The run heads of a run of key `k` after a different key: its first entry. -/
theorem runHeads_const {l : List ℕ} {k p : ℕ × ℕ} (hl : ∀ x ∈ l, κ x = k) (hp : p ≠ k) :
    runHeads κ l p = l.head?.toList := by
  cases l with
  | nil => rfl
  | cons x xs =>
    have hx := hl x List.mem_cons_self
    simp only [runHeads, hx, Ne.symm hp, ↓reduceIte, List.head?_cons, Option.toList_some]
    rw [runHeads_self κ fun y hy => hl y (List.mem_cons_of_mem _ hy)]

/-- **The run heads of a list of groups**: for groups with constant and distinct keys, all
different from the key `p` before the list, the run heads are the first entries of the nonempty
groups. -/
theorem runHeads_flatMap {ι : Type*} (I : List ι) (g : ι → List ℕ) (key : ι → ℕ × ℕ)
    (hg : ∀ i ∈ I, ∀ x ∈ g i, κ x = key i) (hnd : (I.map key).Nodup) (p : ℕ × ℕ)
    (hp : ∀ i ∈ I, key i ≠ p) :
    runHeads κ (I.flatMap g) p = I.flatMap fun i => (g i).head?.toList := by
  induction I generalizing p with
  | nil => rfl
  | cons i I ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have hgi : ∀ x ∈ g i, κ x = key i := hg i List.mem_cons_self
    rw [List.flatMap_cons, List.flatMap_cons, runHeads_append,
      runHeads_const κ hgi (Ne.symm (hp i List.mem_cons_self)), lastKey_self κ hgi]
    congr 1
    refine ih (fun j hj => hg j (List.mem_cons_of_mem _ hj)) hnd.2 _ fun j hj => ?_
    split_ifs
    · exact hp j (List.mem_cons_of_mem _ hj)
    · exact fun e => hnd.1 (e ▸ List.mem_map_of_mem hj)

/-- The pairs `(a, b)` with `a < K₁` and `b < K₂`, in lexicographic order. -/
def pairs (K₁ K₂ : ℕ) : List (ℕ × ℕ) := (List.range K₁).flatMap fun a => (List.range K₂).map (a, ·)

theorem nodup_pairs (K₁ K₂ : ℕ) : (pairs K₁ K₂).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun a _ => (List.nodup_range).map fun b c h => by
    simpa using h, (List.nodup_range).imp fun {a a'} hne => ?_⟩
  refine List.disjoint_left.2 fun ab h1 h2 => hne ?_
  simp only [List.mem_map] at h1 h2
  obtain ⟨b, -, rfl⟩ := h1
  obtain ⟨b', -, e⟩ := h2
  exact (Prod.mk.inj e).1.symm

theorem mem_pairs {K₁ K₂ : ℕ} {ab : ℕ × ℕ} : ab ∈ pairs K₁ K₂ ↔ ab.1 < K₁ ∧ ab.2 < K₂ := by
  obtain ⟨a, b⟩ := ab
  simp [pairs]

theorem pairs_succ (K₁ K₂ : ℕ) :
    pairs (K₁ + 1) K₂ = pairs K₁ K₂ ++ (List.range K₂).map (K₁, ·) := by
  simp [pairs, List.range_succ, List.flatMap_append]

/-- The pairs of a first key `x` start with `(x, 0)`. -/
theorem pairs_split {x K₁ : ℕ} (hx : x < K₁) (K₂ : ℕ) :
    ∃ P, pairs K₁ (K₂ + 1) = pairs x (K₂ + 1) ++ (x, 0) :: P := by
  induction K₁ with
  | zero => omega
  | succ K ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
    · obtain ⟨P, hP⟩ := ih hx
      exact ⟨P ++ (List.range (K₂ + 1)).map (K, ·), by
        rw [pairs_succ, hP, List.append_assoc, List.cons_append]⟩
    · refine ⟨(List.range K₂).map fun b => (x, b + 1), ?_⟩
      rw [pairs_succ, List.range_succ_eq_map]
      simp

/-- A list of lists of length at most two flattens to at most twice its length. -/
theorem length_flatMap_le_two {f : ℕ → List ℕ} (hf : ∀ x, (f x).length ≤ 2) (l : List ℕ) :
    (l.flatMap f).length ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := hf x
    omega

/-- **The radix sort by two keys as a list of groups**: the indices below `N` with the keys
`(a, b)`, for the pairs `(a, b)` in lexicographic order. -/
theorem csort_sortIdx_eq (k₁ k₂ : ℕ → ℕ) (K₁ K₂ N : ℕ) :
    csort k₁ K₁ (sortIdx k₂ K₂ N) = (pairs K₁ K₂).flatMap fun ab =>
      (List.range N).filter fun e => k₁ e = ab.1 ∧ k₂ e = ab.2 := by
  simp only [csort, sortIdx, pairs, List.filter_flatMap, List.filter_filter, List.flatMap_assoc,
    List.flatMap_map]
  refine List.flatMap_congr fun a _ => List.flatMap_congr fun b _ => ?_
  refine List.filter_congr fun e _ => ?_
  simp

/-- In a list without repetitions, the entries before the entry `x` are those before its
occurrence. -/
theorem take_eq_of_getElem {X Y : List ℕ} {x p : ℕ} (hnd : (X ++ x :: Y).Nodup)
    (hp : p < (X ++ x :: Y).length) (hx : (X ++ x :: Y)[p] = x) : (X ++ x :: Y).take p = X := by
  have hq : X.length < (X ++ x :: Y).length := by simp
  have hx' : (X ++ x :: Y)[X.length] = x := by simp
  have e1 : p = X.length := (hnd.getElem_inj_iff (hi := hp) (hj := hq)).1 (hx.trans hx'.symm)
  subst e1
  simp

/-- A filter of `range N` that holds exactly at `x < N`. -/
theorem filter_range_eq_singleton {N x : ℕ} {q : ℕ → Prop} [DecidablePred q] (hx : x < N)
    (hq : ∀ e < N, q e ↔ e = x) : (List.range N).filter (fun e => q e) = [x] := by
  have h : (List.range N).filter (fun e => q e) = (List.range N).filter (fun e => e = x) :=
    List.filter_congr fun e he => by
      simp only [decide_eq_decide]
      exact hq e (List.mem_range.1 he)
  rw [h, Routines.filter_range_eq]
  simp [hx]

end GraphLinear.KernelMachine.SmallList
