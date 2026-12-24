import GraphLinear.Structured.IncidenceSpec
import GraphLinear.Lists.Multiset

/-!
# Stable counting sort: the functional specification

`csort key K l` is the stable sort of a list `l` of items by a key below `K`: the items of key
`0` in their order in `l`, then those of key `1`, and so on (`model def::input`: the counting
passes of the word RAM). It is characterized without reference to its definition:

* it is a permutation of `l` when all keys are below `K` (`csort_perm`);
* if `l` is ordered by a relation `r`, the result is ordered by key and, among equal keys, by
  `r` (`pairwise_csort`, with the order `ByKey key r`);
* a permutation of `l` ordered in this way is the result, when `r` is asymmetric
  (`eq_csort`).

`sortIdx key K N` sorts the indices `0, …, N - 1`: it is the unique permutation of
`List.range N` ordered by key with ties in increasing index order (`eq_sortIdx_iff`). The sorted
keys are the sorted multiset of keys (`map_csort`). Sorting by a second key after sorting by a
first key sorts by the pair in lexicographic order (`pairwise_csort_csort`), and in general a
radix sort by a list of keys sorts by the lexicographic order of the key tuples
(`pairwise_radix`).

The placement pass of the machine routine writes the items row by row, in the incidence-list
notation of `GraphLinear.Structured.IncidenceSpec` (`keyed`, `csort_eq_rows`, `eq_rows`).
-/

namespace GraphLinear.Routines

open Structured.Incidence

/-- The stable counting sort of `l` by `key`, for keys below `K`. -/
def csort (key : ℕ → ℕ) (K : ℕ) (l : List ℕ) : List ℕ :=
  (List.range K).flatMap fun c => l.filter fun x => key x = c

/-- The order of a stable sort by `key` of a list ordered by `r`: by key, and among equal keys
by `r`. -/
def ByKey (key : ℕ → ℕ) (r : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  key x < key y ∨ key x = key y ∧ r x y

variable {key : ℕ → ℕ} {K : ℕ} {l : List ℕ}

theorem csort_zero (key : ℕ → ℕ) (l : List ℕ) : csort key 0 l = [] := rfl

theorem csort_succ (key : ℕ → ℕ) (K : ℕ) (l : List ℕ) :
    csort key (K + 1) l = csort key K l ++ l.filter fun x => key x = K := by
  simp [csort, List.range_succ, List.flatMap_append]

@[simp] theorem mem_csort {x : ℕ} : x ∈ csort key K l ↔ x ∈ l ∧ key x < K := by
  simp [csort, and_comm]

theorem csort_perm_filter (key : ℕ → ℕ) (K : ℕ) (l : List ℕ) :
    (csort key K l).Perm (l.filter fun x => key x < K) := by
  induction K with
  | zero => simp [csort_zero]
  | succ K ih =>
    rw [csort_succ]
    refine (ih.append_right _).trans ?_
    have h := List.filter_append_perm (fun x => decide (key x < K))
      (l.filter fun x => key x < K + 1)
    rw [List.filter_filter, List.filter_filter] at h
    refine List.Perm.trans ?_ h
    refine List.Perm.append (List.Perm.of_eq (List.filter_congr fun x _ => ?_))
      (List.Perm.of_eq (List.filter_congr fun x _ => ?_))
    · by_cases h : key x < K <;> simp [h]; omega
    · by_cases h : key x < K <;> simp [h] <;> omega

/-- With all keys below `K` the sort is a permutation. -/
theorem csort_perm (h : ∀ x ∈ l, key x < K) : (csort key K l).Perm l := by
  refine (csort_perm_filter key K l).trans (List.Perm.of_eq ?_)
  exact List.filter_eq_self.2 fun x hx => by simpa using h x hx

theorem length_csort (h : ∀ x ∈ l, key x < K) : (csort key K l).length = l.length :=
  (csort_perm h).length_eq

/-- **Sorted and stable.** If `l` is ordered by `r`, the sort is ordered by key and, among equal
keys, by `r`. -/
theorem pairwise_csort {r : ℕ → ℕ → Prop} (h : l.Pairwise r) :
    (csort key K l).Pairwise (ByKey key r) := by
  rw [csort, List.pairwise_flatMap]
  refine ⟨fun c _ => ?_, List.pairwise_lt_range.imp fun hcd x hx y hy => ?_⟩
  · refine (List.Pairwise.and_mem.1 (h.filter _)).imp fun ⟨hx, hy, hr⟩ => Or.inr ⟨?_, hr⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    rw [hx.2, hy.2]
  · simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    exact Or.inl (by omega)

theorem ByKey.not_symm {r : ℕ → ℕ → Prop} (hr : ∀ x y, r x y → ¬ r y x) {x y : ℕ}
    (h₁ : ByKey key r x y) (h₂ : ByKey key r y x) : False := by
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂'⟩
  · omega
  · omega
  · omega
  · exact hr x y h₁' h₂'

/-- **Uniqueness.** For an asymmetric `r` and a list `l` ordered by `r`, the permutation of `l`
ordered by `ByKey key r` is the sort. -/
theorem eq_csort {r : ℕ → ℕ → Prop} (hr : ∀ x y, r x y → ¬ r y x) (hl : l.Pairwise r)
    (hK : ∀ x ∈ l, key x < K) {l' : List ℕ} (hp : l'.Perm l)
    (hs : l'.Pairwise (ByKey key r)) : l' = csort key K l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (ByKey.not_symm hr h₁ h₂).elim) hs
    (pairwise_csort hl) (hp.trans (csort_perm hK).symm)

/-- **Stability.** The items of one key keep their order. -/
theorem filter_csort {c : ℕ} (hc : c < K) :
    (csort key K l).filter (fun x => key x = c) = l.filter fun x => key x = c := by
  induction K with
  | zero => omega
  | succ K ih =>
    rw [csort_succ, List.filter_append, List.filter_filter]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
    · rw [ih hc]
      conv_rhs => rw [← List.append_nil (List.filter _ l)]
      congr 1
      exact List.filter_eq_nil_iff.2 fun x _ => by simp; omega
    · rw [List.filter_eq_nil_iff.2 fun x hx => by simp at hx ⊢; omega, List.nil_append]
      exact List.filter_congr fun x _ => by simp

/-- The sorted keys are the sorted multiset of the keys. -/
theorem map_csort (h : ∀ x ∈ l, key x < K) :
    (csort key K l).map key = Lists.msetSort (l.map key) := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂) ?_
    (Lists.msetSort_sorted _) (((csort_perm h).map key).trans (Lists.msetSort_perm _).symm)
  have := pairwise_csort (key := key) (K := K) (List.pairwise_of_forall (l := l)
    (R := fun _ _ => True) fun _ _ => trivial)
  rw [List.pairwise_map]
  exact this.imp fun h => by rcases h with h | ⟨h, -⟩ <;> omega

/-! ### Sorting the indices -/

/-- The indices `0, …, N - 1` sorted stably by `key`. -/
def sortIdx (key : ℕ → ℕ) (K N : ℕ) : List ℕ := csort key K (List.range N)

variable {N : ℕ}

theorem sortIdx_perm (h : ∀ i < N, key i < K) : (sortIdx key K N).Perm (List.range N) :=
  csort_perm fun x hx => h x (List.mem_range.1 hx)

theorem pairwise_sortIdx : (sortIdx key K N).Pairwise (ByKey key (· < ·)) :=
  pairwise_csort List.pairwise_lt_range

theorem length_sortIdx (h : ∀ i < N, key i < K) : (sortIdx key K N).length = N := by
  rw [(sortIdx_perm h).length_eq, List.length_range]

theorem nodup_sortIdx (h : ∀ i < N, key i < K) : (sortIdx key K N).Nodup :=
  (sortIdx_perm h).nodup_iff.2 List.nodup_range

/-- **Characterization of the index sort.** With all keys below `K`, a list is the sorted list
of indices iff it is a permutation of `0, …, N - 1` ordered by key, ties in increasing index
order. -/
theorem eq_sortIdx_iff (h : ∀ i < N, key i < K) {l' : List ℕ} :
    l' = sortIdx key K N ↔ l'.Perm (List.range N) ∧ l'.Pairwise (ByKey key (· < ·)) := by
  constructor
  · rintro rfl
    exact ⟨sortIdx_perm h, pairwise_sortIdx⟩
  · rintro ⟨hp, hs⟩
    exact eq_csort (fun x y h₁ h₂ => by omega) List.pairwise_lt_range
      (fun x hx => h x (List.mem_range.1 hx)) hp hs

/-! ### Radix sorts -/

/-- **Two keys.** Sorting by `k₂` and then by `k₁` orders by `k₁`, then by `k₂`, then by the
order of the input. -/
theorem pairwise_csort_csort {k₁ k₂ : ℕ → ℕ} {K₁ K₂ : ℕ} {r : ℕ → ℕ → Prop} (h : l.Pairwise r) :
    (csort k₁ K₁ (csort k₂ K₂ l)).Pairwise (ByKey k₁ (ByKey k₂ r)) :=
  pairwise_csort (pairwise_csort h)

/-- The radix sort by a list of keys with their bounds, the last key first. -/
def radix (ks : List ((ℕ → ℕ) × ℕ)) (l : List ℕ) : List ℕ :=
  ks.foldr (fun k acc => csort k.1 k.2 acc) l

/-- The lexicographic order of the key tuples, ties broken by `r`. -/
def ByKeys (ks : List ((ℕ → ℕ) × ℕ)) (r : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  ks.map (fun k => k.1 x) < ks.map (fun k => k.1 y) ∨
    ks.map (fun k => k.1 x) = ks.map (fun k => k.1 y) ∧ r x y

theorem radix_perm {ks : List ((ℕ → ℕ) × ℕ)} (h : ∀ k ∈ ks, ∀ x ∈ l, k.1 x < k.2) :
    (radix ks l).Perm l := by
  induction ks with
  | nil => exact List.Perm.refl l
  | cons k ks ih =>
    have ih := ih fun k' hk' => h k' (by simp [hk'])
    exact (csort_perm fun x hx => h k (by simp) x (ih.mem_iff.1 hx)).trans ih

/-- **Radix sort.** The radix sort of a list ordered by `r` is ordered by the lexicographic
order of the key tuples, ties broken by `r`. -/
theorem pairwise_radix {ks : List ((ℕ → ℕ) × ℕ)} {r : ℕ → ℕ → Prop} (h : l.Pairwise r) :
    (radix ks l).Pairwise (ByKeys ks r) := by
  induction ks with
  | nil => exact h.imp fun hr => Or.inr ⟨rfl, hr⟩
  | cons k ks ih =>
    refine (pairwise_csort ih).imp fun hxy => ?_
    simp only [ByKeys, List.map_cons, List.cons_lt_cons_iff, List.cons.injEq] at hxy ⊢
    rcases hxy with hxy | ⟨he, hxy | ⟨he', hr⟩⟩
    · exact Or.inl (Or.inl hxy)
    · exact Or.inl (Or.inr ⟨he, hxy⟩)
    · exact Or.inr ⟨⟨he, he'⟩, hr⟩

/-! ### Rows -/

/-- The items of `l` as incidences `(key, item)`: the row of `c` lists the items of key `c`. -/
def keyed (key : ℕ → ℕ) (l : List ℕ) : List (ℕ × ℕ) := l.map fun x => (key x, x)

theorem row_keyed (key : ℕ → ℕ) (l : List ℕ) (c : ℕ) :
    row (keyed key l) c = l.filter fun x => key x = c := by
  simp only [row, keyed, List.filter_map, List.map_map]
  conv_rhs => rw [← List.map_id (List.filter _ l)]
  rfl

theorem keyed_take (key : ℕ → ℕ) (l : List ℕ) (i : ℕ) :
    keyed key (l.take i) = (keyed key l).take i := by
  simp [keyed, List.map_take]

theorem length_keyed (key : ℕ → ℕ) (l : List ℕ) : (keyed key l).length = l.length := by
  simp [keyed]

theorem csort_eq_rows (key : ℕ → ℕ) (K : ℕ) (l : List ℕ) :
    csort key K l = (List.range K).flatMap (row (keyed key l)) := by
  rw [csort]
  congr 1
  funext c
  rw [row_keyed]

/-- A list of the length of `H` that holds the row of every `v < K` at its offset is the
concatenation of the rows. -/
theorem eq_rows {H : List (ℕ × ℕ)} {N : List ℕ} (hH : ∀ p ∈ H, p.1 < K)
    (hN : N.length = H.length)
    (hrows : ∀ v < K, ∀ k < deg H v, N[off H v + k]? = (row H v)[k]?) :
    N = (List.range K).flatMap (row H) := by
  have hK : ∀ K' ≤ K, N.take (off H K') = (List.range K').flatMap (row H) := by
    intro K' hK'
    induction K' with
    | zero => simp
    | succ K' ih =>
      rw [off_succ, List.take_add, ih (by omega), List.range_succ, List.flatMap_append,
        List.flatMap_singleton]
      congr 1
      refine List.ext_getElem? fun k => ?_
      rw [List.getElem?_take, List.getElem?_drop]
      split_ifs with hk
      · exact hrows K' (by omega) k hk
      · exact (List.getElem?_eq_none (by simp only [deg] at hk; omega)).symm
  have := hK K le_rfl
  rwa [off_eq_length hH, ← hN, List.take_length] at this

end GraphLinear.Routines
