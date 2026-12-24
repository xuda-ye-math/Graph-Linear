import GraphLinear.Forest.Code
import Mathlib.Data.Finset.Sort

/-!
# The order of codes

Codes are prefix free, so two distinct codes are decided inside both of them: whatever follows
them does not matter (`IsCode.append_lt_append_iff`). Hence lists of codes of one length compare
as their concatenations, and nodes with one mark and the same number of children compare as their
sorted child codes (`node_lt_node_iff`, records lem::forest).

The second part transports lexicographic comparisons along two keys that induce the same strict
order on the elements involved, and sorts multisets through a list of elements sorted by a key.
-/

namespace GraphLinear.Forest

/-! ### Distinct codes are decided inside the codes -/

/-- When neither list is a prefix of the other, the tails do not matter. -/
theorem append_lt_append_iff_of_not_prefix {α : Type*} [LT α] :
    ∀ {c c' : List α} (l l' : List α), ¬ c <+: c' → ¬ c' <+: c → (c ++ l < c' ++ l' ↔ c < c')
  | [], _, _, _, h, _ => absurd List.nil_prefix h
  | _ :: _, [], _, _, _, h' => absurd List.nil_prefix h'
  | a :: c, b :: c', l, l', h, h' => by
    simp only [List.cons_append, List.cons_lt_cons_iff]
    by_cases hab : a = b
    · subst hab
      rw [append_lt_append_iff_of_not_prefix l l' (fun hp => h ((List.prefix_cons_inj a).2 hp))
        (fun hp => h' ((List.prefix_cons_inj a).2 hp))]
    · simp [hab]

/-- A code that is a prefix of a code is that code. -/
theorem IsCode.eq_of_prefix {c c' : List ℕ} (hc : IsCode c) (hc' : IsCode c') (h : c <+: c') :
    c = c' := by
  obtain ⟨t, rfl⟩ := h
  exact (hc.append_inj hc' (l := t) (l' := []) (by simp)).1

/-- Distinct codes are decided inside the codes: the tails do not matter. -/
theorem IsCode.append_lt_append_iff {c c' l l' : List ℕ} (hc : IsCode c) (hc' : IsCode c')
    (hne : c ≠ c') : c ++ l < c' ++ l' ↔ c < c' :=
  append_lt_append_iff_of_not_prefix l l' (fun h => hne (hc.eq_of_prefix hc' h))
    (fun h => hne (hc'.eq_of_prefix hc h).symm)

/-- A common prefix does not matter. -/
theorem append_lt_append_left_iff {α : Type*} [LT α] [Std.Irrefl (· < · : α → α → Prop)] :
    ∀ (c : List α) {l l' : List α}, c ++ l < c ++ l' ↔ l < l'
  | [], _, _ => Iff.rfl
  | a :: c, l, l' => by
    simp only [List.cons_append, List.cons_lt_cons_iff, irrefl a, false_or, true_and]
    exact append_lt_append_left_iff c

/-- Lists of codes of one length compare as their concatenations. -/
theorem flatten_lt_flatten_iff :
    ∀ {L L' : List (List ℕ)}, (∀ c ∈ L, IsCode c) → (∀ c ∈ L', IsCode c) →
      L.length = L'.length → (L.flatten < L'.flatten ↔ L < L')
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | c :: L, c' :: L', hL, hL', h => by
    simp only [List.flatten_cons, List.cons_lt_cons_iff]
    have hc := hL c (by simp)
    have hc' := hL' c' (by simp)
    by_cases hcc : c = c'
    · subst hcc
      rw [append_lt_append_left_iff, flatten_lt_flatten_iff (fun d hd => hL d (by simp [hd]))
        (fun d hd => hL' d (by simp [hd])) (by simpa using h)]
      simp
    · rw [hc.append_lt_append_iff hc' hcc]
      simp [hcc]

/-- For one mark and the same number of children, nodes compare as their sorted child codes. -/
theorem node_lt_node_iff {m : ℕ} {cs cs' : Multiset (List ℕ)} (hcs : ∀ c ∈ cs, IsCode c)
    (hcs' : ∀ c ∈ cs', IsCode c) (hcard : Multiset.card cs = Multiset.card cs') :
    node m cs < node m cs' ↔ cs.sort (· ≤ ·) < cs'.sort (· ≤ ·) := by
  rw [node, node, hcard]
  simp only [List.cons_lt_cons_iff, lt_irrefl, true_and, false_or]
  exact flatten_lt_flatten_iff (fun c hc => hcs c ((Multiset.mem_sort _).1 hc))
    (fun c hc => hcs' c ((Multiset.mem_sort _).1 hc)) (by simp [hcard])

/-! ### Comparing along two keys with the same order -/

section Keys

variable {α β γ : Type*} [LinearOrder β] [LinearOrder γ]

/-- Two keys with the same strict order on `S` have the same equalities on `S`. -/
theorem eq_iff_eq_of_lt_iff {f : α → β} {g : α → γ} {S : Set α}
    (h : ∀ x ∈ S, ∀ y ∈ S, f x < f y ↔ g x < g y) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    f x = f y ↔ g x = g y := by
  rw [← not_iff_not]
  change f x ≠ f y ↔ g x ≠ g y
  rw [ne_iff_lt_or_gt, ne_iff_lt_or_gt, h x hx y hy, h y hy x hx]

/-- Two keys with the same strict order on `S` give the same lexicographic order on lists of
elements of `S`. -/
theorem map_lt_map_iff_of_lt_iff {f : α → β} {g : α → γ} {S : Set α}
    (h : ∀ x ∈ S, ∀ y ∈ S, f x < f y ↔ g x < g y) :
    ∀ {l l' : List α}, (∀ x ∈ l, x ∈ S) → (∀ x ∈ l', x ∈ S) →
      (l.map f < l'.map f ↔ l.map g < l'.map g)
  | [], [], _, _ => by simp
  | [], _ :: _, _, _ => by simp [List.nil_lt_cons]
  | _ :: _, [], _, _ => by simp [List.not_lt_nil]
  | a :: l, b :: l', hl, hl' => by
    have ha : a ∈ S := hl a (by simp)
    have hb : b ∈ S := hl' b (by simp)
    simp only [List.map_cons, List.cons_lt_cons_iff]
    rw [h a ha b hb, eq_iff_eq_of_lt_iff h ha hb,
      map_lt_map_iff_of_lt_iff h (fun x hx => hl x (by simp [hx]))
        (fun x hx => hl' x (by simp [hx]))]

/-- Sorting the keys of a multiset: a list of its elements along which the keys are sorted gives
the sorted list of keys. -/
theorem sort_map_eq_map (f : α → β) {s : Multiset α} {l : List α} (hl : (l : Multiset α) = s)
    (hs : (l.map f).Pairwise (· ≤ ·)) : (s.map f).sort (· ≤ ·) = l.map f := by
  refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hs ?_
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← hl, Multiset.map_coe]

/-- Every finite set can be listed once along nondecreasing keys. -/
theorem exists_list_pairwise_map (s : Finset α) (f : α → β) :
    ∃ l : List α, (l : Multiset α) = s.val ∧ (l.map f).Pairwise (· ≤ ·) := by
  refine ⟨s.toList.mergeSort (fun a b => decide (f a ≤ f b)), ?_, ?_⟩
  · rw [Multiset.coe_eq_coe.2 (List.mergeSort_perm _ _), Finset.coe_toList]
  · rw [List.pairwise_map]
    refine (List.pairwise_mergeSort (fun a b c hab hbc => ?_) (fun a b => ?_) _).imp ?_
    · simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hab.trans hbc
    · simpa using le_total (f a) (f b)
    · intro a b hab
      simpa using hab

end Keys

end GraphLinear.Forest
