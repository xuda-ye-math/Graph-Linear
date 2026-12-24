import GraphLinear.Canon.Action
import GraphLinear.Input.Spec
import GraphLinear.Structured.IncidenceGraph

/-!
# The canonical edge list of a relabelled graph

The output of the canonical part of the pilot is the sorted edge list `edgeWords (π • G)` of the
relabelled graph. On the machine it is computed from a stored edge list `es` of `G` and the
array `Π = [π 0, …, π (n - 1)]`: every edge `(u, v)` is renamed to `(π u, π v)`, oriented as
`(min, max)`, and the pairs are sorted lexicographically (`canonPairs`).

* `flat_canonPairs`: the words of the sorted renamed pairs, followed by the marker `n`, are
  `edgeWords (π • G)`;
* `edgeWords_inj`: the sorted edge list determines the graph, so comparing the canonical edge
  lists of two graphs compares their canonical forms.
-/

namespace GraphLinear.Pilot

open Input Structured Structured.Incidence

variable {n : ℕ}

/-- The lexicographic order of pairs, as a Boolean test. -/
def pairLe (p q : ℕ × ℕ) : Bool := decide (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2))

/-- The canonical pairs: every stored edge `(u, v)` renamed by `π` and oriented as
`(min, max)`, in lexicographic order. -/
def canonPairs (π : ℕ → ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (es.map fun e => (min (π e.1) (π e.2), max (π e.1) (π e.2))).mergeSort pairLe

/-- An array read as a map, with `0` out of range. -/
def arrFun (l : List ℕ) (v : ℕ) : ℕ := l.getD v 0

open Classical in
/-- The pairs `(a, b)` with `a < b` adjacent in `K`, in lexicographic order. -/
noncomputable def edgePairs (K : Graph n) : List (ℕ × ℕ) :=
  (List.finRange n).flatMap fun a => (List.finRange n).filterMap fun b =>
    if a < b ∧ K.Adj a b then some ((a : ℕ), (b : ℕ)) else none

theorem flat_cons (p : ℕ × ℕ) (l : List (ℕ × ℕ)) : flat (p :: l) = p.1 :: p.2 :: flat l := rfl

theorem flat_append (l l' : List (ℕ × ℕ)) : flat (l ++ l') = flat l ++ flat l' := by
  simp [flat, List.flatMap_append]

theorem flat_flatMap {α : Type*} (L : List α) (g : α → List (ℕ × ℕ)) :
    flat (L.flatMap g) = L.flatMap fun a => flat (g a) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, List.flatMap_cons, flat_append, ih]

theorem flat_filterMap_ite {β : Type*} (L : List β) (c : β → Prop) [DecidablePred c]
    (p : β → ℕ × ℕ) :
    flat (L.filterMap fun b => if c b then some (p b) else none) =
      L.flatMap fun b => if c b then [(p b).1, (p b).2] else [] := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.filterMap_cons, List.flatMap_cons]
    split_ifs with h <;> simp [flat_cons, ih]

/-- The edge words are the words of the edge pairs and the marker. -/
theorem edgeWords_eq (K : Graph n) : edgeWords K = flat (edgePairs K) ++ [n] := by
  classical
  unfold edgeWords edgePairs
  rw [flat_flatMap]
  congr 1
  congr 1
  funext a
  rw [flat_filterMap_ite]

/-- Two words per pair: the words determine the pairs. -/
theorem flat_inj : ∀ {l l' : List (ℕ × ℕ)}, flat l = flat l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [flat] at h
  | _ :: _, [], h => by simp [flat] at h
  | p :: l, p' :: l', h => by
    rw [flat_cons, flat_cons] at h
    simp only [List.cons.injEq] at h
    rw [flat_inj h.2.2, Prod.ext h.1 h.2.1]

theorem mem_edgePairs {K : Graph n} {a b : Fin n} :
    ((a : ℕ), (b : ℕ)) ∈ edgePairs K ↔ a < b ∧ K.Adj a b := by
  classical
  simp only [edgePairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', b', ⟨hlt, hadj⟩, ha, hb⟩
    obtain rfl := Fin.ext ha
    obtain rfl := Fin.ext hb
    exact ⟨hlt, hadj⟩
  · rintro ⟨hlt, hadj⟩
    exact ⟨a, b, ⟨hlt, hadj⟩, rfl, rfl⟩

/-- The sorted edge list determines the graph. -/
theorem edgeWords_inj {K K' : Graph n} (h : edgeWords K = edgeWords K') : K = K' := by
  rw [edgeWords_eq, edgeWords_eq] at h
  have hP := flat_inj (List.append_cancel_right h)
  have key : ∀ a b : Fin n, a < b → (K.Adj a b ↔ K'.Adj a b) := fun a b hab => by
    have h1 := (mem_edgePairs (K := K) (a := a) (b := b))
    have h2 := (mem_edgePairs (K := K') (a := a) (b := b))
    rw [hP] at h1
    rw [h1] at h2
    exact ⟨fun h' => (h2.1 ⟨hab, h'⟩).2, fun h' => (h2.2 ⟨hab, h'⟩).2⟩
  ext a b
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact key a b hab
  · simp
  · rw [K.adj_comm, K'.adj_comm]
    exact key b a hab

/-! ### Sorting the renamed edges -/

/-- The strict lexicographic order of pairs. -/
def LexLt (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

instance : Std.Irrefl LexLt := ⟨fun a h => by unfold LexLt at h; omega⟩

instance : Std.Antisymm LexLt := ⟨fun a b h₁ h₂ => by unfold LexLt at h₁ h₂; exfalso; omega⟩

theorem mem_edgePairs_iff {K : Graph n} {p : ℕ × ℕ} :
    p ∈ edgePairs K ↔ ∃ a b : Fin n, a < b ∧ K.Adj a b ∧ ((a : ℕ), (b : ℕ)) = p := by
  classical
  simp only [edgePairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨a, b, ⟨hlt, hadj⟩, rfl⟩
    exact ⟨a, b, hlt, hadj, rfl⟩
  · rintro ⟨a, b, hlt, hadj, rfl⟩
    exact ⟨a, b, ⟨hlt, hadj⟩, rfl⟩

/-- The edge pairs are strictly increasing. -/
theorem pairwise_edgePairs (K : Graph n) : (edgePairs K).Pairwise LexLt := by
  classical
  unfold edgePairs
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, (List.pairwise_lt_finRange n).imp fun {a a'} h x hx y hy => ?_⟩
  · rw [List.pairwise_filterMap]
    refine (List.pairwise_lt_finRange n).imp fun {b b'} h x hx y hy => ?_
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hx hy
    obtain ⟨-, rfl⟩ := hx
    obtain ⟨-, rfl⟩ := hy
    exact Or.inr ⟨rfl, h⟩
  · simp only [List.mem_filterMap, List.mem_finRange, true_and,
      Option.ite_none_right_eq_some, Option.some.injEq] at hx hy
    obtain ⟨b, -, rfl⟩ := hx
    obtain ⟨b', -, rfl⟩ := hy
    exact Or.inl h

theorem arrFun_permWords (π : Equiv.Perm (Fin n)) (v : Fin n) :
    arrFun (permWords π) v = π v := by
  simp [arrFun, permWords]

/-- The orientation of a renamed edge, as a map on unordered pairs. -/
def orient (π : Equiv.Perm (Fin n)) : Sym2 (Fin n) → ℕ × ℕ :=
  Sym2.lift ⟨fun u v => (min (π u : ℕ) (π v), max (π u : ℕ) (π v)), fun u v => by
    simp [min_comm, max_comm]⟩

theorem orient_mk (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    orient π s(u, v) = (min (π u : ℕ) (π v), max (π u : ℕ) (π v)) := rfl

theorem orient_injective (π : Equiv.Perm (Fin n)) : Function.Injective (orient π) := by
  intro e e' h
  induction e using Sym2.ind with
  | _ u v =>
  induction e' using Sym2.ind with
  | _ u' v' =>
  rw [orient_mk, orient_mk, Prod.mk.injEq] at h
  have key : ((π u : ℕ) = π u' ∧ (π v : ℕ) = π v') ∨ ((π u : ℕ) = π v' ∧ (π v : ℕ) = π u') := by
    omega
  rw [Sym2.eq_iff]
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨π.injective (Fin.ext h1), π.injective (Fin.ext h2)⟩
  · exact Or.inr ⟨π.injective (Fin.ext h1), π.injective (Fin.ext h2)⟩

/-- Sorting the renamed edges gives the edge pairs of the relabelled graph. -/
theorem canonPairs_eq {G : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList G es)
    (π : Equiv.Perm (Fin n)) :
    canonPairs (arrFun (permWords π)) (vals es) = edgePairs (π • G) := by
  have hmap : ((vals es).map fun e => (min (arrFun (permWords π) e.1) (arrFun (permWords π) e.2),
      max (arrFun (permWords π) e.1) (arrFun (permWords π) e.2))) =
      (es.map fun e => s(e.1, e.2)).map (orient π) := by
    simp only [vals, List.map_map]
    congr 1
    funext e
    simp [orient_mk, arrFun_permWords]
  have hnd : ((es.map fun e => s(e.1, e.2)).map (orient π)).Nodup :=
    hes.1.map (orient_injective π)
  have hmem : ∀ p, p ∈ (es.map fun e => s(e.1, e.2)).map (orient π) ↔ p ∈ edgePairs (π • G) := by
    intro p
    rw [mem_edgePairs_iff, List.map_map, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      have hadj : G.Adj e.1 e.2 :=
        (hes.2 s(e.1, e.2)).1 (List.mem_map.2 ⟨e, he, rfl⟩)
      have hadj' : (π • G).Adj (π e.1) (π e.2) := (smul_adj_apply π G _ _).2 hadj
      have hne : (π e.1 : ℕ) ≠ π e.2 := fun h => (π • G).ne_of_adj hadj' (Fin.ext h)
      show ∃ a b : Fin n, a < b ∧ (π • G).Adj a b ∧ ((a : ℕ), (b : ℕ)) = orient π s(e.1, e.2)
      rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨π e.1, π e.2, h, hadj', ?_⟩
        rw [orient_mk, Prod.mk.injEq]
        omega
      · refine ⟨π e.2, π e.1, h, hadj'.symm, ?_⟩
        rw [orient_mk, Prod.mk.injEq]
        omega
    · rintro ⟨a, b, hab, hadj, rfl⟩
      have hG : G.Adj (π⁻¹ a) (π⁻¹ b) := (smul_adj π G a b).1 hadj
      obtain ⟨e, he, hse⟩ := List.mem_map.1 ((hes.2 s(π⁻¹ a, π⁻¹ b)).2 hG)
      refine ⟨e, he, ?_⟩
      show orient π s(e.1, e.2) = ((a : ℕ), (b : ℕ))
      have hab' : (a : ℕ) < b := hab
      have h1 : π (π⁻¹ a) = a := π.apply_symm_apply a
      have h2 : π (π⁻¹ b) = b := π.apply_symm_apply b
      rw [hse, orient_mk, Prod.mk.injEq, h1, h2]
      omega
  unfold canonPairs
  rw [hmap]
  refine List.Pairwise.eq_of_mem_iff (r := LexLt) ?_ (pairwise_edgePairs _) fun p => ?_
  · have hs := List.pairwise_mergeSort (le := pairLe)
      (fun a b c hab hbc => by simp only [pairLe, decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [pairLe, Bool.or_eq_true, decide_eq_true_eq]; omega)
      ((es.map fun e => s(e.1, e.2)).map (orient π))
    have hnd' := (List.mergeSort_perm _ pairLe).nodup_iff.2 hnd
    refine (hs.and hnd').imp fun {x y} ⟨h1, h2⟩ => ?_
    simp only [pairLe, decide_eq_true_eq] at h1
    unfold LexLt
    have : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
      by_contra hc
      push Not at hc
      exact h2 (Prod.ext hc.1 hc.2)
    omega
  · rw [(List.mergeSort_perm _ pairLe).mem_iff, hmem]

/-- **The canonical edge list.** Sorting the renamed stored edges gives the sorted edge list
of the relabelled graph, without its marker. -/
theorem flat_canonPairs {G : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList G es)
    (π : Equiv.Perm (Fin n)) :
    flat (canonPairs (arrFun (permWords π)) (vals es)) ++ [n] = edgeWords (π • G) := by
  rw [canonPairs_eq hes π, edgeWords_eq]

theorem length_canonPairs (π : ℕ → ℕ) (es : List (ℕ × ℕ)) :
    (canonPairs π es).length = es.length := by
  simp [canonPairs, List.length_mergeSort]

theorem length_permWords (π : Fin n → Fin n) : (permWords π).length = n := by
  simp [permWords]

theorem lt_of_mem_permWords {π : Fin n → Fin n} {x : ℕ} (hx : x ∈ permWords π) : x < n := by
  simp only [permWords, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact (π i).2

end GraphLinear.Pilot
