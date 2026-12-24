import GraphLinear.Structured.Example
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Incidence lists of an edge list

The functional specification of the compressed incidence lists built in
`GraphLinear.Structured.Incidence` (the first step of `model lem::exact_comparison` and of
`linear def::algorithm`).

An edge list `es` of pairs of vertices gives the list of its incidences `half es`: every edge
`(u, v)` gives the entry `v` in the row of `u` and then the entry `u` in the row of `v`. For a
list `hs` of incidences, `row hs v` lists the entries of the row of `v` in order, `deg hs v` is
their number and `off hs v = ∑_{u < v} deg hs u` is the offset of the row of `v` in the
concatenation of the rows. Then:

* `off hs n = hs.length` when all incidences start in `[n]` (`off_eq_length`), and the segments
  `[off hs v, off hs (v + 1))` of distinct vertices are disjoint (`seg_inj`);
* the degrees are the multiplicities of the vertices in the word list `flat es`
  (`deg_half`);
* placing the entry `y` at position `off H x + deg P x` of a list that holds the rows of a
  prefix `P` of `H` at the offsets of `H` gives the rows of `P ++ [(x, y)]` (`place_step`);
  this is the invariant of the filling pass.
-/

namespace GraphLinear.Structured.Incidence

/-- The incidences of an edge list: each edge `(u, v)` gives `(u, v)` and then `(v, u)`. -/
def half (es : List (ℕ × ℕ)) : List (ℕ × ℕ) := es.flatMap fun e => [(e.1, e.2), (e.2, e.1)]

/-- The row of `v`: the second components of the incidences at `v`, in order. -/
def row (hs : List (ℕ × ℕ)) (v : ℕ) : List ℕ := (hs.filter fun p => p.1 = v).map Prod.snd

/-- The number of incidences at `v`. -/
def deg (hs : List (ℕ × ℕ)) (v : ℕ) : ℕ := (row hs v).length

/-- The offset of the row of `v`: the number of incidences at vertices below `v`. -/
def off (hs : List (ℕ × ℕ)) (v : ℕ) : ℕ := ∑ u ∈ Finset.range v, deg hs u

/-! ### Rows and degrees -/

@[simp] theorem row_nil (v : ℕ) : row [] v = [] := rfl

theorem row_append (hs hs' : List (ℕ × ℕ)) (v : ℕ) :
    row (hs ++ hs') v = row hs v ++ row hs' v := by
  simp [row, List.filter_append]

theorem row_singleton (p : ℕ × ℕ) (v : ℕ) :
    row [p] v = if p.1 = v then [p.2] else [] := by
  by_cases h : p.1 = v <;> simp [row, h]

theorem deg_append (hs hs' : List (ℕ × ℕ)) (v : ℕ) :
    deg (hs ++ hs') v = deg hs v + deg hs' v := by
  simp [deg, row_append]

theorem deg_singleton (p : ℕ × ℕ) (v : ℕ) : deg [p] v = if p.1 = v then 1 else 0 := by
  by_cases h : p.1 = v <;> simp [deg, row_singleton, h]

/-- The degrees within a prefix are at most the degrees. -/
theorem deg_le_of_prefix {P H : List (ℕ × ℕ)} (h : P <+: H) (v : ℕ) : deg P v ≤ deg H v := by
  obtain ⟨R, rfl⟩ := h
  rw [deg_append]; omega

/-- The rows of a prefix are prefixes of the rows. -/
theorem row_getElem?_of_prefix {P H : List (ℕ × ℕ)} (h : P <+: H) {v k : ℕ}
    (hk : k < deg P v) : (row H v)[k]? = (row P v)[k]? := by
  obtain ⟨R, rfl⟩ := h
  rw [row_append, List.getElem?_append_left hk]

/-! ### Offsets -/

@[simp] theorem off_zero (hs : List (ℕ × ℕ)) : off hs 0 = 0 := rfl

theorem off_succ (hs : List (ℕ × ℕ)) (v : ℕ) : off hs (v + 1) = off hs v + deg hs v :=
  Finset.sum_range_succ _ _

theorem off_mono (hs : List (ℕ × ℕ)) {v u : ℕ} (h : v ≤ u) : off hs v ≤ off hs u :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- The row of `v` ends before the row of every later vertex starts. -/
theorem off_add_deg_le (hs : List (ℕ × ℕ)) {v u : ℕ} (h : v < u) :
    off hs v + deg hs v ≤ off hs u := by
  rw [← off_succ]; exact off_mono hs h

/-- **Disjoint segments.** Positions within the rows of two vertices coincide only for the same
vertex and the same position. -/
theorem seg_inj (hs : List (ℕ × ℕ)) {v u k k' : ℕ} (hk : k < deg hs v) (hk' : k' < deg hs u)
    (h : off hs v + k = off hs u + k') : v = u ∧ k = k' := by
  rcases lt_trichotomy v u with hvu | rfl | hvu
  · have := off_add_deg_le hs hvu; omega
  · exact ⟨rfl, by omega⟩
  · have := off_add_deg_le hs hvu; omega

/-- All incidences start below `n`: the offset of `n` is the number of incidences. -/
theorem off_eq_length {hs : List (ℕ × ℕ)} {n : ℕ} (h : ∀ p ∈ hs, p.1 < n) :
    off hs n = hs.length := by
  induction hs with
  | nil => simp [off, deg]
  | cons p hs ih =>
    have hp := h p (by simp)
    have hdeg : ∀ u, deg (p :: hs) u = deg hs u + if p.1 = u then 1 else 0 := fun u => by
      rw [show p :: hs = [p] ++ hs from rfl, deg_append, deg_singleton]; omega
    simp only [off, hdeg, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range, hp,
      ↓reduceIte, List.length_cons]
    rw [← off, ih fun q hq => h q (by simp [hq])]

theorem off_le_length {hs : List (ℕ × ℕ)} {n : ℕ} (h : ∀ p ∈ hs, p.1 < n) {v : ℕ}
    (hv : v ≤ n) : off hs v ≤ hs.length :=
  off_eq_length h ▸ off_mono hs hv

/-! ### The incidences of an edge list -/

@[simp] theorem half_nil : half [] = [] := rfl

theorem half_append (es es' : List (ℕ × ℕ)) : half (es ++ es') = half es ++ half es' := by
  simp [half, List.flatMap_append]

theorem length_half (es : List (ℕ × ℕ)) : (half es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [half] at *; omega

theorem half_take_succ {es : List (ℕ × ℕ)} {i : ℕ} (hi : i < es.length) :
    half (es.take (i + 1)) = half (es.take i) ++ [(es[i].1, es[i].2), (es[i].2, es[i].1)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, half_append]
  rfl

theorem fst_mem_half {es : List (ℕ × ℕ)} {n : ℕ} (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ p ∈ half es, p.1 < n := by
  intro p hp
  simp only [half, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨e, he, rfl | rfl⟩ := hp
  · exact (hes e he).1
  · exact (hes e he).2

/-- The degrees are the multiplicities in the word list of the edges. -/
theorem deg_half (es : List (ℕ × ℕ)) (v : ℕ) : deg (half es) v = (flat es).count v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [show e :: es = [e] ++ es from rfl, half_append, deg_append, ih]
    simp only [half, List.flatMap_cons, List.flatMap_nil, List.append_nil, flat,
      List.cons_append, List.nil_append, List.count_cons]
    rw [show [(e.1, e.2), (e.2, e.1)] = [(e.1, e.2)] ++ [(e.2, e.1)] from rfl, deg_append,
      deg_singleton, deg_singleton]
    simp only [beq_iff_eq]
    split_ifs <;> omega

/-! ### Placing one incidence -/

/-- **One placement.** If `N` holds the rows of the prefix `P` of `H` at the offsets of `H`, then
writing `y` at position `off H x + deg P x` (which lies inside `N`) gives the rows of
`P ++ [(x, y)]`. -/
theorem place_step {H P : List (ℕ × ℕ)} {x y n : ℕ} {N : List ℕ}
    (hpre : P ++ [(x, y)] <+: H) (hH : ∀ p ∈ H, p.1 < n) (hx : x < n)
    (hN : N.length = H.length)
    (hinv : ∀ v < n, ∀ k < deg P v, N[off H v + k]? = (row P v)[k]?) :
    off H x + deg P x < N.length ∧
      ∀ v < n, ∀ k < deg (P ++ [(x, y)]) v,
        (N.set (off H x + deg P x) y)[off H v + k]? = (row (P ++ [(x, y)]) v)[k]? := by
  have hdx : deg P x < deg H x := by
    have := deg_le_of_prefix hpre x
    simp only [deg_append, deg_singleton, ↓reduceIte] at this; omega
  have hlt : off H x + deg P x < N.length := by
    have := off_add_deg_le H hx
    rw [off_eq_length hH] at this
    omega
  refine ⟨hlt, fun v hv k hk => ?_⟩
  rw [deg_append, deg_singleton] at hk
  rw [List.getElem?_set, row_append, row_singleton]
  have hkH : k < deg H v := by
    have := deg_le_of_prefix hpre v
    rw [deg_append, deg_singleton] at this; omega
  by_cases hvk : v = x ∧ k = deg P x
  · obtain ⟨rfl, rfl⟩ := hvk
    simp only [hlt, ↓reduceIte]; simp [deg]
  · have hne : off H x + deg P x ≠ off H v + k := fun h =>
      hvk (by obtain ⟨h1, h2⟩ := seg_inj H hdx hkH h; exact ⟨h1.symm, h2.symm⟩)
    have hkP : k < deg P v := by
      by_cases hxv : x = v
      · subst hxv; simp only [↓reduceIte] at hk; omega
      · simpa [hxv] using hk
    simp only [hne, ↓reduceIte]
    rw [hinv v hv k hkP, List.getElem?_append_left hkP]

end GraphLinear.Structured.Incidence
