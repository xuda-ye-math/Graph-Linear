import GraphLinear.Structured.ExampleWP
import GraphLinear.Structured.IncidenceGraph
import GraphLinear.Input.Kept

/-!
# Parsing the input: conventions

The parsers read one presentation of a graph `G` on `[n]` from the input and store an edge
list of `G` in a fresh array, in the form required by the incidence-list routine
`Incidence.build`. They are parametric in a variable base `t` and an array base `a`:

* variables `t, …, t + 11`: `t` the header `n`, `t + 1` the number of stored words `2 m`,
  `t + 2` the capacity `cap` (an input of the parsers with a cutoff), `t + 3` the flag that is
  `1` exactly when the cutoff fired, `t + 4` the constant one, `t + 5, …, t + 11` scratch;
* the array `a`: the stored words `u₀, v₀, u₁, v₁, …` of the edges, allocated by the parser in
  a scope around its continuation.

`Window t a σ τ` is what a parser leaves unchanged: the variables outside `t, …, t + 11`, the
other arrays, the output and the tape, while `a` becomes the most recent live array.
`Parsed t a n G rest σ τ` describes the state after a complete presentation of `G`: the array
`a` holds `flat es` for an edge list `es` of `G`, the variable `t + 1` holds `2 |es|`, the input
is the remainder `rest`. `Failed t a n B σ τ` describes the state after the cutoff fired: the
flag is set and at most `B` words were read.
-/

namespace GraphLinear.Structured.Parse

open Machine Input Incidence

variable {w : ℕ}

/-- What a parser leaves unchanged: the variables outside `t, …, t + 11`, the arrays other than
`a`, the output and the tape; `a` is added to the live arrays. -/
structure Window (t a : ℕ) (σ τ : HState) : Prop where
  var : ∀ x, x < t ∨ t + 11 < x → τ.var x = σ.var x
  arr : ∀ A, A ≠ a → τ.arr A = σ.arr A
  live : τ.live = a :: σ.live
  out : τ.out = σ.out
  tape : τ.tape = σ.tape
  head : τ.head = σ.head

/-- The state after parsing a complete presentation of `G` from `σ`, with the words `rest` after
it unread: an edge list `es` of `G` is stored in the array `a`, the variable `t` holds `n`,
`t + 1` holds `2 |es| = 2 |E(G)|`, and the flag `t + 3` is `0`. -/
structure Parsed (t a n : ℕ) (G : Graph n) (rest : List ℕ) (σ τ : HState) : Prop
    extends Window t a σ τ where
  edges : ∃ es : List (Fin n × Fin n), IsEdgeList G es ∧ τ.arr a = flat (vals es) ∧
    τ.var (t + 1) = 2 * es.length
  order : τ.var t = n
  ok : τ.var (t + 3) = 0
  used : τ.used = σ.used + 2 * edgeCount G
  inp : τ.inp = rest

/-- The state after the cutoff fired: the flag `t + 3` is `1`, the variable `t` holds `n`, and
at most `B` words of the input were read. -/
structure Failed (t a n B : ℕ) (σ τ : HState) : Prop extends Window t a σ τ where
  order : τ.var t = n
  fail : τ.var (t + 3) = 1
  used : τ.used = σ.used + (τ.arr a).length
  inp : ∃ j ≤ B, τ.inp = σ.inp.drop j

/-- The continuation `k` of a parser started in `σ`, run from every state after a complete
presentation of `G` reached at a cost of at most `B`, establishes `Q` for the total cost once
the array `a` is released. -/
def OkCont (w t a n : ℕ) (G : Graph n) (rest : List ℕ) (B : ℕ) (σ : HState) (k : Stmt)
    (Q : ℕ → HState → Prop) : Prop :=
  ∀ τ c₀, Parsed t a n G rest σ τ → c₀ ≤ B → WP w k (fun c τ' => Q (c₀ + c) (τ'.free a)) τ

/-- The continuation `k` of a parser started in `σ`, run from every state after the cutoff
fired within `J` words, reached at a cost of at most `B`, establishes `Q` for the total cost
once the array `a` is released. -/
def FailCont (w t a n J B : ℕ) (σ : HState) (k : Stmt) (Q : ℕ → HState → Prop) : Prop :=
  ∀ τ c₀, Failed t a n J σ τ → c₀ ≤ B → WP w k (fun c τ' => Q (c₀ + c) (τ'.free a)) τ

/-- Rewriting the cost in a postcondition. -/
theorem post_congr {Q : ℕ → HState → Prop} {c c' : ℕ} {σ : HState} (h : Q c σ) (e : c = c') :
    Q c' σ := e ▸ h

theorem Window.trans_set {t a : ℕ} {σ σ₁ τ : HState} (h : Window t a σ₁ τ)
    (hv : ∀ x, x < t ∨ t + 11 < x → σ₁.var x = σ.var x) (harr : σ₁.arr = σ.arr)
    (hl : σ₁.live = σ.live) (ho : σ₁.out = σ.out) (ht : σ₁.tape = σ.tape)
    (hh : σ₁.head = σ.head) : Window t a σ τ where
  var x hx := (h.var x hx).trans (hv x hx)
  arr A hA := (h.arr A hA).trans (by rw [harr])
  live := by rw [h.live, hl]
  out := h.out.trans ho
  tape := h.tape.trans ht
  head := h.head.trans hh

/-- The edges of a list of vertex pairs, as pairs of numbers, are below `n`. -/
theorem vals_lt {n : ℕ} (es : List (Fin n × Fin n)) : ∀ e ∈ vals es, e.1 < n ∧ e.2 < n := by
  intro e he
  simp only [vals, List.mem_map] at he
  obtain ⟨f, -, rfl⟩ := he
  exact ⟨f.1.2, f.2.2⟩

theorem length_vals {n : ℕ} (es : List (Fin n × Fin n)) : (vals es).length = es.length := by
  simp [vals]

/-- An edge list has at most `n² / 2` entries. -/
theorem IsEdgeList.two_mul_length_add_le {n : ℕ} {G : Graph n} {es : List (Fin n × Fin n)}
    (h : IsEdgeList G es) : 2 * es.length + n ≤ n * n := by
  rw [h.length_eq]; exact two_mul_edgeCount_add_le G

/-! ### Edge streams -/

theorem front_lt_iff {n i : ℕ} {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    front n (es.drop i) < n ↔ i < es.length := by
  have h := front_spec (n := n) (es := es.drop i) fun e h => hes e (List.mem_of_mem_drop h)
  rw [List.drop_eq_nil_iff] at h
  omega

/-- The stream `flat es ++ n :: rest` after `i` edges and one more word. -/
theorem drop_flat_marker {n i : ℕ} {es : List (ℕ × ℕ)} (rest : List ℕ) (hi : i ≤ es.length) :
    (flat es ++ n :: rest).drop (2 * i + 1) = after n rest (es.drop i) := by
  conv_lhs => rw [← List.take_append_drop i es]
  rw [show flat (es.take i ++ es.drop i) = flat (es.take i) ++ flat (es.drop i) by
    simp only [flat, List.flatMap_append], List.append_assoc,
    show 2 * i + 1 = (flat (es.take i)).length + 1 by rw [length_flat, List.length_take]; omega,
    ← List.drop_drop, List.drop_left, stream_eq]
  rfl

/-- The stream `flat es ++ rest` after `i` edges. -/
theorem drop_flat {i : ℕ} {es : List (ℕ × ℕ)} (rest : List ℕ) (hi : i ≤ es.length) :
    (flat es ++ rest).drop (2 * i) = flat (es.drop i) ++ rest := by
  conv_lhs => rw [← List.take_append_drop i es]
  rw [show flat (es.take i ++ es.drop i) = flat (es.take i) ++ flat (es.drop i) by
    simp only [flat, List.flatMap_append], List.append_assoc,
    show 2 * i = (flat (es.take i)).length by rw [length_flat, List.length_take]; omega,
    List.drop_left]

theorem flat_drop_cons {i : ℕ} {es : List (ℕ × ℕ)} (hi : i < es.length) :
    flat (es.drop i) = es[i].1 :: es[i].2 :: flat (es.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi]; rfl

end GraphLinear.Structured.Parse
