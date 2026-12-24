import GraphLinear.Structured.IncidencePasses
import GraphLinear.Structured.IncidenceFill

/-!
# Compressed incidence lists in linear time

`build t a k` builds the compressed incidence lists of an edge list stored in the array `a`
(the words `u₀, v₀, u₁, v₁, …` of `m` edges on `[n]`, as stored by `storeEdges`) and runs the
continuation `k` with them (`model lem::exact_comparison`, the first step of
`linear def::algorithm`). It allocates three arrays: the positions `D` (`a + 1`, `n` cells), the
entries `N` (`a + 2`, `2 m` cells) and the offsets `O` (`a + 3`, `n + 1` cells), and runs the
counting, prefix-sum, copying and filling passes.

`build_wp`: from every state with `n` in the variable `t`, `2 m` in `t + 1`, the words of the
edges in the array `a`, and room for `2 n + 2 m + 1` more cells, the continuation starts in a
state described by `Built`: `O[v] = off v`, and the row of every vertex `v`, that is
`N[O[v]], …, N[O[v + 1] - 1]`, lists its incidences in the order of the edge list
(`Built.row_eq`); for the edge list of a graph these are its neighbours, each exactly once.
Building costs exactly `12 n + 30 m + 19 ≤ 30 (n + m + 1)` operations, counting the allocation
and zero-filling of the three arrays, on every input.
-/

namespace GraphLinear.Structured.Incidence

open Machine

variable {w : ℕ}

/-- Build the compressed incidence lists of the stored edges and run `k` with them. -/
def build (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (t + 4) 1) <| .seq (.const (t + 8) 0) <|
    .scope (a + 1) t <| .scope (a + 2) (t + 1) <| .scope (a + 3) (t + 8) <|
      .seq (countPass t a) <| .seq (prefixPass t a) <| .seq (copyPass t a) <|
        .seq (fillPass t a) k

/-- The syntactic footprint of the passes: they assign only the scratch variables
`t + 2, t + 3, t + 5, t + 6, t + 7`, write only the arrays `a + 1, a + 2, a + 3`, and neither
read, print nor use the tape. -/
structure Footprint (t a : ℕ) (s : Stmt) : Prop where
  assigns : ∀ x, s.Assigns x → t + 2 ≤ x ∧ x ≤ t + 7 ∧ x ≠ t + 4
  writes : ∀ A, s.Writes A → A = a + 1 ∨ A = a + 2 ∨ A = a + 3
  reads : ¬ s.Reads
  prints : ¬ s.Prints
  moves : ¬ s.Moves

theorem footprint_countPass (t a : ℕ) : Footprint t a (countPass t a) where
  assigns x h := by simp only [countPass, countRound, Stmt.Assigns, false_or] at h; omega
  writes A h := by simp [countPass, countRound, Stmt.Writes] at h; omega
  reads := by simp [countPass, countRound, Stmt.Reads]
  prints := by simp [countPass, countRound, Stmt.Prints]
  moves := by simp [countPass, countRound, Stmt.Moves]

theorem footprint_prefixPass (t a : ℕ) : Footprint t a (prefixPass t a) where
  assigns x h := by simp only [prefixPass, prefixRound, Stmt.Assigns, false_or] at h; omega
  writes A h := by simp [prefixPass, prefixRound, Stmt.Writes] at h; omega
  reads := by simp [prefixPass, prefixRound, Stmt.Reads]
  prints := by simp [prefixPass, prefixRound, Stmt.Prints]
  moves := by simp [prefixPass, prefixRound, Stmt.Moves]

theorem footprint_copyPass (t a : ℕ) : Footprint t a (copyPass t a) where
  assigns x h := by simp only [copyPass, copyRound, Stmt.Assigns, false_or] at h; omega
  writes A h := by simp [copyPass, copyRound, Stmt.Writes] at h; omega
  reads := by simp [copyPass, copyRound, Stmt.Reads]
  prints := by simp [copyPass, copyRound, Stmt.Prints]
  moves := by simp [copyPass, copyRound, Stmt.Moves]

theorem footprint_fillPass (t a : ℕ) : Footprint t a (fillPass t a) where
  assigns x h := by
    simp only [fillPass, fillRound, place, Stmt.Assigns, false_or, or_false] at h; omega
  writes A h := by simp [fillPass, fillRound, place, Stmt.Writes] at h; omega
  reads := by simp [fillPass, fillRound, place, Stmt.Reads]
  prints := by simp [fillPass, fillRound, place, Stmt.Prints]
  moves := by simp [fillPass, fillRound, place, Stmt.Moves]

/-- What a pass leaves unchanged. -/
structure Same (t a : ℕ) (σ τ : HState) : Prop where
  var : ∀ x, (x < t + 2 ∨ t + 7 < x ∨ x = t + 4) → τ.var x = σ.var x
  arr : ∀ A, A ≠ a + 1 → A ≠ a + 2 → A ≠ a + 3 → τ.arr A = σ.arr A
  live : τ.live = σ.live
  inp : τ.inp = σ.inp
  out : τ.out = σ.out
  tape : τ.tape = σ.tape
  head : τ.head = σ.head

theorem Footprint.same {t a : ℕ} {s : Stmt} {σ τ : HState} (hs : Footprint t a s)
    (hf : Frame s σ τ) : Same t a σ τ where
  var x hx := hf.var x fun h => by have := hs.assigns x h; omega
  arr A h1 h2 h3 := hf.arr A fun h => by have := hs.writes A h; omega
  live := hf.live
  inp := hf.inp hs.reads
  out := hf.out hs.prints
  tape := (hf.tape hs.moves).1
  head := (hf.tape hs.moves).2

theorem Same.trans {t a : ℕ} {σ τ ρ : HState} (h₁ : Same t a σ τ) (h₂ : Same t a τ ρ) :
    Same t a σ ρ where
  var x hx := (h₂.var x hx).trans (h₁.var x hx)
  arr A h1 h2 h3 := (h₂.arr A h1 h2 h3).trans (h₁.arr A h1 h2 h3)
  live := h₂.live.trans h₁.live
  inp := h₂.inp.trans h₁.inp
  out := h₂.out.trans h₁.out
  tape := h₂.tape.trans h₁.tape
  head := h₂.head.trans h₁.head

/-- The state `τ` in which the continuation of `build` starts, from the state `σ` before:
the offsets `O = [off 0, …, off n]`, the entries `N` holding the row of every vertex at its
offset, the positions `D` at the ends of the rows, the variables outside `t + 2, …, t + 8`, the
other arrays, the streams and the tape unchanged, and three more live arrays of
`2 n + 2 m + 1` cells. -/
structure Built (t a n : ℕ) (es : List (ℕ × ℕ)) (σ τ : HState) : Prop where
  offs : τ.arr (a + 3) = tab (n + 1) (off (half es))
  placed : Placed a n (half es) (half es) τ
  one : τ.var (t + 4) = 1
  var : ∀ x, x < t + 2 ∨ t + 8 < x → τ.var x = σ.var x
  arr : ∀ A, A ≠ a + 1 → A ≠ a + 2 → A ≠ a + 3 → τ.arr A = σ.arr A
  live : τ.live = (a + 3) :: (a + 2) :: (a + 1) :: σ.live
  used : τ.used = σ.used + 2 * n + 2 * es.length + 1
  inp : τ.inp = σ.inp
  out : τ.out = σ.out
  tape : τ.tape = σ.tape
  head : τ.head = σ.head

theorem build_wp {t a n : ℕ} {es : List (ℕ × ℕ)} {k : Stmt} {Q : ℕ → HState → Prop}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {σ : HState}
    (hcap : σ.used + 2 * n + 2 * es.length + 1 < 2 ^ w)
    (h0 : σ.var t = n) (h1 : σ.var (t + 1) = 2 * es.length) (hE : σ.arr a = flat es)
    (hl1 : a + 1 ∉ σ.live) (hl2 : a + 2 ∉ σ.live) (hl3 : a + 3 ∉ σ.live)
    (hk : ∀ τ, Built t a n es σ τ → WP w k (fun c τ' => Q (c + (12 * n + 30 * es.length + 19))
      (((τ'.free (a + 3)).free (a + 2)).free (a + 1))) τ) :
    WP w (build t a k) Q σ := by
  have hH := fst_mem_half hes
  have hws : ∀ x ∈ flat es, x < n := fun x hx => by
    simp only [flat, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨e, he, rfl | rfl⟩ := hx
    exacts [(hes e he).1, (hes e he).2]
  have hdeg : ∀ v, (flat es).count v = deg (half es) v := fun v => (deg_half es v).symm
  have hsum : ∑ u ∈ Finset.range n, (flat es).count u = 2 * es.length := by
    simp only [hdeg]; rw [← off, off_eq_length hH, length_half]
  have hoff : ∀ v, ∑ u ∈ Finset.range v, (flat es).count u = off (half es) v := fun v => by
    simp only [hdeg]; rfl
  wp_simp [build, h0, h1, hl1, hl2, hl3, HState.used_alloc]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  -- the state after the allocations
  set σ₃ := ((((σ.setVar (t + 4) 1).setVar (t + 8) 0).alloc (a + 1) n).alloc (a + 2)
    (2 * es.length)).alloc (a + 3) 0 with hσ₃
  have s0 : σ₃.var t = n := by rw [hσ₃]; simp [h0]
  have s1 : σ₃.var (t + 1) = 2 * es.length := by rw [hσ₃]; simp [h1]
  have s4 : σ₃.var (t + 4) = 1 := by rw [hσ₃]; simp
  have sE : σ₃.arr a = flat es := by rw [hσ₃]; simp [hE]
  have sD : σ₃.arr (a + 1) = tab n fun _ => 0 := by rw [hσ₃]; simp [replicate_eq_tab]
  have sN : σ₃.arr (a + 2) = List.replicate (2 * es.length) 0 := by rw [hσ₃]; simp
  have sO : σ₃.arr (a + 3) = [] := by rw [hσ₃]; simp
  have sL : σ₃.live = (a + 3) :: (a + 2) :: (a + 1) :: σ.live := by rw [hσ₃]; simp
  have sU : σ₃.used = σ.used + n + 2 * es.length := by
    rw [hσ₃, HState.used_alloc _ (by simp [hl3]), HState.used_alloc _ (by simp [hl2]),
      HState.used_alloc _ (by simp [hl1])]
    simp
  -- the counting pass
  refine (((countPass_wp (n := n) (ws := flat es) hws (by rw [length_flat]; omega) s0
    (by rw [s1, length_flat]) s4 sE sD).frame').used_frame
    fun A _ => by simp [countPass, countRound, Stmt.Pushes]).mono
    fun c₁ σ₄ ⟨⟨⟨hc₁, hD₄⟩, hf₄⟩, hu₄⟩ => ?_
  have S₄ := (footprint_countPass t a).same hf₄
  have hO₄ : σ₄.arr (a + 3) = [] := by
    rw [hf₄.arr _ (by simp [countPass, countRound, Stmt.Writes]), sO]
  -- the prefix sums
  refine ((prefixPass_wp (n := n) (d := fun v => (flat es).count v) (by omega)
    (by rw [S₄.live, sL]; rfl) (by rw [S₄.live, sL]; simp [hl3])
    (by omega) (by rw [S₄.var _ (by omega), s0]) (by rw [S₄.var _ (by omega), s4]) hD₄
    hO₄).frame').mono fun c₂ σ₅ ⟨⟨hc₂, hO₅, hu₅⟩, hf₅⟩ => ?_
  have S₅ := S₄.trans ((footprint_prefixPass t a).same hf₅)
  have hD₅ : σ₅.arr (a + 1) = tab n fun v => (flat es).count v := by
    rw [hf₅.arr _ (by simp [prefixPass, prefixRound, Stmt.Writes]), hD₄]
  -- the copy of the offsets
  refine (((copyPass_wp (n := n) (o := fun v => ∑ u ∈ Finset.range v, (flat es).count u)
    (by omega) (by rw [S₅.var _ (by omega), s0]) (by rw [S₅.var _ (by omega), s4]) hO₅
    hD₅).frame').used_frame fun A _ => by simp [copyPass, copyRound, Stmt.Pushes]).mono
    fun c₃ σ₆ ⟨⟨⟨hc₃, hD₆⟩, hf₆⟩, hu₆⟩ => ?_
  have S₆ := S₅.trans ((footprint_copyPass t a).same hf₆)
  have hO₆ : σ₆.arr (a + 3) = σ₅.arr (a + 3) :=
    hf₆.arr _ (by simp [copyPass, copyRound, Stmt.Writes])
  have hN₆ : σ₆.arr (a + 2) = List.replicate (2 * es.length) 0 := by
    rw [hf₆.arr _ (by simp [copyPass, copyRound, Stmt.Writes]),
      hf₅.arr _ (by simp [prefixPass, prefixRound, Stmt.Writes]),
      hf₄.arr _ (by simp [countPass, countRound, Stmt.Writes]), sN]
  -- the filling pass
  refine (((fillPass_wp (n := n) hes (by omega) (by rw [S₆.var _ (by omega), s0])
    (by rw [S₆.var _ (by omega), s1]) (by rw [S₆.var _ (by omega), s4])
    (by rw [S₆.arr _ (by omega) (by omega) (by omega), sE])
    ⟨by rw [hD₆]; exact tab_congr fun v _ => by simp [hoff, deg],
      by rw [hN₆, List.length_replicate, length_half],
      fun v _ k hk => by simp [deg] at hk⟩).frame').used_frame
    fun A _ => by simp [fillPass, fillRound, place, Stmt.Pushes]).mono
    fun c₄ σ₇ ⟨⟨⟨hc₄, hP₇⟩, hf₇⟩, hu₇⟩ => ?_
  have S₇ := S₆.trans ((footprint_fillPass t a).same hf₇)
  -- the continuation
  refine (hk σ₇ ⟨?_, hP₇, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩).mono fun c σ₈ h => ?_
  · rw [hf₇.arr _ (by simp [fillPass, fillRound, place, Stmt.Writes]), hO₆, hO₅]
    exact tab_congr fun v _ => hoff v
  · rw [S₇.var _ (by omega), s4]
  · intro x hx
    rw [S₇.var _ (by omega), hσ₃]
    simp only [HState.alloc_var, HState.setVar_apply]
    simp only [show ¬ x = t + 8 by omega, show ¬ x = t + 4 by omega, ↓reduceIte]
  · intro A h1 h2 h3
    rw [S₇.arr A h1 h2 h3, hσ₃]
    simp [h1, h2, h3]
  · rw [S₇.live, sL]
  · rw [hu₇, hu₆, hu₅, hu₄, sU]; ring
  · rw [S₇.inp, hσ₃]; simp
  · rw [S₇.out, hσ₃]; simp
  · rw [S₇.tape, hσ₃]; simp
  · rw [S₇.head, hσ₃]; simp
  · subst hc₁ hc₂ hc₃ hc₄
    convert h using 1
    rw [length_flat]; ring

/-- The rows after the filling pass: the entries `N[off v], …, N[off v + deg v - 1]` are the
row of `v`. -/
theorem Placed.row_eq {a n : ℕ} {H : List (ℕ × ℕ)} {σ : HState} (h : Placed a n H H σ)
    {v : ℕ} (hv : v < n) : ((σ.arr (a + 2)).drop (off H v)).take (deg H v) = row H v := by
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_take, List.getElem?_drop]
  split_ifs with hk
  · exact h.2.2 v hv k hk
  · exact (List.getElem?_eq_none (by simp only [deg] at hk; omega)).symm

/-- The row of every vertex in the state where the continuation of `build` starts. -/
theorem Built.row_eq {t a n : ℕ} {es : List (ℕ × ℕ)} {σ τ : HState} (h : Built t a n es σ τ)
    {v : ℕ} (hv : v < n) :
    ((τ.arr (a + 2)).drop (off (half es) v)).take (deg (half es) v) = row (half es) v :=
  h.placed.row_eq hv

/-- The cost of building is linear: `12 n + 30 m + 19 ≤ 30 (n + m + 1)`. -/
theorem build_cost_le (n m : ℕ) : 12 * n + 30 * m + 19 ≤ 30 * (n + m + 1) := by omega

end GraphLinear.Structured.Incidence
