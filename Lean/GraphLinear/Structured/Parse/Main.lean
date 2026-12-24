import GraphLinear.Structured.Parse.Edges
import GraphLinear.Structured.Parse.Rows

/-!
# The parsers of the four input grammars

`parse fmt t a k` reads a presentation of the first graph `G` in the grammar `fmt`, stores an
edge list of `G` in a fresh array `a`, and runs `k` (`parse_wp`): from every state whose input
starts with a presentation `x` of `G`, the continuation starts in a state described by `Parsed`
(the array `a` holds `flat es` for an edge list `es` of `G`, `t` holds `n`, `t + 1` holds
`2 |E(G)|`, the input is exactly what follows `x`, and nothing outside the window
`t, …, t + 11` and the array `a` has changed), reached after at most `20 (n + |E(G)| + 1)`
operations. This is the precondition of `Incidence.build t a`.

`parseCap fmt t a k` reads a presentation of the second graph `H` with the capacity `cap` held
in `t + 2` (`model lem::exact_comparison`: "stop after the first excess edge, or the first
excess over `2m` adjacency entries"); `parseCap_wp`: if `|E(H)| ≤ cap` the result is as for
`parse`; if `|E(H)| > cap` the continuation starts with the flag `t + 3` set after at most
`2 (n + cap + 1)` words of the input were read, the rest being unread (`Failed`). In both cases
the cost is at most `20 (n + cap + 1)`, whatever `H` is.

Both graphs of an input are on `[n]` (`Input.Exact`, `Input.Time`), so the header of the second
presentation is the order `n` of the first graph: `parseCap` reads it into `t` and needs no
comparison.

Word sizes: every value is below `2 (n + n² + 1)`, and the stored words use `2 |E(G)|` cells, so
`2 (n + n² + 1) < 2 ^ w` and `used + 2 |E(G)| < 2 ^ w` suffice; on words of `wordSize κ n` bits
the first holds for `κ ≥ 3` (`linear_lt_two_pow_wordSize`).
-/

namespace GraphLinear.Structured.Parse

open Machine Input Incidence

variable {w : ℕ}

/-- The parser of the grammar `fmt` after the header, with the capacity in `t + 2`. -/
def body : Format → ℕ → ℕ → Stmt → Stmt
  | .edges, t, a, k => edgesBody t a k
  | .edgesCounted, t, a, k => countedBody t a k
  | .rows, t, a, k => rowsBody t a k
  | .rowsDelimited, t, a, k => delimBody t a k

/-- Parse a presentation in the grammar `fmt` with the capacity held in `t + 2`: read the
header into `t`, then run the parser of the grammar. -/
def parseCap (fmt : Format) (t a : ℕ) (k : Stmt) : Stmt := .seq (.read t) (body fmt t a k)

/-- Parse a presentation in the grammar `fmt`: read the header `n` into `t`, set the capacity to
`n²`, which no graph on `[n]` exceeds, and run the parser of the grammar. -/
def parse (fmt : Format) (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.read t) <| .seq (.alu .mul (t + 2) t t) (body fmt t a k)

/-- The parser of a grammar after the header, on every presentation. -/
theorem body_wp (fmt : Format) {t a n cap : ℕ} {G : Graph n} {x rest : List ℕ}
    (hx : Presents fmt n G x) {k : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (hw : 2 * (n + n * n + 1) < 2 ^ w) (hu : σ.used + 2 * edgeCount G < 2 ^ w)
    (hcap : cap ≤ n * n) (h0 : σ.var t = n) (h2 : σ.var (t + 2) = cap)
    (hin : σ.inp = x.tail ++ rest) (ha : a ∉ σ.live)
    (hok : edgeCount G ≤ cap → OkCont w t a n G rest (18 * (n + edgeCount G + 1)) σ k Q)
    (hfail : cap < edgeCount G →
      FailCont w t a n (2 * (n + cap) + 1) (18 * (n + cap + 1)) σ k Q) :
    WP w (body fmt t a k) Q σ := by
  cases fmt with
  | edges =>
    obtain ⟨es, hes, rfl⟩ := hx
    exact edgesBody_wp hes hw hu h0 h2 (by rw [hin]; simp [pairWords_eq, vals]) ha hok hfail
  | edgesCounted =>
    obtain ⟨es, hes, rfl⟩ := hx
    exact countedBody_wp hes hw hu h0 h2 (by rw [hin]; simp [pairWords_eq, vals]) ha hok hfail
  | rows =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact rowsBody_wp hl hw hu hcap h0 h2 (by rw [hin]; rfl) ha hok hfail
  | rowsDelimited =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact delimBody_wp hl hw hu hcap h0 h2 (by rw [hin]; rfl) ha hok hfail

/-- A parsed state stays parsed relative to an earlier state that differs only inside the
window and in the input. -/
theorem Parsed.of_start {t a n : ℕ} {G : Graph n} {rest : List ℕ} {σ σ₁ τ : HState}
    (h : Parsed t a n G rest σ₁ τ) (hv : ∀ x, x < t ∨ t + 11 < x → σ₁.var x = σ.var x)
    (harr : σ₁.arr = σ.arr) (hl : σ₁.live = σ.live) (ho : σ₁.out = σ.out)
    (ht : σ₁.tape = σ.tape) (hh : σ₁.head = σ.head) : Parsed t a n G rest σ τ where
  toWindow := h.toWindow.trans_set hv harr hl ho ht hh
  edges := h.edges
  order := h.order
  ok := h.ok
  used := by rw [h.used, HState.used, HState.used, harr, hl]
  inp := h.inp

/-- A failed state stays failed relative to the state before one more word was read. -/
theorem Failed.of_start {t a n J : ℕ} {σ σ₁ τ : HState} (h : Failed t a n J σ₁ τ)
    (hv : ∀ x, x < t ∨ t + 11 < x → σ₁.var x = σ.var x)
    (harr : σ₁.arr = σ.arr) (hl : σ₁.live = σ.live) (ho : σ₁.out = σ.out)
    (ht : σ₁.tape = σ.tape) (hh : σ₁.head = σ.head) (hin : σ₁.inp = σ.inp.drop 1) :
    Failed t a n (J + 1) σ τ where
  toWindow := h.toWindow.trans_set hv harr hl ho ht hh
  order := h.order
  fail := h.fail
  used := by rw [h.used, HState.used, HState.used, harr, hl]
  inp := by
    obtain ⟨j, hj, e⟩ := h.inp
    exact ⟨1 + j, by omega, by rw [e, hin, List.drop_drop]⟩

theorem Failed.mono_bound {t a n J J' : ℕ} {σ τ : HState} (h : Failed t a n J σ τ)
    (hJ : J ≤ J') : Failed t a n J' σ τ :=
  { h with inp := by obtain ⟨j, hj, e⟩ := h.inp; exact ⟨j, by omega, e⟩ }

/-- **The parser with a cutoff, for the second graph.** On every presentation `x` of a graph
`H` on `[n]` at the start of the input, with the capacity `cap ≤ n²` in `t + 2`: if
`|E(H)| ≤ cap`, the continuation runs from a state after the complete presentation, reached
within `20 (n + |E(H)| + 1)` operations; if `|E(H)| > cap`, it runs from a state with the flag
`t + 3` set after at most `2 (n + cap + 1)` words were read, reached within
`20 (n + cap + 1)` operations. -/
theorem parseCap_wp (fmt : Format) {t a n cap : ℕ} {G : Graph n} {x rest : List ℕ}
    (hx : Presents fmt n G x) {k : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (hw : 2 * (n + n * n + 1) < 2 ^ w) (hu : σ.used + 2 * edgeCount G < 2 ^ w)
    (hcap : cap ≤ n * n) (h2 : σ.var (t + 2) = cap) (hin : σ.inp = x ++ rest)
    (ha : a ∉ σ.live)
    (hok : edgeCount G ≤ cap → OkCont w t a n G rest (20 * (n + edgeCount G + 1)) σ k Q)
    (hfail : cap < edgeCount G →
      FailCont w t a n (2 * (n + cap + 1)) (20 * (n + cap + 1)) σ k Q) :
    WP w (parseCap fmt t a k) Q σ := by
  have hx0 : x = n :: x.tail := by
    have := presents_head fmt hx
    cases x with
    | nil => simp at this
    | cons v x => simp only [List.head?_cons, Option.some.injEq] at this; rw [this]; rfl
  have hn : n < 2 ^ w := by omega
  rw [parseCap, wp_seq, wp_read_of (by rw [hin, hx0]; rfl)]
  refine ⟨hn, body_wp fmt (rest := rest) hx hw (by simpa using hu) hcap (by simp) (by simp [h2])
    (by simp)
    (by simpa using ha) (fun hc τ c₀ hτ hc₀ => ?_) (fun hc τ c₀ hτ hc₀ => ?_)⟩
  · refine (hok hc τ (1 + c₀) (hτ.of_start ?_ rfl rfl rfl rfl rfl) (by omega)).mono
      fun c τ' h => post_congr h (by omega)
    intro x hx; simp [show x ≠ t by omega]
  · refine (hfail hc τ (1 + c₀)
      ((Failed.of_start (σ := σ) hτ ?_ rfl rfl rfl rfl rfl ?_).mono_bound ?_)
      (by omega)).mono fun c τ' h => post_congr h (by omega)
    · intro x hx; simp [show x ≠ t by omega]
    · simp only [HState.setInp_inp]; rw [hin, hx0]; rfl
    · omega

/-- **The parser, for the first graph.** On every presentation `x` of a graph `G` on `[n]` at
the start of the input, the continuation runs from a state after the complete presentation
(`Parsed`), reached within `20 (n + |E(G)| + 1)` operations. -/
theorem parse_wp (fmt : Format) {t a n : ℕ} {G : Graph n} {x rest : List ℕ}
    (hx : Presents fmt n G x) {k : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (hw : 2 * (n + n * n + 1) < 2 ^ w) (hu : σ.used + 2 * edgeCount G < 2 ^ w)
    (hin : σ.inp = x ++ rest) (ha : a ∉ σ.live)
    (hok : OkCont w t a n G rest (20 * (n + edgeCount G + 1)) σ k Q) :
    WP w (parse fmt t a k) Q σ := by
  have hx0 : x = n :: x.tail := by
    have := presents_head fmt hx
    cases x with
    | nil => simp at this
    | cons v x => simp only [List.head?_cons, Option.some.injEq] at this; rw [this]; rfl
  have hn : n < 2 ^ w := by omega
  have hm := edgeCount_le_sq G
  rw [parse, wp_seq, wp_read_of (by rw [hin, hx0]; rfl)]
  refine ⟨hn, ?_⟩
  wp_simp
  refine ⟨by omega, body_wp fmt (rest := rest) hx hw (by simpa using hu) le_rfl (by simp)
    (by simp) (by simp) (by simpa using ha) (fun hc τ c₀ hτ hc₀ => ?_)
    (fun hc => absurd hc (by omega))⟩
  refine (hok τ (1 + (1 + c₀)) (hτ.of_start ?_ rfl rfl rfl rfl rfl) (by omega)).mono
    fun c τ' h => post_congr h (by omega)
  intro x hx; simp [show x ≠ t by omega, show x ≠ t + 2 by omega]

end GraphLinear.Structured.Parse
