import GraphLinear.Structured.Transfer

/-!
# Worked examples

`countEdges` reads an edge stream `n, u₀, v₀, …, n` and outputs the number `m` of edges. Its
structured run costs exactly `6 m + 8` operations (`countEdges_spec`). Through the bridge the
compiled machine program satisfies `T(G, H) ≤ 42 |E(G)| + 56` for the official running time
`Input.Time` on edge streams with words of `κ ⌈log₂ (n + 2)⌉` bits, `κ ≥ 2`, over all
numberings, list orders and initial memories (`countEdges_time`).

`storeEdges` stores the words of an edge stream, whose length is not known in advance, in an
array by `push`, at a constant cost per word (`storeLoop_spec`, `storeEdges_time`): the first
step of the algorithm (`linear def::algorithm`, `model lem::exact_comparison`).
-/

namespace GraphLinear.Structured

open Machine Input

/-! ### Counting the edges

Variables: `0` the header `n`, `1` the current word, `2` the second endpoint, `3` the counter,
`4` the loop flag, `5` the constant one. -/

/-- One round: read the second endpoint, count the edge, read the next word, and set the flag
to `1` unless that word is the marker. Five operations. -/
def countBody : Stmt :=
  .seq (.read 2) <| .seq (.alu .add 3 3 5) <| .seq (.read 1) <|
    .seq (.alu .eq 4 1 0) (.alu .sub 4 5 4)

/-- Read the header and the first word, set the counter to `0` and the flag. -/
def countInit : Stmt :=
  .seq (.read 0) <| .seq (.const 5 1) <| .seq (.const 3 0) <| .seq (.read 1) <|
    .seq (.alu .eq 4 1 0) (.alu .sub 4 5 4)

/-- Read an edge stream `n, u₀, v₀, …, n` and output the number of edges. -/
def countEdges : Stmt := .seq countInit (.seq (.loop 4 countBody) (.write 3))

/-- The words of a list of pairs of numbers. -/
def flat (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

/-- The first word of the stream `flat es ++ n :: rest`. -/
def front (n : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => n
  | e :: _ => e.1

/-- The stream `flat es ++ n :: rest` after its first word. -/
def after (n : ℕ) (rest : List ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => rest
  | e :: es => e.2 :: (flat es ++ n :: rest)

theorem stream_eq (n : ℕ) (rest : List ℕ) (es : List (ℕ × ℕ)) :
    flat es ++ n :: rest = front n es :: after n rest es := by
  cases es <;> simp [flat, front, after]

theorem front_spec {n : ℕ} {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    front n es ≤ n ∧ (front n es = n ↔ es = []) := by
  cases es with
  | nil => simp [front]
  | cons e es =>
    have := (hes e (by simp)).1
    simp [front]
    omega

/-- The flag computed from the current word `front n es`. -/
theorem flag_eq {n : ℕ} {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    1 - (if front n es = n then 1 else 0) = if es = [] then 0 else 1 := by
  by_cases hE : es = []
  · simp [hE, front]
  · simp [hE, (front_spec hes).2.not.2 hE]

variable {w : ℕ}

theorem count_loop {n : ℕ} {rest : List ℕ} (hn : n < 2 ^ w) :
    ∀ (es : List (ℕ × ℕ)) (σ : HState), (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
      σ.var 3 + es.length < 2 ^ w → σ.var 0 = n → σ.var 5 = 1 →
      σ.var 1 = front n es → σ.inp = after n rest es →
      σ.var 4 = (if es = [] then 0 else 1) →
      ∃ σ', Exec w (.loop 4 countBody) σ (6 * es.length + 1) σ' ∧
        σ'.var 3 = σ.var 3 + es.length ∧ σ'.out = σ.out ∧ σ'.inp = rest := by
  intro es
  induction es with
  | nil =>
    intro σ _ _ _ _ _ hinp h4
    exact ⟨σ, .loopF (by simpa using h4), by simp, rfl, by simpa [after] using hinp⟩
  | cons e es ih =>
    intro σ hes h3 h0 h5 h1v hinp h4
    have he := hes e (by simp)
    have hes' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e' h => hes e' (by simp [h])
    obtain ⟨hhd, -⟩ := front_spec hes'
    simp only [List.length_cons] at h3
    have hw : 1 < 2 ^ w := by omega
    have hinp' : σ.inp = e.2 :: (front n es :: after n rest es) := by
      rw [hinp, after, stream_eq]
    obtain ⟨σ₁, hσ₁, x₁⟩ := (Exec.read (w := w) 2 σ hinp' (by omega)).named
    obtain ⟨σ₂, hσ₂, x₂⟩ := (Exec.alu (w := w) .add 3 3 5 σ₁
      (by subst hσ₁; simp [AluOp.eval, h5]; omega)).named
    obtain ⟨σ₃, hσ₃, x₃⟩ := (Exec.read (w := w) 1 σ₂ (by subst hσ₂ hσ₁; rfl)
      (by omega)).named
    obtain ⟨σ₄, hσ₄, x₄⟩ := (Exec.alu (w := w) .eq 4 1 0 σ₃
      (by simp only [AluOp.eval]; split_ifs <;> omega)).named
    obtain ⟨σ₅, hσ₅, x₅⟩ := (Exec.alu (w := w) .sub 4 5 4 σ₄
      (by subst hσ₄ hσ₃ hσ₂ hσ₁; simp [AluOp.eval, h5]; omega)).named
    have hb : Exec w countBody σ 5 σ₅ := x₁.seq (x₂.seq (x₃.seq (x₄.seq x₅)))
    have g0 : σ₅.var 0 = n := by subst hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp [h0]
    have g5 : σ₅.var 5 = 1 := by subst hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp [h5]
    have g1 : σ₅.var 1 = front n es := by subst hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp
    have g3 : σ₅.var 3 = σ.var 3 + 1 := by
      subst hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp [AluOp.eval, h5]
    have g4 : σ₅.var 4 = (if es = [] then 0 else 1) := by
      subst hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp [AluOp.eval, h0, h5, flag_eq hes']
    have gi : σ₅.inp = after n rest es := by subst hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; rfl
    have go : σ₅.out = σ.out := by subst hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; rfl
    obtain ⟨σ', hl, g3', gout, ginp⟩ := ih σ₅ hes' (by omega) g0 g5 g1 gi g4
    refine ⟨σ', (Exec.loopT (by simp [h4]) hb hl).cast (by simp; ring), ?_, ?_, ginp⟩
    · rw [g3', g3]; simp; ring
    · rw [gout, go]

/-- Correctness and exact cost of `countEdges`: on a stream with `m` edges it outputs `m`
after exactly `6 m + 8` operations. -/
theorem countEdges_spec {n : ℕ} {es : List (ℕ × ℕ)} {rest : List ℕ}
    (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hm : es.length < 2 ^ w) :
    ∃ σ', Exec w countEdges (HState.start (n :: flat es ++ n :: rest)) (6 * es.length + 8) σ' ∧
      σ'.out = [es.length] := by
  obtain ⟨hhd, -⟩ := front_spec hes
  have hinp : (HState.start (n :: flat es ++ n :: rest)).inp =
      n :: (front n es :: after n rest es) := by
    rw [← stream_eq]; rfl
  obtain ⟨σ₁, hσ₁, x₁⟩ := (Exec.read (w := w) 0 _ hinp hn).named
  obtain ⟨σ₂, hσ₂, x₂⟩ := (Exec.const (w := w) 5 1 σ₁ hw).named
  obtain ⟨σ₃, hσ₃, x₃⟩ := (Exec.const (w := w) 3 0 σ₂ (by omega)).named
  obtain ⟨σ₄, hσ₄, x₄⟩ := (Exec.read (w := w) 1 σ₃ (by subst hσ₃ hσ₂ hσ₁; rfl)
    (by omega)).named
  obtain ⟨σ₅, hσ₅, x₅⟩ := (Exec.alu (w := w) .eq 4 1 0 σ₄
    (by simp only [AluOp.eval]; split_ifs <;> omega)).named
  obtain ⟨σ₆, hσ₆, x₆⟩ := (Exec.alu (w := w) .sub 4 5 4 σ₅
    (by subst hσ₅ hσ₄ hσ₃ hσ₂; simp [AluOp.eval]; omega)).named
  have hp : Exec w countInit _ 6 σ₆ := x₁.seq (x₂.seq (x₃.seq (x₄.seq (x₅.seq x₆))))
  obtain ⟨σ', hl, g3, gout, -⟩ := count_loop (rest := rest) hn es σ₆ hes
    (by subst hσ₆ hσ₅ hσ₄ hσ₃; simpa using hm)
    (by subst hσ₆ hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp)
    (by subst hσ₆ hσ₅ hσ₄ hσ₃ hσ₂; simp)
    (by subst hσ₆ hσ₅ hσ₄; simp)
    (by subst hσ₆ hσ₅ hσ₄; rfl)
    (by subst hσ₆ hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp [AluOp.eval, flag_eq hes])
  have hfull := Exec.seq hp (Exec.seq hl (Exec.write 3 σ'))
  refine ⟨_, hfull.cast (by ring), ?_⟩
  rw [g3, gout]
  subst hσ₆ hσ₅ hσ₄ hσ₃ hσ₂ hσ₁
  simp [HState.start]

/-! ### The example against the official running time -/

theorem pairWords_eq {n : ℕ} (es : List (Fin n × Fin n)) :
    pairWords es = flat (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) := by
  simp [pairWords, flat, List.flatMap_map]

/-- **The worked example against `T(G, H)`.** On edge streams, with words of
`κ ⌈log₂ (n + 2)⌉` bits for `κ ≥ 2`, the compiled edge counter satisfies
`T(G, H) ≤ 7 (6 |E(G)| + 8) = 42 |E(G)| + 56` for all graphs `G, H` on `[n]`, over all
numberings, list orders and initial memories. -/
theorem countEdges_time {κ n : ℕ} (hκ : 2 ≤ κ) (G H : Graph n) :
    Time .edges κ (compile countEdges) G H ≤ ((7 * (6 * edgeCount G + 8) : ℕ) : ℕ∞) := by
  refine time_compile_le_of fun G' H' hG _ x y hx _ => ?_
  obtain ⟨eG⟩ := hG
  obtain ⟨es, hes, rfl⟩ := hx
  have hm : edgeCount G = es.length := by rw [edgeCount_iso eG, hes.length_eq]
  have hlen : es.length ≤ n * n := by
    simpa using (List.Nodup.of_map _ hes.1).length_le_card
  have hn : n < 2 ^ wordSize κ n := lt_two_pow_wordSize (by omega) (by omega)
  have hsq : es.length < 2 ^ wordSize κ n :=
    lt_two_pow_wordSize_of_lt_sq hκ (by nlinarith)
  have hinp : (n :: pairWords es ++ [n]) ++ y =
      n :: flat (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) ++ n :: y := by
    simp [pairWords_eq]
  rw [hinp]
  obtain ⟨σ', h, -⟩ := countEdges_spec (w := wordSize κ n) (n := n)
    (es := es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) (rest := y)
    (lt_two_pow_wordSize (by omega) (by omega)) hn
    (by simp only [List.mem_map]; rintro _ ⟨⟨u, v⟩, -, rfl⟩; exact ⟨u.2, v.2⟩)
    (by simpa using hsq)
  exact ⟨_, σ', h, by simp [hm]⟩

/-! ### Storing the edge stream

Variables: `0` the header `n`, `1` the current word, `2` the loop flag, `3` the constant one,
`5` the constant zero. Array `0` receives the words. -/

/-- One round: store the current word and the second endpoint, read the next word and set the
flag to `1` unless it is the marker. Six operations. -/
def storeBody : Stmt :=
  .seq (.push 0 1) <| .seq (.read 1) <| .seq (.push 0 1) <| .seq (.read 1) <|
    .seq (.alu .eq 2 1 0) (.alu .sub 2 3 2)

/-- Read the header and the first word and set the flag. -/
def storeInit : Stmt :=
  .seq (.read 0) <| .seq (.const 3 1) <| .seq (.const 5 0) <| .seq (.read 1) <|
    .seq (.alu .eq 2 1 0) (.alu .sub 2 3 2)

/-- Read an edge stream `n, u₀, v₀, …, n` and store `u₀, v₀, …` in a fresh array. -/
def storeEdges : Stmt := .seq storeInit (.scope 0 5 (.loop 2 storeBody))

/-- Appending to the top array increases the number of used cells by one. -/
theorem HState.used_push {σ : HState} {A : ℕ} {L : List ℕ} (hL : σ.live = A :: L)
    (hAL : A ∉ L) (v : ℕ) :
    ({ σ with arr := Function.update σ.arr A (σ.arr A ++ [v]) } : HState).used = σ.used + 1 := by
  simp only [HState.used, hL, usedOf_cons, Function.update_self, List.length_append,
    List.length_singleton]
  rw [usedOf_congr (fun B hB => by rw [Function.update_of_ne (by rintro rfl; exact hAL hB)])]
  omega

theorem storeLoop_spec {n : ℕ} {rest : List ℕ} {L : List ℕ} (hL0 : 0 ∉ L) (hn : n < 2 ^ w) :
    ∀ (es : List (ℕ × ℕ)) (σ : HState), (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
      σ.used + 2 * es.length < 2 ^ w → σ.live = 0 :: L → σ.var 0 = n → σ.var 3 = 1 →
      σ.var 1 = front n es → σ.inp = after n rest es →
      σ.var 2 = (if es = [] then 0 else 1) →
      ∃ σ', Exec w (.loop 2 storeBody) σ (7 * es.length + 1) σ' ∧
        σ'.arr 0 = σ.arr 0 ++ flat es ∧ σ'.inp = rest := by
  intro es
  induction es with
  | nil =>
    intro σ _ _ _ _ _ _ hinp h2
    exact ⟨σ, .loopF (by simpa using h2), by simp [flat], by simpa [after] using hinp⟩
  | cons e es ih =>
    intro σ hes hu hL h0 h3 h1v hinp h2
    have he := hes e (by simp)
    have hes' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e' h => hes e' (by simp [h])
    obtain ⟨hhd, -⟩ := front_spec hes'
    simp only [List.length_cons] at hu
    have hA : σ.live.head? = some 0 := by rw [hL]; rfl
    have hinp' : σ.inp = e.2 :: (front n es :: after n rest es) := by
      rw [hinp, after, stream_eq]
    obtain ⟨σ₁, hσ₁, x₁⟩ := (Exec.push (w := w) 0 1 σ hA (by omega)).named
    have hu₁ : σ₁.used = σ.used + 1 := by subst hσ₁; exact HState.used_push hL hL0 _
    have hL₁ : σ₁.live = 0 :: L := by subst hσ₁; exact hL
    obtain ⟨σ₂, hσ₂, x₂⟩ := (Exec.read (w := w) 1 σ₁ (by subst hσ₁; exact hinp')
      (by omega)).named
    have hL₂ : σ₂.live = 0 :: L := by subst hσ₂; exact hL₁
    obtain ⟨σ₃, hσ₃, x₃⟩ := (Exec.push (w := w) 0 1 σ₂ (by rw [hL₂]; rfl)
      (by subst hσ₂; rw [show ({ σ₁.setVar 1 e.2 with inp := _ } : HState).used = σ₁.used
        from rfl, hu₁]; omega)).named
    have hu₃ : σ₃.used = σ.used + 2 := by
      subst hσ₃; rw [HState.used_push hL₂ hL0, show σ₂.used = σ₁.used by subst hσ₂; rfl, hu₁]
    obtain ⟨σ₄, hσ₄, x₄⟩ := (Exec.read (w := w) 1 σ₃ (by subst hσ₃ hσ₂; rfl)
      (by omega)).named
    obtain ⟨σ₅, hσ₅, x₅⟩ := (Exec.alu (w := w) .eq 2 1 0 σ₄
      (by simp only [AluOp.eval]; split_ifs <;> omega)).named
    obtain ⟨σ₆, hσ₆, x₆⟩ := (Exec.alu (w := w) .sub 2 3 2 σ₅
      (by subst hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp [AluOp.eval, h3]; omega)).named
    have hb : Exec w storeBody σ 6 σ₆ := x₁.seq (x₂.seq (x₃.seq (x₄.seq (x₅.seq x₆))))
    have gu : σ₆.used = σ.used + 2 := by rw [← hu₃]; subst hσ₆ hσ₅ hσ₄; rfl
    have gL : σ₆.live = 0 :: L := by subst hσ₆ hσ₅ hσ₄ hσ₃; exact hL₂
    have g0 : σ₆.var 0 = n := by subst hσ₆ hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp [h0]
    have g3 : σ₆.var 3 = 1 := by subst hσ₆ hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp [h3]
    have g1 : σ₆.var 1 = front n es := by subst hσ₆ hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp
    have g2 : σ₆.var 2 = (if es = [] then 0 else 1) := by
      subst hσ₆ hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp [AluOp.eval, h0, h3, flag_eq hes']
    have gi : σ₆.inp = after n rest es := by subst hσ₆ hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; rfl
    have ga : σ₆.arr 0 = σ.arr 0 ++ [e.1, e.2] := by
      subst hσ₆ hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp [h1v, front]
    obtain ⟨σ', hl, ga', gi'⟩ := ih σ₆ hes' (by omega) gL g0 g3 g1 gi g2
    refine ⟨σ', (Exec.loopT (by simp [h2]) hb hl).cast (by simp; ring), ?_, gi'⟩
    rw [ga', ga]
    simp [flat]

/-- `storeEdges` stores the stream of `m` edges in `7 m + 8` operations. -/
theorem storeEdges_spec {n : ℕ} {es : List (ℕ × ℕ)} {rest : List ℕ}
    (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hm : 2 * es.length < 2 ^ w) :
    ∃ σ', Exec w storeEdges (HState.start (n :: flat es ++ n :: rest)) (7 * es.length + 8) σ' := by
  obtain ⟨hhd, -⟩ := front_spec hes
  have hinp : (HState.start (n :: flat es ++ n :: rest)).inp =
      n :: (front n es :: after n rest es) := by
    rw [← stream_eq]; rfl
  obtain ⟨σ₁, hσ₁, x₁⟩ := (Exec.read (w := w) 0 _ hinp hn).named
  obtain ⟨σ₂, hσ₂, x₂⟩ := (Exec.const (w := w) 3 1 σ₁ hw).named
  obtain ⟨σ₃, hσ₃, x₃⟩ := (Exec.const (w := w) 5 0 σ₂ (by omega)).named
  obtain ⟨σ₄, hσ₄, x₄⟩ := (Exec.read (w := w) 1 σ₃ (by subst hσ₃ hσ₂ hσ₁; rfl)
    (by omega)).named
  obtain ⟨σ₅, hσ₅, x₅⟩ := (Exec.alu (w := w) .eq 2 1 0 σ₄
    (by simp only [AluOp.eval]; split_ifs <;> omega)).named
  obtain ⟨σ₆, hσ₆, x₆⟩ := (Exec.alu (w := w) .sub 2 3 2 σ₅
    (by subst hσ₅ hσ₄ hσ₃ hσ₂; simp [AluOp.eval]; omega)).named
  have hp : Exec w storeInit _ 6 σ₆ := x₁.seq (x₂.seq (x₃.seq (x₄.seq (x₅.seq x₆))))
  have h5 : σ₆.var 5 = 0 := by subst hσ₆ hσ₅ hσ₄ hσ₃; simp
  have hlive : σ₆.live = [] := by subst hσ₆ hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; rfl
  have hused : σ₆.used = 0 := by simp [HState.used, hlive, usedOf]
  obtain ⟨σ', hl, -, -⟩ := storeLoop_spec (rest := rest) (L := []) List.not_mem_nil hn es
    (σ₆.alloc 0 (σ₆.var 5)) hes
    (by simpa [HState.alloc, HState.used, usedOf, hlive, h5] using hm)
    (by simp [HState.alloc, hlive])
    (by subst hσ₆ hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp [HState.alloc])
    (by subst hσ₆ hσ₅ hσ₄ hσ₃ hσ₂; simp [HState.alloc])
    (by subst hσ₆ hσ₅ hσ₄; simp [HState.alloc])
    (by subst hσ₆ hσ₅ hσ₄; rfl)
    (by subst hσ₆ hσ₅ hσ₄ hσ₃ hσ₂ hσ₁; simp [HState.alloc, AluOp.eval, flag_eq hes])
  have hs := Exec.scope (A := 0) (e := 5) (by simp [hlive]) (by rw [hused, h5]; omega) hl
  exact ⟨_, (Exec.seq hp hs).cast (by rw [h5]; ring)⟩

/-- **Storing an edge stream in linear time**, against `T(G, H)`: with words of
`κ ⌈log₂ (n + 2)⌉` bits for `κ ≥ 3`, `T(G, H) ≤ 7 (7 |E(G)| + 8)` for the compiled
`storeEdges`, over all numberings, list orders and initial memories. -/
theorem storeEdges_time {κ n : ℕ} (hκ : 3 ≤ κ) (G H : Graph n) :
    Time .edges κ (compile storeEdges) G H ≤ ((7 * (7 * edgeCount G + 8) : ℕ) : ℕ∞) := by
  refine time_compile_le_of fun G' H' hG _ x y hx _ => ?_
  obtain ⟨eG⟩ := hG
  obtain ⟨es, hes, rfl⟩ := hx
  have hm : edgeCount G = es.length := by rw [edgeCount_iso eG, hes.length_eq]
  have hlen : es.length ≤ n * n := by
    simpa using (List.Nodup.of_map _ hes.1).length_le_card
  have hcube : (n + 2) ^ 3 ≤ 2 ^ wordSize κ n :=
    (Nat.pow_le_pow_right (by omega) hκ).trans (pow_le_two_pow_wordSize κ n)
  have hn : n < 2 ^ wordSize κ n := lt_two_pow_wordSize (by omega) (by omega)
  have h2m : 2 * es.length < 2 ^ wordSize κ n := by
    have : 2 * (n * n) < (n + 2) ^ 3 := by nlinarith
    omega
  have hinp : (n :: pairWords es ++ [n]) ++ y =
      n :: flat (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) ++ n :: y := by
    simp [pairWords_eq]
  rw [hinp]
  obtain ⟨σ', h⟩ := storeEdges_spec (w := wordSize κ n) (n := n)
    (es := es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) (rest := y)
    (lt_two_pow_wordSize (by omega) (by omega)) hn
    (by simp only [List.mem_map]; rintro _ ⟨⟨u, v⟩, -, rfl⟩; exact ⟨u.2, v.2⟩)
    (by simpa using h2m)
  exact ⟨_, σ', h, by simp [hm]⟩

end GraphLinear.Structured
