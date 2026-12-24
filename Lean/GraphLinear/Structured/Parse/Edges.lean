import GraphLinear.Structured.Parse.Basic

/-!
# Parsing the edge grammars

The bodies of the parsers of the two edge grammars, run after the header `n` has been read
into the variable `t`, with the capacity `cap` in `t + 2`:

* `edgesBody`: the edges `u₀, v₀, u₁, v₁, …` closed by the marker `n` (`Format.edges`); the
  words of each edge are stored by pushes while the edges are counted, and the loop stops at
  the marker or when `cap` edges have been stored and a further edge starts;
* `countedBody`: the number `m` of edges and then the edges (`Format.edgesCounted`); if
  `m > cap` the parser stops at once.
-/

namespace GraphLinear.Structured.Parse

open Machine Input Incidence

variable {w : ℕ}

/-! ### Edge streams with a marker -/

/-- One round: store the current word and the next one, count the edge, read the next word and
continue while it is a vertex and fewer than `cap` edges are stored. Eight operations. -/
def edgesRound (t a : ℕ) : Stmt :=
  .seq (.push a (t + 6)) <| .seq (.read (t + 6)) <| .seq (.push a (t + 6)) <|
    .seq (.alu .add (t + 1) (t + 1) (t + 4)) <| .seq (.read (t + 6)) <|
      .seq (.alu .lt (t + 7) (t + 6) t) <| .seq (.alu .lt (t + 8) (t + 1) (t + 2))
        (.alu .mul (t + 7) (t + 7) (t + 8))

theorem ite_mul_ite (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0) * if q then 1 else 0 : ℕ) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem edgesLoop_wp {t a n cap U : ℕ} {es : List (ℕ × ℕ)} {rest : List ℕ} {L : List ℕ}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hn : n < 2 ^ w) (h1w : 1 < 2 ^ w)
    (hU : U + 2 * min es.length cap < 2 ^ w) (hL0 : a ∉ L) {σ : HState}
    (h0 : σ.var t = n) (h2 : σ.var (t + 2) = cap) (h4 : σ.var (t + 4) = 1)
    (h1 : σ.var (t + 1) = 0) (h6 : σ.var (t + 6) = front n es) (hin : σ.inp = after n rest es)
    (h7 : σ.var (t + 7) = if 0 < min es.length cap then 1 else 0) (ha : σ.arr a = [])
    (hL : σ.live = a :: L) (hu : σ.used = U) :
    WP w (.loop (t + 7) (edgesRound t a)) (fun c τ => c = 9 * min es.length cap + 1 ∧
      τ.var (t + 1) = min es.length cap ∧
      τ.var (t + 6) = front n (es.drop (min es.length cap)) ∧
      τ.inp = after n rest (es.drop (min es.length cap)) ∧
      τ.arr a = flat (es.take (min es.length cap)) ∧ τ.used = U + 2 * min es.length cap) σ := by
  set N := min es.length cap with hN
  have hf := fun i => front_drop_le (i := i) hes
  refine wp_loop_count_const N (fun i τ => τ.var t = n ∧ τ.var (t + 2) = cap ∧
      τ.var (t + 4) = 1 ∧ τ.var (t + 1) = i ∧ τ.var (t + 6) = front n (es.drop i) ∧
      τ.inp = after n rest (es.drop i) ∧ τ.var (t + 7) = (if i < N then 1 else 0) ∧
      τ.arr a = flat (es.take i) ∧ τ.live = a :: L ∧ τ.used = U + 2 * i) 8 ?_ ?_ ?_ ?_
  · rintro i τ hi ⟨-, -, -, -, -, -, h7, -⟩
    rw [h7]; split_ifs <;> simp <;> omega
  · rintro i τ hi ⟨g0, g2, g4, g1, g6, gin, g7, ga, gL, gu⟩
    have hil : i < es.length := lt_of_lt_of_le hi (min_le_left _ _)
    have hic : i < cap := lt_of_lt_of_le hi (min_le_right _ _)
    have he := hes es[i] (List.getElem_mem hil)
    have hl : (flat (es.take i)).length = 2 * i := by
      rw [length_flat, List.length_take]; omega
    wp_simp [edgesRound, gin, after_drop rest hil, g0, g2, g4, g1, g6, gL, ga, gu,
      front_drop hil, HState.used_setArr_top, hL0]
    simp only [hl, flat_take_succ hil, List.append_assoc, List.cons_append, List.nil_append,
      ite_mul_ite, front_lt_iff hes]
    have hNw : N < 2 ^ w := by omega
    refine ⟨by omega, by omega, by omega, by omega, (hf _).trans_lt hn, by split_ifs <;> omega,
      by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, trivial, by omega⟩
  · rintro τ ⟨-, -, -, g1, g6, gin, -, ga, -, gu⟩
    exact ⟨by ring, g1, g6, gin, ga, gu⟩
  · exact ⟨h0, h2, h4, h1, by simpa using h6, by simpa using hin, by simpa using h7,
      by simp [ha, flat], hL, by simp [hu]⟩

/-- The parser of edge streams with a marker, after the header: store the edges, at most
`cap` of them, and set the flag if a further edge starts; then run `k`. -/
def edgesBody (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (t + 4) 1) <| .seq (.const (t + 1) 0) <| .scope a (t + 1) <|
    .seq (.read (t + 6)) <| .seq (.alu .lt (t + 7) (t + 6) t) <|
      .seq (.alu .lt (t + 8) (t + 1) (t + 2)) <| .seq (.alu .mul (t + 7) (t + 7) (t + 8)) <|
        .seq (.loop (t + 7) (edgesRound t a)) <| .seq (.alu .lt (t + 3) (t + 6) t) <|
          .seq (.alu .add (t + 1) (t + 1) (t + 1)) k

theorem edgesBody_wp {t a n cap : ℕ} {G : Graph n} {es : List (Fin n × Fin n)}
    (hes : IsEdgeList G es) {rest : List ℕ} {k : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (hw : 2 * (n + n * n + 1) < 2 ^ w) (hu : σ.used + 2 * edgeCount G < 2 ^ w)
    (h0 : σ.var t = n) (h2 : σ.var (t + 2) = cap) (hin : σ.inp = flat (vals es) ++ n :: rest)
    (ha : a ∉ σ.live)
    (hok : edgeCount G ≤ cap → OkCont w t a n G rest (18 * (n + edgeCount G + 1)) σ k Q)
    (hfail : cap < edgeCount G →
      FailCont w t a n (2 * (n + cap) + 1) (18 * (n + cap + 1)) σ k Q) :
    WP w (edgesBody t a k) Q σ := by
  have hes' := vals_lt es
  have hlen : (vals es).length = edgeCount G := by rw [length_vals, hes.length_eq]
  have hm := two_mul_edgeCount_add_le G
  have hinp : σ.inp = front n (vals es) :: after n rest (vals es) := by rw [hin, stream_eq]
  have hf := front_drop_le (i := 0) hes'
  have hf0 : front n (vals es) < n ↔ 0 < (vals es).length := by
    simpa using front_lt_iff (i := 0) hes'
  have hn : n < 2 ^ w := by omega
  wp_simp [edgesBody, hinp, h0, h2, ha]
  simp only [ite_mul_ite, hf0]
  refine ⟨by omega, by omega, hf.trans_lt hn, by split_ifs <;> omega, by split_ifs <;> omega,
    by split_ifs <;> omega, ?_⟩
  refine ((edgesLoop_wp (U := σ.used) (L := σ.live) (cap := cap) (rest := rest) hes' hn
    (by omega) (by omega) ha (by simp [h0]) (by simp [h2]) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)
    (by simp [HState.used_alloc, ha])).frame').mono fun c τ ⟨⟨hc, g1, g6, gin, ga, gu⟩, hfr⟩ => ?_
  have g0 : τ.var t = n := by
    rw [hfr.var t (by simp [edgesRound, Stmt.Assigns])]; simp [h0]
  have hW : Window t a σ ((τ.setVar (t + 3) (if τ.var (t + 6) < τ.var t then 1 else 0)).setVar
      (t + 1) (τ.var (t + 1) + τ.var (t + 1))) := by
    refine ⟨fun x hx => ?_, fun A hA => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [HState.setVar_apply, show x ≠ t + 1 by omega, show x ≠ t + 3 by omega,
        ↓reduceIte]
      rw [hfr.var x (by simp only [edgesRound, Stmt.Assigns, false_or]; omega)]
      simp [show x ≠ t + 7 by omega, show x ≠ t + 8 by omega, show x ≠ t + 6 by omega,
        show x ≠ t + 1 by omega, show x ≠ t + 4 by omega]
    · rw [HState.setVar_arr, HState.setVar_arr, hfr.arr A (by simp [edgesRound, Stmt.Writes, hA])]
      simp [hA]
    · simp [hfr.live]
    · rw [HState.setVar_out, HState.setVar_out, hfr.out (by simp [edgesRound, Stmt.Prints])]
      simp
    · rw [HState.setVar_tape, HState.setVar_tape,
        (hfr.tape (by simp [edgesRound, Stmt.Moves])).1]
      simp
    · rw [HState.setVar_head, HState.setVar_head,
        (hfr.tape (by simp [edgesRound, Stmt.Moves])).2]
      simp
  simp only [g0, g6, g1, front_lt_iff hes'] at hW ⊢
  refine ⟨by split_ifs <;> omega, by omega, ?_⟩
  by_cases hcase : edgeCount G ≤ cap
  · have hN : min (vals es).length cap = (vals es).length := by omega
    simp only [hN] at hc gin ga gu hW ⊢
    refine (hok hcase _ (c + 9) ⟨hW, ⟨es, hes, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ (by omega)).mono
      fun c' τ' h => post_congr h (by omega)
    · simp [ga]
    · simp [length_vals]; ring
    · simp [g0]
    · simp
    · simp [gu, hlen]
    · simp [gin, after]
  · have hN : min (vals es).length cap = cap := by omega
    simp only [hN] at hc gin ga gu hW ⊢
    refine (hfail (by omega) _ (c + 9) ⟨hW, ?_, ?_, ?_, ⟨2 * cap + 1, by omega, ?_⟩⟩
      (by omega)).mono fun c' τ' h => post_congr h (by omega)
    · simp [g0]
    · simp; omega
    · simp [gu, ga, length_flat]; omega
    · simp only [HState.setVar_inp, gin, hin]
      exact (drop_flat_marker rest (by omega)).symm

/-! ### Counted edge lists -/

/-- One round: read and store the two words of an edge, count it, and continue while fewer than
`m` edges are stored. Six operations. -/
def countedRound (t a : ℕ) : Stmt :=
  .seq (.read (t + 6)) <| .seq (.push a (t + 6)) <| .seq (.read (t + 6)) <|
    .seq (.push a (t + 6)) <| .seq (.alu .add (t + 1) (t + 1) (t + 4))
      (.alu .lt (t + 7) (t + 1) (t + 5))

/-- The loop of `countedBody` runs `N` rounds, where `N` is `0` or the number of edges. -/
theorem countedLoop_wp {t a n U N : ℕ} {es : List (ℕ × ℕ)} {rest L : List ℕ}
    (hN : N = 0 ∨ N = es.length) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hn : n < 2 ^ w)
    (h1w : 1 < 2 ^ w) (hU : U + 2 * N < 2 ^ w) (hL0 : a ∉ L) {σ : HState}
    (h4 : σ.var (t + 4) = 1) (h5 : σ.var (t + 5) = es.length) (h1 : σ.var (t + 1) = 0)
    (hin : σ.inp = flat es ++ rest) (h7 : σ.var (t + 7) = if 0 < N then 1 else 0)
    (ha : σ.arr a = []) (hL : σ.live = a :: L) (hu : σ.used = U) :
    WP w (.loop (t + 7) (countedRound t a)) (fun c τ => c = 7 * N + 1 ∧ τ.var (t + 1) = N ∧
      τ.inp = flat (es.drop N) ++ rest ∧ τ.arr a = flat (es.take N) ∧ τ.used = U + 2 * N) σ := by
  refine wp_loop_count_const N (fun i τ => τ.var (t + 4) = 1 ∧ τ.var (t + 5) = es.length ∧
      τ.var (t + 1) = i ∧ τ.inp = flat (es.drop i) ++ rest ∧
      τ.var (t + 7) = (if i < N then 1 else 0) ∧ τ.arr a = flat (es.take i) ∧
      τ.live = a :: L ∧ τ.used = U + 2 * i) 6 ?_ ?_ ?_ ?_
  · rintro i τ hi ⟨-, -, -, -, h7, -⟩
    rw [h7]; split_ifs <;> simp <;> omega
  · rintro i τ hi ⟨g4, g5, g1, gin, g7, ga, gL, gu⟩
    have hil : i < es.length := by omega
    have he := hes es[i] (List.getElem_mem hil)
    have hl : (flat (es.take i)).length = 2 * i := by
      rw [length_flat, List.length_take]; omega
    wp_simp [countedRound, gin, flat_drop_cons hil, g4, g5, g1, gL, ga, gu,
      HState.used_setArr_top, hL0, List.cons_append]
    simp only [hl, flat_take_succ hil, List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by split_ifs <;> omega,
      by split_ifs <;> omega, trivial, by omega⟩
  · rintro τ ⟨-, -, g1, gin, -, ga, -, gu⟩
    exact ⟨by ring, g1, gin, ga, gu⟩
  · exact ⟨h4, h5, h1, by simpa using hin, h7, by simp [ha, flat], hL, by simp [hu]⟩

/-- The parser of counted edge lists, after the header: read the number `m` of edges, set the
flag if `m > cap`, and otherwise store the `m` edges; then run `k`. -/
def countedBody (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (t + 4) 1) <| .seq (.read (t + 5)) <|
    .seq (.alu .lt (t + 3) (t + 2) (t + 5)) <| .seq (.const (t + 1) 0) <| .scope a (t + 1) <|
      .seq (.alu .sub (t + 7) (t + 4) (t + 3)) <| .seq (.alu .lt (t + 8) (t + 1) (t + 5)) <|
        .seq (.alu .mul (t + 7) (t + 7) (t + 8)) <| .seq (.loop (t + 7) (countedRound t a)) <|
          .seq (.alu .add (t + 1) (t + 1) (t + 1)) k

theorem countedBody_wp {t a n cap : ℕ} {G : Graph n} {es : List (Fin n × Fin n)}
    (hes : IsEdgeList G es) {rest : List ℕ} {k : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (hw : 2 * (n + n * n + 1) < 2 ^ w) (hu : σ.used + 2 * edgeCount G < 2 ^ w)
    (h0 : σ.var t = n) (h2 : σ.var (t + 2) = cap)
    (hin : σ.inp = es.length :: flat (vals es) ++ rest) (ha : a ∉ σ.live)
    (hok : edgeCount G ≤ cap → OkCont w t a n G rest (18 * (n + edgeCount G + 1)) σ k Q)
    (hfail : cap < edgeCount G →
      FailCont w t a n (2 * (n + cap) + 1) (18 * (n + cap + 1)) σ k Q) :
    WP w (countedBody t a k) Q σ := by
  have hes' := vals_lt es
  have hlen : (vals es).length = edgeCount G := by rw [length_vals, hes.length_eq]
  have hlen' : es.length = edgeCount G := hes.length_eq
  have hm := two_mul_edgeCount_add_le G
  have hn : n < 2 ^ w := by omega
  set N := if edgeCount G ≤ cap then edgeCount G else 0 with hNdef
  have hN : N = 0 ∨ N = (vals es).length := by
    rw [hNdef, hlen]; split_ifs <;> simp
  have hflag : ((1 - if cap < edgeCount G then 1 else 0) * if 0 < edgeCount G then 1 else 0) =
      if 0 < N then 1 else 0 := by
    rw [hNdef]; split_ifs <;> omega
  wp_simp [countedBody, hin, h0, h2, ha, hlen', List.cons_append]
  rw [hflag]
  refine ⟨by omega, by omega, by split_ifs <;> omega, by omega, by split_ifs <;> omega,
    by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
  refine ((countedLoop_wp (U := σ.used) (L := σ.live) (rest := rest) hN hes' hn (by omega)
    (by omega) ha (by simp) (by simpa using hlen.symm) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp [HState.used_alloc, ha])).frame').mono
    fun c τ ⟨⟨hc, g1, gin, ga, gu⟩, hfr⟩ => ?_
  have g0 : τ.var t = n := by
    rw [hfr.var t (by simp [countedRound, Stmt.Assigns])]; simp [h0]
  have g3 : τ.var (t + 3) = if cap < edgeCount G then 1 else 0 := by
    rw [hfr.var (t + 3) (by simp [countedRound, Stmt.Assigns])]; simp
  have hW : Window t a σ (τ.setVar (t + 1) (τ.var (t + 1) + τ.var (t + 1))) := by
    refine ⟨fun x hx => ?_, fun A hA => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [HState.setVar_apply, show x ≠ t + 1 by omega, ↓reduceIte]
      rw [hfr.var x (by simp only [countedRound, Stmt.Assigns, false_or]; omega)]
      simp [show x ≠ t + 7 by omega, show x ≠ t + 8 by omega, show x ≠ t + 5 by omega,
        show x ≠ t + 1 by omega, show x ≠ t + 4 by omega, show x ≠ t + 3 by omega]
    · rw [HState.setVar_arr, hfr.arr A (by simp [countedRound, Stmt.Writes, hA])]
      simp [hA]
    · simp [hfr.live]
    · rw [HState.setVar_out, hfr.out (by simp [countedRound, Stmt.Prints])]
      simp
    · rw [HState.setVar_tape, (hfr.tape (by simp [countedRound, Stmt.Moves])).1]
      simp
    · rw [HState.setVar_head, (hfr.tape (by simp [countedRound, Stmt.Moves])).2]
      simp
  rw [g1] at hW ⊢
  refine ⟨by omega, ?_⟩
  by_cases hcase : edgeCount G ≤ cap
  · have hNm : N = (vals es).length := by rw [hlen]; simp [hNdef, hcase]
    rw [hNm] at hc gin ga gu hW ⊢
    refine (hok hcase _ (c + 9) ⟨hW, ⟨es, hes, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ (by omega)).mono
      fun c' τ' h => post_congr h (by omega)
    · simp [ga]
    · simp [length_vals]; ring
    · simp [g0]
    · simp [g3]; omega
    · simp [gu, hlen]
    · simp [gin, flat]
  · have hN0 : N = 0 := by simp [hNdef, hcase]
    rw [hN0] at hc gin ga gu hW ⊢
    refine (hfail (by omega) _ (c + 9) ⟨hW, ?_, ?_, ?_, ⟨1, by omega, ?_⟩⟩
      (by omega)).mono fun c' τ' h => post_congr h (by omega)
    · simp [g0]
    · simp [g3]; omega
    · simp [gu, ga, flat]
    · simp [gin, hin]

end GraphLinear.Structured.Parse
