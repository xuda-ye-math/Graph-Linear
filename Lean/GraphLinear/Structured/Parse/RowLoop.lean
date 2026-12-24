import GraphLinear.Structured.Parse.Basic

/-!
# The loop over the rows

The parsers of the two row grammars share their outer loop (`rowBody`): for each vertex
`v = 0, 1, …, n - 1` a row reader `rd` reads the row of `v` and appends the pairs `(v, u)` for
its entries `u > v` to the array `a` (`RowReader`); after each row the number of entries read so
far is compared with `2 cap`, and the loop stops with the flag set as soon as it is exceeded.

`rowBody_wp`: on the rows of a row presentation of `G` (each row encoded by `enc`, one word
longer than the row), if `|E(G)| ≤ cap` the parser stores the edges read at their smaller
endpoint (`keptEdges`), an edge list of `G`, and reads exactly the presentation; if
`|E(G)| > cap` it stops after at most `2 (n + cap) - 1` words with the flag set. In both cases
it costs at most `18 (n + min(|E(G)|, cap) + 1)` operations.

Variables: `t + 5` the vertex `v`, `t + 8` the number of entries read, `t + 9` the bound
`2 cap`, `t + 10` the loop flag, `t + 11` scratch; the reader may also use `t + 6` and `t + 7`.
-/

namespace GraphLinear.Structured.Parse

open Machine Input Incidence

variable {w : ℕ}

/-- `rd` reads the row `r` of the vertex `v`, encoded as `enc r`, and appends the pairs
`(v, u)` for its entries `u > v` to the most recent array `a`, counting them in `t + 1` and the
entries in `t + 8`, at a cost of at most `9 |r| + 3`. -/
def RowReader (w t a n : ℕ) (enc : List ℕ → List ℕ) (rd : Stmt) : Prop :=
  ∀ (v : ℕ) (r z : List ℕ) (P : List (ℕ × ℕ)) (U e : ℕ) (σ : HState), v < n →
    (∀ u ∈ r, u < n) → r.length < n → σ.var t = n → σ.var (t + 4) = 1 → σ.var (t + 5) = v →
    σ.inp = enc r ++ z → σ.arr a = flat P → σ.var (t + 1) = P.length → σ.var (t + 8) = e →
    σ.live.head? = some a → a ∉ σ.live.tail → σ.used = U + 2 * P.length →
    U + 2 * (P ++ keep v r).length < 2 ^ w → e + r.length < 2 ^ w → n < 2 ^ w → 1 < 2 ^ w →
    WP w rd (fun c τ => c ≤ 9 * r.length + 3 ∧ τ.inp = z ∧ τ.arr a = flat (P ++ keep v r) ∧
      τ.var (t + 1) = (P ++ keep v r).length ∧ τ.var (t + 8) = e + r.length ∧
      τ.used = U + 2 * (P ++ keep v r).length) σ

/-- The syntactic footprint of a row reader: it assigns only `t + 1`, `t + 6`, `t + 7`,
`t + 8`, `t + 11`, writes only `a`, and neither prints nor uses the tape. -/
structure RowFootprint (t a : ℕ) (s : Stmt) : Prop where
  assigns : ∀ x, s.Assigns x → x = t + 1 ∨ x = t + 6 ∨ x = t + 7 ∨ x = t + 8 ∨ x = t + 11
  writes : ∀ A, s.Writes A → A = a
  prints : ¬ s.Prints
  moves : ¬ s.Moves

/-- One round: read a row, set the flag if more than `2 cap` entries have been read, and go on
with the next vertex unless the flag is set or all vertices are done. -/
def rowRound (rd : Stmt) (t : ℕ) : Stmt :=
  .seq rd <| .seq (.alu .lt (t + 3) (t + 9) (t + 8)) <|
    .seq (.alu .add (t + 5) (t + 5) (t + 4)) <| .seq (.alu .lt (t + 10) (t + 5) t) <|
      .seq (.alu .sub (t + 11) (t + 4) (t + 3)) (.alu .mul (t + 10) (t + 10) (t + 11))

/-- The rows from the `i`-th on, encoded, followed by `rest`. -/
def rowsFrom (enc : List ℕ → List ℕ) {n : ℕ} (l : Fin n → List (Fin n)) (i : ℕ)
    (rest : List ℕ) : List ℕ :=
  (((rowWords l).drop i).map enc).flatten ++ rest

theorem rowsFrom_succ (enc : List ℕ → List ℕ) {n : ℕ} (l : Fin n → List (Fin n)) {i : ℕ}
    (hi : i < n) (rest : List ℕ) :
    rowsFrom enc l i rest = enc (rowAt l i) ++ rowsFrom enc l (i + 1) rest := by
  simp [rowsFrom, rowWords_drop l hi]

theorem rowsFrom_n (enc : List ℕ → List ℕ) {n : ℕ} (l : Fin n → List (Fin n))
    (rest : List ℕ) : rowsFrom enc l n rest = rest := by
  simp [rowsFrom, rowWords_drop_n]

/-- After `i` rows, `S(i) + i` words have been read. -/
theorem rowsFrom_drop {enc : List ℕ → List ℕ} (henc : ∀ r, (enc r).length = r.length + 1)
    {n : ℕ} (l : Fin n → List (Fin n)) (rest : List ℕ) :
    ∀ i ≤ n, (rowsFrom enc l 0 rest).drop (entriesUpTo l i + i) = rowsFrom enc l i rest := by
  intro i hi
  induction i with
  | zero => simp [entriesUpTo]
  | succ i ih =>
    rw [entriesUpTo_succ, show entriesUpTo l i + (rowAt l i).length + (i + 1) =
      (entriesUpTo l i + i) + (enc (rowAt l i)).length by rw [henc]; ring, ← List.drop_drop,
      ih (by omega), rowsFrom_succ enc l (by omega), List.drop_left]

theorem ite_lt_two_pow (p : Prop) [Decidable p] (h1w : 1 < 2 ^ w) :
    (if p then 1 else 0) < 2 ^ w := by
  split_ifs <;> omega

/-- **The loop over the rows.** -/
theorem rowLoop_wp {t a n cap U : ℕ} {enc : List ℕ → List ℕ} {rd : Stmt}
    (hrd : RowReader w t a n enc rd) (hfp : RowFootprint t a rd) {G : Graph n}
    {l : Fin n → List (Fin n)} (hl : IsNeighbourRows G l) {rest L : List ℕ} (hL0 : a ∉ L)
    (hw : 2 * (n + n * n + 1) < 2 ^ w) (hUw : U + 2 * edgeCount G < 2 ^ w) {σ : HState}
    (h0 : σ.var t = n) (h1 : σ.var (t + 1) = 0) (h3 : σ.var (t + 3) = 0)
    (h4 : σ.var (t + 4) = 1) (h5 : σ.var (t + 5) = 0) (h8 : σ.var (t + 8) = 0)
    (h9 : σ.var (t + 9) = 2 * cap) (h10 : σ.var (t + 10) = if 0 < n then 1 else 0)
    (hin : σ.inp = rowsFrom enc l 0 rest) (ha : σ.arr a = []) (hL : σ.live = a :: L)
    (hU : σ.used = U) :
    WP w (.loop (t + 10) (rowRound rd t)) (fun c τ => τ.var t = n ∧ τ.live = a :: L ∧
      ∃ i ≤ n, τ.arr a = flat (keptUpTo l i) ∧ τ.var (t + 1) = (keptUpTo l i).length ∧
        τ.used = U + 2 * (keptUpTo l i).length ∧ τ.inp = rowsFrom enc l i rest ∧
        ((edgeCount G ≤ cap ∧ i = n ∧ τ.var (t + 3) = 0 ∧ c ≤ 18 * edgeCount G + 9 * n + 1) ∨
          (cap < edgeCount G ∧ 0 < i ∧ entriesUpTo l (i - 1) ≤ 2 * cap ∧
            τ.var (t + 3) = 1 ∧ c ≤ 9 * entriesUpTo l i + 9 * i + 1))) σ := by
  have hm := two_mul_edgeCount_add_le G
  have hn : n < 2 ^ w := by omega
  have h1w : 1 < 2 ^ w := by omega
  refine wp_loop (fun k τ => τ.var t = n ∧ τ.var (t + 4) = 1 ∧ τ.var (t + 9) = 2 * cap ∧
      τ.live = a :: L ∧ ∃ i ≤ n, τ.var (t + 5) = i ∧ τ.var (t + 8) = entriesUpTo l i ∧
        τ.arr a = flat (keptUpTo l i) ∧ τ.var (t + 1) = (keptUpTo l i).length ∧
        τ.used = U + 2 * (keptUpTo l i).length ∧ τ.inp = rowsFrom enc l i rest ∧
        k ≤ 9 * entriesUpTo l i + 9 * i ∧
        ((τ.var (t + 3) = 0 ∧ entriesUpTo l i ≤ 2 * cap ∧
            τ.var (t + 10) = if i < n then 1 else 0) ∨
          (τ.var (t + 3) = 1 ∧ 2 * cap < entriesUpTo l i ∧ 0 < i ∧
            entriesUpTo l (i - 1) ≤ 2 * cap ∧ τ.var (t + 10) = 0)))
    (fun τ => n - τ.var (t + 5)) ?_ ?_ ?_
  · rintro k τ ⟨g0, g4, g9, gL, i, hi, g5, g8, ga, g1, gu, gin, gk, hc⟩ hgo
    have hok : τ.var (t + 3) = 0 ∧ entriesUpTo l i ≤ 2 * cap ∧ i < n := by
      rcases hc with ⟨h3', he, h10'⟩ | ⟨-, -, -, -, h10'⟩
      · refine ⟨h3', he, ?_⟩
        by_contra hni; simp [h10', hni] at hgo
      · exact absurd h10' hgo
    obtain ⟨g3, he, hin'⟩ := hok
    have hS := entriesUpTo_le hl (Nat.succ_le_of_lt hin')
    rw [entriesUpTo_succ] at hS
    have hK := length_kept_le hl (j := (rowAt l i).length) hin'
    rw [List.take_length] at hK
    rw [rowRound, wp_seq]
    refine ((hrd i (rowAt l i) (rowsFrom enc l (i + 1) rest) (keptUpTo l i)
      U (entriesUpTo l i) τ hin' (rowAt_lt l i) (length_rowAt_lt hl hin') g0 g4 g5
      (by rw [gin, rowsFrom_succ enc l hin']) ga g1 g8 (by rw [gL]; rfl) (by rw [gL]; exact hL0)
      gu (by omega) (by omega) hn h1w).frame').mono fun c τ₁ ⟨hc₁, hf₁⟩ => ?_
    obtain ⟨hc₁, gin₁, ga₁, g1₁, g8₁, gu₁⟩ := hc₁
    have kv : ∀ x, x ≠ t + 1 → x ≠ t + 6 → x ≠ t + 7 → x ≠ t + 8 → x ≠ t + 11 →
        τ₁.var x = τ.var x := fun x h1 h6 h7 h8 h11 =>
      hf₁.var x fun hx => by rcases hfp.assigns x hx with h | h | h | h | h <;> contradiction
    have e0 := kv t (by omega) (by omega) (by omega) (by omega) (by omega)
    have e4 := kv (t + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
    have e5 := kv (t + 5) (by omega) (by omega) (by omega) (by omega) (by omega)
    have e9 := kv (t + 9) (by omega) (by omega) (by omega) (by omega) (by omega)
    have eL : τ₁.live = a :: L := by rw [hf₁.live, gL]
    rw [← keptUpTo_succ] at ga₁ g1₁ gu₁
    rw [← entriesUpTo_succ] at g8₁
    wp_simp [g8₁, e9, g9, e5, g5, e4, g4, e0, g0]
    refine ⟨ite_lt_two_pow _ h1w, by omega, ite_lt_two_pow _ h1w, by split_ifs <;> omega,
      by split_ifs <;> omega,
      ⟨eL, i + 1, hin', rfl, rfl, ga₁, g1₁, gu₁, gin₁, ?_, ?_⟩, by omega⟩
    · have := entriesUpTo_succ l i; omega
    · by_cases hx : 2 * cap < entriesUpTo l (i + 1)
      · exact Or.inr ⟨by simp [hx], hx, by omega, by simpa using he, by simp [hx]⟩
      · exact Or.inl ⟨by simp [hx], by omega, by simp [hx]⟩
  · rintro k τ ⟨g0, -, -, gL, i, hi, -, -, ga, g1, gu, gin, gk, hc⟩ hgo
    refine ⟨g0, gL, i, hi, ga, g1, gu, gin, ?_⟩
    rcases hc with ⟨g3, he, g10⟩ | ⟨g3, hlt, hpos, hprev, -⟩
    · have hin : i = n := by
        by_contra h; rw [g10] at hgo; simp at hgo; omega
      subst hin
      have := entriesUpTo_n hl
      exact Or.inl ⟨by omega, rfl, g3, by omega⟩
    · have := entriesUpTo_le hl hi
      exact Or.inr ⟨by omega, hpos, hprev, g3, by omega⟩
  · exact ⟨h0, h4, h9, hL, 0, Nat.zero_le _, h5, by simp [h8, entriesUpTo], by simp [ha, flat],
      by simp [h1], by simp [hU], by simpa using hin, by simp,
      Or.inl ⟨h3, by simp [entriesUpTo], h10⟩⟩

/-- The parser of a row grammar, after the header: for each vertex read its row with `rd`,
keep the entries above the vertex, and stop with the flag set as soon as more than `2 cap`
entries have been read; then run `k`. -/
def rowBody (rd : Stmt) (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (t + 4) 1) <| .seq (.const (t + 1) 0) <| .seq (.const (t + 3) 0) <|
    .seq (.const (t + 5) 0) <| .seq (.const (t + 8) 0) <|
      .seq (.alu .add (t + 9) (t + 2) (t + 2)) <| .seq (.alu .lt (t + 10) (t + 5) t) <|
        .scope a (t + 1) <| .seq (.loop (t + 10) (rowRound rd t)) <|
          .seq (.alu .add (t + 1) (t + 1) (t + 1)) k

theorem RowFootprint.loop {t a : ℕ} {rd : Stmt} (hfp : RowFootprint t a rd) :
    (∀ x, (Stmt.loop (t + 10) (rowRound rd t)).Assigns x → t + 1 ≤ x ∧ x ≤ t + 11) ∧
      (∀ A, (Stmt.loop (t + 10) (rowRound rd t)).Writes A → A = a) ∧
      ¬ (Stmt.loop (t + 10) (rowRound rd t)).Prints ∧
      ¬ (Stmt.loop (t + 10) (rowRound rd t)).Moves := by
  refine ⟨fun x hx => ?_, fun A hA => ?_, ?_, ?_⟩
  · simp only [rowRound, Stmt.Assigns] at hx
    rcases hx with hx | hx | hx | hx | hx | hx
    · rcases hfp.assigns x hx with h | h | h | h | h <;> omega
    all_goals omega
  · simp only [rowRound, Stmt.Writes, or_false] at hA
    exact hfp.writes A hA
  · simpa [rowRound, Stmt.Prints] using hfp.prints
  · simpa [rowRound, Stmt.Moves] using hfp.moves

/-- **The parser of a row grammar.** On the rows of a row presentation of `G`, each encoded by
`enc` in one more word than its entries, followed by `rest`: if `|E(G)| ≤ cap` the edges of `G`
read at their smaller endpoint are stored and exactly the rows are read; if `|E(G)| > cap` the
flag is set after at most `2 (n + cap) + 1` words. The cost is at most
`18 (n + |E(G)| + 1)`, respectively `18 (n + cap + 1)`. -/
theorem rowBody_wp {t a n cap : ℕ} {enc : List ℕ → List ℕ}
    (henc : ∀ r, (enc r).length = r.length + 1) {rd : Stmt} (hrd : RowReader w t a n enc rd)
    (hfp : RowFootprint t a rd) {G : Graph n} {l : Fin n → List (Fin n)}
    (hl : IsNeighbourRows G l) {rest : List ℕ} {k : Stmt} {Q : ℕ → HState → Prop}
    {σ : HState} (hw : 2 * (n + n * n + 1) < 2 ^ w) (hu : σ.used + 2 * edgeCount G < 2 ^ w)
    (hcap : cap ≤ n * n) (h0 : σ.var t = n) (h2 : σ.var (t + 2) = cap)
    (hin : σ.inp = rowsFrom enc l 0 rest) (ha : a ∉ σ.live)
    (hok : edgeCount G ≤ cap → OkCont w t a n G rest (18 * (n + edgeCount G + 1)) σ k Q)
    (hfail : cap < edgeCount G →
      FailCont w t a n (2 * (n + cap) + 1) (18 * (n + cap + 1)) σ k Q) :
    WP w (rowBody rd t a k) Q σ := by
  have hm := two_mul_edgeCount_add_le G
  have hn : n < 2 ^ w := by omega
  have h1w : 1 < 2 ^ w := by omega
  obtain ⟨fa, fw, fp, fm⟩ := hfp.loop
  wp_simp [rowBody, h0, h2, ha]
  refine ⟨by omega, by omega, ite_lt_two_pow _ h1w, by omega, ?_⟩
  refine ((rowLoop_wp (cap := cap) (U := σ.used) (L := σ.live) (rest := rest) hrd hfp hl ha hw hu
    (by simp [h0]) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp; ring) (by simp)
    (by simp [hin]) (by simp) (by simp) (by simp [HState.used_alloc, ha])).frame').mono
    fun c τ ⟨⟨g0, gL, i, hi, ga, g1, gu, gin, hc⟩, hfr⟩ => ?_
  have hW : Window t a σ (τ.setVar (t + 1) (τ.var (t + 1) + τ.var (t + 1))) := by
    refine ⟨fun x hx => ?_, fun A hA => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [HState.setVar_apply, show x ≠ t + 1 by omega, ↓reduceIte]
      rw [hfr.var x fun h => by have := fa x h; omega]
      simp [show x ≠ t + 10 by omega, show x ≠ t + 9 by omega, show x ≠ t + 8 by omega,
        show x ≠ t + 5 by omega, show x ≠ t + 3 by omega, show x ≠ t + 1 by omega,
        show x ≠ t + 4 by omega]
    · rw [HState.setVar_arr, hfr.arr A fun h => hA (fw A h)]
      simp [hA]
    · simp [hfr.live]
    · rw [HState.setVar_out, hfr.out fp]
      simp
    · rw [HState.setVar_tape, (hfr.tape fm).1]
      simp
    · rw [HState.setVar_head, (hfr.tape fm).2]
      simp
  refine ⟨by have := (keptUpTo_prefix l hi).length_le; rw [length_keptUpTo_n hl] at this; omega,
    ?_⟩
  rcases hc with ⟨hcase, rfl, g3, hcost⟩ | ⟨hcase, hpos, hprev, g3, hcost⟩
  · have hK := length_keptUpTo_n hl
    refine (hok hcase _ (c + 9) ⟨hW, ⟨keptEdges l, isEdgeList_keptEdges hl, ?_, ?_⟩, ?_, ?_, ?_,
      ?_⟩ (by omega)).mono fun c' τ' h => post_congr h (by omega)
    · simp only [HState.setVar_arr, ga, vals]; rw [map_val_keptEdges]
    · simp [g1, hK, (isEdgeList_keptEdges hl).length_eq]; ring
    · simp [g0]
    · simp [g3]
    · simp [gu, hK]
    · simp [gin, rowsFrom_n]
  · have hr := length_rowAt_lt hl (v := i - 1) (by omega)
    have hS := entriesUpTo_succ l (i - 1)
    rw [Nat.sub_add_cancel hpos] at hS
    refine (hfail hcase _ (c + 9) ⟨hW, ?_, ?_, ?_, ⟨entriesUpTo l i + i, by omega, ?_⟩⟩
      (by omega)).mono fun c' τ' h => post_congr h (by omega)
    · simp [g0]
    · simp [g3]
    · simp [gu, ga, length_flat]
    · simp only [HState.setVar_inp, gin, hin]
      exact (rowsFrom_drop henc l rest i hi).symm

end GraphLinear.Structured.Parse
