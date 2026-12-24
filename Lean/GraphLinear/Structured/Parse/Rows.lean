import GraphLinear.Structured.Parse.RowLoop

/-!
# Parsing the row grammars

The two row readers of the parsers of the row grammars, and the parsers themselves as
instances of `rowBody`:

* `readCounted` reads a row preceded by its length (`Format.rows`): it reads the length `d`
  and then `d` entries, counting down in `t + 6`;
* `readDelimited` reads a row closed by the delimiter `n` (`Format.rowsDelimited`): it reads
  entries until the delimiter, with the current word in `t + 7`.

Both keep the entries `u` above the vertex `v` of the row by appending `v, u` to the array `a`
(`keepEntry`). `countedRowsBody_wp` and `delimRowsBody_wp` state the parsers on every row
presentation of a graph.
-/

namespace GraphLinear.Structured.Parse

open Machine Input Incidence

variable {w : ℕ}

/-- Keep the current entry `u` (in `t + 7`) of the row of `v` (in `t + 5`) if `v < u`: append
`v, u` to the array `a` and count the pair in `t + 1`. At most five operations. -/
def keepEntry (t a : ℕ) : Stmt :=
  .seq (.alu .lt (t + 11) (t + 5) (t + 7)) <|
    .ite (t + 11) (.seq (.push a (t + 5)) <| .seq (.push a (t + 7))
      (.alu .add (t + 1) (t + 1) (t + 4))) .skip

theorem flat_append (P Q : List (ℕ × ℕ)) : flat (P ++ Q) = flat P ++ flat Q := by
  simp [flat, List.flatMap_append]

theorem keepEntry_wp {t a v u U : ℕ} {P : List (ℕ × ℕ)} {L : List ℕ} (hL0 : a ∉ L)
    (h1w : 1 < 2 ^ w) (hcap : U + 2 * (P ++ keep v [u]).length < 2 ^ w) {σ : HState}
    (h5 : σ.var (t + 5) = v) (h7 : σ.var (t + 7) = u) (h4 : σ.var (t + 4) = 1)
    (ha : σ.arr a = flat P) (h1 : σ.var (t + 1) = P.length) (hL : σ.live = a :: L)
    (hu : σ.used = U + 2 * P.length) :
    WP w (keepEntry t a) (fun c τ => c ≤ 5 ∧ τ.arr a = flat (P ++ keep v [u]) ∧
      τ.var (t + 1) = (P ++ keep v [u]).length ∧ τ.used = U + 2 * (P ++ keep v [u]).length ∧
      (∀ x, x ≠ t + 1 → x ≠ t + 11 → τ.var x = σ.var x) ∧ τ.inp = σ.inp ∧
      τ.live = σ.live) σ := by
  have hl : (flat P).length = 2 * P.length := length_flat P
  wp_simp [keepEntry, h5, h7]
  refine ⟨ite_lt_two_pow _ h1w, ?_⟩
  by_cases hvu : v < u
  · simp only [keep_singleton, hvu, ↓reduceIte, one_ne_zero, List.length_append,
      List.length_singleton] at hcap ⊢
    wp_simp [h5, h7, h4, h1, ha, hu, hL, HState.used_setArr_top, hL0, hl]
    exact ⟨by omega, by omega, by omega, le_refl _, by simp [flat], by omega,
      fun x h1 h11 => by simp [h1, h11]⟩
  · simp only [keep_singleton, hvu, ↓reduceIte, List.append_nil] at hcap ⊢
    wp_simp
    exact ⟨by omega, ha, h1, hu, fun x _ h11 => by simp [h11]⟩

theorem length_keep_take_le (v : ℕ) (r : List ℕ) (j : ℕ) :
    (keep v (r.take j)).length ≤ (keep v r).length := by
  conv_rhs => rw [← List.take_append_drop j r]
  rw [keep_append, List.length_append]; omega

theorem keep_take_append {v j : ℕ} {r : List ℕ} (hj : j < r.length) (P : List (ℕ × ℕ)) :
    P ++ keep v (r.take j) ++ keep v [r[j]] = P ++ keep v (r.take (j + 1)) := by
  rw [List.append_assoc, keep_take_succ v hj, keep_singleton]

theorem live_eq_cons {σ : HState} {a : ℕ} (h : σ.live.head? = some a) :
    σ.live = a :: σ.live.tail := by
  cases hl : σ.live with
  | nil => simp [hl] at h
  | cons b L => simp only [hl, List.head?_cons, Option.some.injEq] at h; rw [h]; rfl

/-! ### Rows preceded by their length -/

/-- One entry of a row preceded by its length: read it, count down, and keep it if it exceeds
the vertex. At most seven operations. -/
def countEntry (t a : ℕ) : Stmt :=
  .seq (.read (t + 7)) <| .seq (.alu .sub (t + 6) (t + 6) (t + 4)) (keepEntry t a)

/-- Read a row preceded by its length `d`: read `d`, add it to the entries read, and process
`d` entries. -/
def readCounted (t a : ℕ) : Stmt :=
  .seq (.read (t + 6)) <| .seq (.alu .add (t + 8) (t + 8) (t + 6))
    (.loop (t + 6) (countEntry t a))

theorem countLoop_wp {t a n v U : ℕ} {r z : List ℕ} {P : List (ℕ × ℕ)} {L : List ℕ}
    (hL0 : a ∉ L) (hr : ∀ u ∈ r, u < n) (hn : n < 2 ^ w) (h1w : 1 < 2 ^ w)
    (hrl : r.length < 2 ^ w) (hcap : U + 2 * (P ++ keep v r).length < 2 ^ w) {σ : HState}
    (h4 : σ.var (t + 4) = 1) (h5 : σ.var (t + 5) = v) (h6 : σ.var (t + 6) = r.length)
    (hin : σ.inp = r ++ z) (ha : σ.arr a = flat P) (h1 : σ.var (t + 1) = P.length)
    (hL : σ.live = a :: L) (hu : σ.used = U + 2 * P.length) :
    WP w (.loop (t + 6) (countEntry t a)) (fun c τ => c ≤ 8 * r.length + 1 ∧ τ.inp = z ∧
      τ.arr a = flat (P ++ keep v r) ∧ τ.var (t + 1) = (P ++ keep v r).length ∧
      τ.used = U + 2 * (P ++ keep v r).length) σ := by
  refine wp_loop_count_le r.length (fun j τ => τ.var (t + 4) = 1 ∧ τ.var (t + 5) = v ∧
      τ.var (t + 6) = r.length - j ∧ τ.inp = r.drop j ++ z ∧
      τ.arr a = flat (P ++ keep v (r.take j)) ∧
      τ.var (t + 1) = (P ++ keep v (r.take j)).length ∧ τ.live = a :: L ∧
      τ.used = U + 2 * (P ++ keep v (r.take j)).length) (fun _ => 7) ?_ ?_ ?_ ?_
  · rintro j τ hj ⟨-, -, g6, -⟩; rw [g6]; omega
  · rintro j τ hj ⟨g4, g5, g6, gin, ga, g1, gL, gu⟩
    have hu' := hr r[j] (List.getElem_mem hj)
    have hk := length_keep_take_le v r (j + 1)
    rw [List.drop_eq_getElem_cons hj, List.cons_append] at gin
    wp_simp [countEntry, gin, g4, g6]
    refine ⟨lt_trans hu' hn, by omega, ?_⟩
    refine (keepEntry_wp (P := P ++ keep v (r.take j)) (v := v) (u := r[j]) (U := U) hL0 h1w
      (by rw [keep_take_append hj]; simp only [List.length_append] at hcap hk ⊢; omega)
      (by simp [g5]) (by simp) (by simp [g4]) (by simp [ga]) (by simp [g1]) (by simp [gL])
      (by simp [gu])).mono fun c τ' ⟨hc, ga', g1', gu', hv', hin', hL'⟩ => ?_
    rw [keep_take_append hj] at ga' g1' gu'
    refine ⟨by omega, ?_, ?_, ?_, by simp [hin'], ga', by simpa using g1', by simp [hL', gL],
      by simpa using gu'⟩
    · rw [hv' _ (by omega) (by omega)]; simp [g4]
    · rw [hv' _ (by omega) (by omega)]; simp [g5]
    · rw [hv' _ (by omega) (by omega)]; simp; omega
  · rintro c τ hc ⟨-, -, -, gin, ga, g1, -, gu⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hc
    refine ⟨by omega, by simp [gin], by simpa using ga, by simpa using g1, by simpa using gu⟩
  · exact ⟨h4, h5, by simp [h6], by simp [hin], by simp [ha], by simp [h1], hL, by simp [hu]⟩

theorem readCounted_footprint (t a : ℕ) : RowFootprint t a (readCounted t a) where
  assigns x h := by
    simp only [readCounted, countEntry, keepEntry, Stmt.Assigns, false_or, or_false] at h
    omega
  writes A h := by simpa [readCounted, countEntry, keepEntry, Stmt.Writes] using h
  prints := by simp [readCounted, countEntry, keepEntry, Stmt.Prints]
  moves := by simp [readCounted, countEntry, keepEntry, Stmt.Moves]

/-- `readCounted` reads a row preceded by its length. -/
theorem readCounted_reader (t a n : ℕ) :
    RowReader w t a n (fun r => r.length :: r) (readCounted t a) := by
  intro v r z P U e σ hv hr hrn h0 h4 h5 hin ha h1 h8 hL hL' hu hcap he hn h1w
  have hLe := live_eq_cons hL
  wp_simp [readCounted, hin, h8, List.cons_append]
  refine ⟨by omega, by omega, ?_⟩
  refine ((countLoop_wp (U := U) (v := v) (z := z) hL' hr hn h1w (by omega) hcap (by simp [h4])
    (by simp [h5]) (by simp) (by simp) (by simp [ha]) (by simp [h1]) (by simpa using hLe)
    (by simp [hu])).frame').mono fun c τ ⟨⟨hc, gin, ga, g1, gu⟩, hf⟩ => ?_
  refine ⟨by omega, gin, ga, by simpa using g1, ?_, by simpa using gu⟩
  rw [hf.var (t + 8) (by simp [countEntry, keepEntry, Stmt.Assigns])]
  simp

/-! ### Rows closed by a delimiter -/

/-- The word at position `j` of a row `r` closed by the delimiter `n`. -/
def wordAt (r : List ℕ) (n j : ℕ) : ℕ := if h : j < r.length then r[j] else n

theorem wordAt_of_lt {r : List ℕ} {n j : ℕ} (hj : j < r.length) : wordAt r n j = r[j] := by
  simp [wordAt, hj]

theorem wordAt_le {r : List ℕ} {n : ℕ} (hr : ∀ u ∈ r, u < n) (j : ℕ) : wordAt r n j ≤ n := by
  unfold wordAt
  split_ifs with hj
  · exact (hr _ (List.getElem_mem hj)).le
  · exact le_rfl

theorem wordAt_lt_iff {r : List ℕ} {n j : ℕ} (hr : ∀ u ∈ r, u < n) :
    wordAt r n j < n ↔ j < r.length := by
  unfold wordAt
  split_ifs with hj
  · exact ⟨fun _ => hj, fun _ => hr _ (List.getElem_mem hj)⟩
  · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hj⟩

theorem drop_wordAt {r z : List ℕ} {n j : ℕ} (hj : j ≤ r.length) :
    (r ++ n :: z).drop j = wordAt r n j :: (r ++ n :: z).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  congr 1
  unfold wordAt
  split_ifs with h
  · exact List.getElem_append_left h
  · rw [List.getElem_append_right (by omega)]
    simp [show j - r.length = 0 by omega]

/-- One entry of a row closed by a delimiter: count it, keep it if it exceeds the vertex, read
the next word and continue unless it is the delimiter. At most eight operations. -/
def delimEntry (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 8) (t + 8) (t + 4)) <| .seq (keepEntry t a) <|
    .seq (.read (t + 7)) (.alu .lt (t + 6) (t + 7) t)

/-- Read a row closed by the delimiter `n`. -/
def readDelimited (t a : ℕ) : Stmt :=
  .seq (.read (t + 7)) <| .seq (.alu .lt (t + 6) (t + 7) t) (.loop (t + 6) (delimEntry t a))

theorem delimLoop_wp {t a n v U e : ℕ} {r z : List ℕ} {P : List (ℕ × ℕ)} {L : List ℕ}
    (hL0 : a ∉ L) (hr : ∀ u ∈ r, u < n) (hn : n < 2 ^ w) (h1w : 1 < 2 ^ w)
    (he : e + r.length < 2 ^ w) (hcap : U + 2 * (P ++ keep v r).length < 2 ^ w) {σ : HState}
    (h0 : σ.var t = n) (h4 : σ.var (t + 4) = 1) (h5 : σ.var (t + 5) = v)
    (h7 : σ.var (t + 7) = wordAt r n 0) (h6 : σ.var (t + 6) = if 0 < r.length then 1 else 0)
    (hin : σ.inp = (r ++ n :: z).drop 1) (h8 : σ.var (t + 8) = e) (ha : σ.arr a = flat P)
    (h1 : σ.var (t + 1) = P.length) (hL : σ.live = a :: L) (hu : σ.used = U + 2 * P.length) :
    WP w (.loop (t + 6) (delimEntry t a)) (fun c τ => c ≤ 9 * r.length + 1 ∧ τ.inp = z ∧
      τ.arr a = flat (P ++ keep v r) ∧ τ.var (t + 1) = (P ++ keep v r).length ∧
      τ.var (t + 8) = e + r.length ∧ τ.used = U + 2 * (P ++ keep v r).length) σ := by
  refine wp_loop_count_le r.length (fun j τ => τ.var t = n ∧ τ.var (t + 4) = 1 ∧
      τ.var (t + 5) = v ∧ τ.var (t + 7) = wordAt r n j ∧
      τ.var (t + 6) = (if j < r.length then 1 else 0) ∧ τ.inp = (r ++ n :: z).drop (j + 1) ∧
      τ.var (t + 8) = e + j ∧ τ.arr a = flat (P ++ keep v (r.take j)) ∧
      τ.var (t + 1) = (P ++ keep v (r.take j)).length ∧ τ.live = a :: L ∧
      τ.used = U + 2 * (P ++ keep v (r.take j)).length) (fun _ => 8) ?_ ?_ ?_ ?_
  · rintro j τ hj ⟨-, -, -, -, g6, -⟩
    rw [g6]; by_cases hjr : j < r.length <;> simp [hjr] <;> omega
  · rintro j τ hj ⟨g0, g4, g5, g7, g6, gin, g8, ga, g1, gL, gu⟩
    have hk := length_keep_take_le v r (j + 1)
    rw [drop_wordAt (by omega)] at gin
    rw [wordAt_of_lt hj] at g7
    wp_simp [delimEntry, g8, g4]
    refine ⟨by omega, ?_⟩
    refine (keepEntry_wp (P := P ++ keep v (r.take j)) (v := v) (u := r[j]) (U := U) hL0 h1w
      (by rw [keep_take_append hj]; simp only [List.length_append] at hcap hk ⊢; omega)
      (by simp [g5]) (by simp [g7]) (by simp [g4]) (by simp [ga]) (by simp [g1]) (by simp [gL])
      (by simp [gu])).mono fun c τ' ⟨hc, ga', g1', gu', hv', hin', hL'⟩ => ?_
    rw [keep_take_append hj] at ga' g1' gu'
    have e0 : τ'.var t = n := by rw [hv' _ (by omega) (by omega)]; simp [g0]
    have e4 : τ'.var (t + 4) = 1 := by rw [hv' _ (by omega) (by omega)]; simp [g4]
    have e5 : τ'.var (t + 5) = v := by rw [hv' _ (by omega) (by omega)]; simp [g5]
    have e8 : τ'.var (t + 8) = e + j + 1 := by rw [hv' _ (by omega) (by omega)]; simp
    rw [hin'] at *
    wp_simp [hin', gin, e0, wordAt_lt_iff hr]
    refine ⟨(wordAt_le hr _).trans_lt hn, ite_lt_two_pow _ h1w, by omega, e4, e5,
      by rw [e8]; ring, ga', by simpa using g1', by simp [hL', gL], by simpa using gu'⟩
  · rintro c τ hc ⟨-, -, -, -, -, gin, g8, ga, g1, -, gu⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hc
    refine ⟨by omega, by simp [gin], by simpa using ga, by simpa using g1, g8,
      by simpa using gu⟩
  · exact ⟨h0, h4, h5, h7, h6, hin, by simp [h8], by simp [ha], by simp [h1], hL, by simp [hu]⟩

theorem readDelimited_footprint (t a : ℕ) : RowFootprint t a (readDelimited t a) where
  assigns x h := by
    simp only [readDelimited, delimEntry, keepEntry, Stmt.Assigns, false_or, or_false] at h
    omega
  writes A h := by simpa [readDelimited, delimEntry, keepEntry, Stmt.Writes] using h
  prints := by simp [readDelimited, delimEntry, keepEntry, Stmt.Prints]
  moves := by simp [readDelimited, delimEntry, keepEntry, Stmt.Moves]

/-- `readDelimited` reads a row closed by the delimiter `n`. -/
theorem readDelimited_reader (t a n : ℕ) :
    RowReader w t a n (fun r => r ++ [n]) (readDelimited t a) := by
  intro v r z P U e σ hv hr hrn h0 h4 h5 hin ha h1 h8 hL hL' hu hcap he hn h1w
  have hLe := live_eq_cons hL
  have hin' : σ.inp = wordAt r n 0 :: (r ++ n :: z).drop 1 := by
    rw [hin, List.append_assoc, List.singleton_append, ← drop_wordAt (Nat.zero_le _)]; rfl
  wp_simp [readDelimited, hin', h0, wordAt_lt_iff hr]
  refine ⟨(wordAt_le hr 0).trans_lt hn, ite_lt_two_pow _ h1w, ?_⟩
  refine (delimLoop_wp (U := U) (v := v) (z := z) (e := e) hL' hr hn h1w he hcap
    (by simp [h0]) (by simp [h4]) (by simp [h5]) (by simp) (by simp) (by simp) (by simp [h8])
    (by simp [ha]) (by simp [h1]) (by simpa using hLe) (by simp [hu])).mono
    fun c τ ⟨hc, gin, ga, g1, g8, gu⟩ => ⟨by omega, gin, ga, by simpa using g1, g8,
      by simpa using gu⟩

/-! ### The parsers of the row grammars -/

/-- The parser of rows preceded by their lengths (`Format.rows`), after the header. -/
def rowsBody (t a : ℕ) (k : Stmt) : Stmt := rowBody (readCounted t a) t a k

/-- The parser of rows closed by the delimiter `n` (`Format.rowsDelimited`), after the
header. -/
def delimBody (t a : ℕ) (k : Stmt) : Stmt := rowBody (readDelimited t a) t a k

theorem rowsBody_wp {t a n cap : ℕ} {G : Graph n} {l : Fin n → List (Fin n)}
    (hl : IsNeighbourRows G l) {rest : List ℕ} {k : Stmt} {Q : ℕ → HState → Prop}
    {σ : HState} (hw : 2 * (n + n * n + 1) < 2 ^ w) (hu : σ.used + 2 * edgeCount G < 2 ^ w)
    (hcap : cap ≤ n * n) (h0 : σ.var t = n) (h2 : σ.var (t + 2) = cap)
    (hin : σ.inp = (List.ofFn fun i => (l i).length :: (l i).map Fin.val).flatten ++ rest)
    (ha : a ∉ σ.live)
    (hok : edgeCount G ≤ cap → OkCont w t a n G rest (18 * (n + edgeCount G + 1)) σ k Q)
    (hfail : cap < edgeCount G →
      FailCont w t a n (2 * (n + cap) + 1) (18 * (n + cap + 1)) σ k Q) :
    WP w (rowsBody t a k) Q σ :=
  rowBody_wp (fun r => by simp) (readCounted_reader t a n) (readCounted_footprint t a) hl hw hu
    hcap h0 h2 (by rw [hin, ofFn_rows]; simp [rowsFrom]) ha hok hfail

theorem delimBody_wp {t a n cap : ℕ} {G : Graph n} {l : Fin n → List (Fin n)}
    (hl : IsNeighbourRows G l) {rest : List ℕ} {k : Stmt} {Q : ℕ → HState → Prop}
    {σ : HState} (hw : 2 * (n + n * n + 1) < 2 ^ w) (hu : σ.used + 2 * edgeCount G < 2 ^ w)
    (hcap : cap ≤ n * n) (h0 : σ.var t = n) (h2 : σ.var (t + 2) = cap)
    (hin : σ.inp = (List.ofFn fun i => (l i).map Fin.val ++ [n]).flatten ++ rest)
    (ha : a ∉ σ.live)
    (hok : edgeCount G ≤ cap → OkCont w t a n G rest (18 * (n + edgeCount G + 1)) σ k Q)
    (hfail : cap < edgeCount G →
      FailCont w t a n (2 * (n + cap) + 1) (18 * (n + cap + 1)) σ k Q) :
    WP w (delimBody t a k) Q σ :=
  rowBody_wp (fun r => by simp) (readDelimited_reader t a n) (readDelimited_footprint t a) hl hw
    hu hcap h0 h2 (by rw [hin, ofFn_rowsDelimited]; simp [rowsFrom]) ha hok hfail

end GraphLinear.Structured.Parse
