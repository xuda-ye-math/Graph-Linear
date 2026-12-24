import GraphLinear.NamingMachine.ContractsSide
import GraphLinear.Structured.Loops

/-!
# The generator of the schedule on the word RAM: the code and its steps

propagation def::schedule on the word RAM: the program `schedGenImpl` writes the pairs of
`Naming.schedule N` into the array `SCH` (`d + 28`), two cells per pair, and their number into
`v + 27`. It follows `stageParams`: the first pair `(h₀, r₀)`; then for each stage the doubling
`dbl` and, depending on the test `r < ⌊L / 16⌋` after the doubling, `h - 1` or `h - h₀`
decreasing updates `dec` (both with truncated subtraction, as in `Naming.dbl`, `Naming.dec`).

The variables of the program are `v + 27` (the number of pairs), `v + 40` (`⌊L / 16⌋`),
`v + 41` (the constant `16`), `v + 42` (the next position in `SCH`), `v + 43`, `v + 44` (the
current pair `(h, r)`), `v + 45`, `v + 46` (the constants `20`, `h₀ = 40`), `v + 47` (the
counter of the decreasing updates), `v + 48` (the flag of the loop over the stages), `v + 49`
(the test) and `v + 50` (the constant `1`). This module proves the steps: a written pair
(`pushPair_wp`), a decreasing update (`decStep_wp`) and a run of them (`decLoop_wp`), a doubling
(`dblStep_wp`) and a stage (`stage_full_wp`, `stage_last_wp`).
-/

namespace GraphLinear.NamingMachine

open Structured
open Naming (dbl dec decRun)

namespace SchedGen

/-! ### The code -/

/-- Write the pair `(h, r)` into `SCH` at the position `v + 42` and count it. Five operations. -/
def pushPair (v d : ℕ) : Stmt :=
  .seq (.store (d + 28) (v + 42) (v + 43)) <|
  .seq (.alu .add (v + 42) (v + 42) (v + 50)) <|
  .seq (.store (d + 28) (v + 42) (v + 44)) <|
  .seq (.alu .add (v + 42) (v + 42) (v + 50)) <|
  .alu .add (v + 27) (v + 27) (v + 50)

/-- One decreasing update `(h, r) ← (h - 1, r - h - 20)`, its pair written, the counter
decreased. Nine operations. -/
def decStep (v d : ℕ) : Stmt :=
  .seq (.alu .sub (v + 44) (v + 44) (v + 43)) <|
  .seq (.alu .sub (v + 44) (v + 44) (v + 45)) <|
  .seq (.alu .sub (v + 43) (v + 43) (v + 50)) <|
  .seq (pushPair v d) <|
  .alu .sub (v + 47) (v + 47) (v + 50)

/-- As many decreasing updates as the counter `v + 47` says. -/
def decLoop (v d : ℕ) : Stmt := .loop (v + 47) (decStep v d)

/-- The doubling update `(h, r) ← (2h, 2(r - h) - 20)` with its pair written. Nine
operations. -/
def dblStep (v d : ℕ) : Stmt :=
  .seq (.alu .sub (v + 44) (v + 44) (v + 43)) <|
  .seq (.alu .add (v + 44) (v + 44) (v + 44)) <|
  .seq (.alu .sub (v + 44) (v + 44) (v + 45)) <|
  .seq (.alu .add (v + 43) (v + 43) (v + 43)) <|
  pushPair v d

/-- A stage from `(h, r)`: the counter `h - 1`, the doubling, the test `r < ⌊L / 16⌋`; then
`h - 1` decreasing updates (a complete stage), or `2h - h₀` of them and the flag cleared (the
last stage). -/
def stage (v d : ℕ) : Stmt :=
  .seq (.alu .sub (v + 47) (v + 43) (v + 50)) <|
  .seq (dblStep v d) <|
  .seq (.alu .lt (v + 49) (v + 44) (v + 40)) <|
  .ite (v + 49) (decLoop v d) <|
  .seq (.alu .sub (v + 47) (v + 43) (v + 46)) <|
  .seq (decLoop v d) <|
  .const (v + 48) 0

/-- The constants, `⌊L / 16⌋`, the first pair `(h₀, r₀) = (40, 2^14)` written, and the flag. -/
def init (v d : ℕ) : Stmt :=
  .seq (.const (v + 50) 1) <|
  .seq (.const (v + 41) 16) <|
  .seq (.alu .div (v + 40) (v + 26) (v + 41)) <|
  .seq (.const (v + 45) 20) <|
  .seq (.const (v + 46) 40) <|
  .seq (.const (v + 43) 40) <|
  .seq (.const (v + 44) 16384) <|
  .seq (.const (v + 42) 0) <|
  .seq (.const (v + 27) 0) <|
  .seq (pushPair v d) <|
  .const (v + 48) 1

end SchedGen

/-- **The generator of the schedule** (def::schedule): the first pair, then the stages until
the last one. Only the constants `0`, `1`, `16`, `20`, `40` and `2^14` occur. -/
def schedGenImpl (_t v d : ℕ) : Stmt :=
  .seq (SchedGen.init v d) (.loop (v + 48) (SchedGen.stage v d))

namespace SchedGen

/-! ### The written pairs -/

/-- The cells of a list of pairs, two per pair. -/
def pairVals (l : List (ℕ × ℕ)) : List ℕ := l.flatMap fun p => [p.1, p.2]

/-- Two cells per pair. -/
theorem length_pairVals (l : List (ℕ × ℕ)) : (pairVals l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [pairVals, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- The cells of a pair appended. -/
theorem pairVals_append (l : List (ℕ × ℕ)) (q : ℕ × ℕ) :
    pairVals (l ++ [q]) = pairVals l ++ [q.1, q.2] := by
  simp [pairVals, List.flatMap_append]

/-- Two cells written after a written prefix extend it. -/
theorem take_set_pair (A vs : List ℕ) (a b : ℕ) (h : A.take vs.length = vs)
    (hl : vs.length + 2 ≤ A.length) :
    ((A.set vs.length a).set (vs.length + 1) b).take (vs.length + 2) = vs ++ [a, b] := by
  apply List.ext_getElem?
  intro j
  have hj : ∀ j, j < vs.length → A[j]? = vs[j]? := fun j hj => by
    rw [← h, List.getElem?_take]
    simp [hj]
  rw [List.getElem?_take]
  split_ifs with h1
  · rw [List.getElem?_set, List.getElem?_set]
    rcases Nat.lt_or_ge j vs.length with h2 | h2
    · simp only [show vs.length + 1 ≠ j by omega, show vs.length ≠ j by omega, reduceIte,
        hj j h2, List.getElem?_append_left h2]
    · rcases Nat.eq_or_lt_of_le h2 with rfl | h3
      · simp [show vs.length < A.length by omega]
      · obtain rfl : j = vs.length + 1 := by omega
        simp [show vs.length + 1 < A.length by omega]
  · rw [List.getElem?_eq_none (by simp; omega)]

/-- The cells of a written pair. -/
theorem take_push (A : List ℕ) (l : List (ℕ × ℕ)) (q : ℕ × ℕ)
    (h : A.take (2 * l.length) = pairVals l) (hl : 2 * l.length + 2 ≤ A.length) :
    ((A.set (2 * l.length) q.1).set (2 * l.length + 1) q.2).take (2 * (l.length + 1)) =
      pairVals (l ++ [q]) := by
  have e := length_pairVals l
  have h' : A.take (pairVals l).length = pairVals l := by rw [e]; exact h
  have := take_set_pair A (pairVals l) q.1 q.2 h' (by omega)
  rw [e] at this
  rw [pairVals_append, ← this, show 2 * (l.length + 1) = 2 * l.length + 2 by ring]

/-- The state of the generator: the pairs `l` written (their number in `v + 27`, the next
position in `v + 42`, the cells in `SCH`), the current pair `q`, the counter `c`, the flag `f`
and the constants. -/
structure St (v d L : ℕ) (l : List (ℕ × ℕ)) (q : ℕ × ℕ) (c f : ℕ) (τ : HState) : Prop where
  cnt : τ.var (v + 27) = l.length
  pos : τ.var (v + 42) = 2 * l.length
  sch : (τ.arr (d + 28)).take (2 * l.length) = pairVals l
  len : (τ.arr (d + 28)).length = 2 * L
  z : τ.var (v + 40) = L / 16
  h : τ.var (v + 43) = q.1
  r : τ.var (v + 44) = q.2
  c20 : τ.var (v + 45) = 20
  c40 : τ.var (v + 46) = 40
  m : τ.var (v + 47) = c
  fl : τ.var (v + 48) = f
  one : τ.var (v + 50) = 1

variable {w v d L c f : ℕ} {l : List (ℕ × ℕ)} {q : ℕ × ℕ} {ρ : HState}

/-- A written pair. -/
theorem pushPair_wp (hS : St v d L l q c f ρ) (hl : l.length < L) (hw : 2 * L < 2 ^ w) :
    WP w (pushPair v d) (fun k ρ' => k = 5 ∧ St v d L (l ++ [q]) q c f ρ') ρ := by
  have hs := hS.sch
  have hlen := hS.len
  wp_simp [pushPair, hS.pos, hS.h, hS.r, hS.cnt, hS.one]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hS.z, hS.h, hS.r, hS.c20, hS.c40, hS.m, hS.fl, hS.one, hS.len]
  · omega
  · exact take_push _ _ _ hS.sch (by omega)

/-- The test variable `v + 49` is not part of the state. -/
theorem St.set49 (hS : St v d L l q c f ρ) (x : ℕ) : St v d L l q c f (ρ.setVar (v + 49) x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hS.cnt, hS.pos, hS.sch, hS.len, hS.z, hS.h, hS.r, hS.c20, hS.c40, hS.m, hS.fl, hS.one]

/-- Setting the counter. -/
theorem St.setM (hS : St v d L l q c f ρ) (c' : ℕ) :
    St v d L l q c' f (ρ.setVar (v + 47) c') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hS.cnt, hS.pos, hS.sch, hS.len, hS.z, hS.h, hS.r, hS.c20, hS.c40, hS.fl, hS.one]

/-- Setting the flag. -/
theorem St.setFl (hS : St v d L l q c f ρ) (f' : ℕ) :
    St v d L l q c f' (ρ.setVar (v + 48) f') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hS.cnt, hS.pos, hS.sch, hS.len, hS.z, hS.h, hS.r, hS.c20, hS.c40, hS.m, hS.one]

/-- A decreasing update with its pair written. -/
theorem decStep_wp (hS : St v d L l q c f ρ) (hl : l.length < L) (hw : 2 * L < 2 ^ w)
    (hq1 : q.1 < 2 ^ w) (hq2 : q.2 < 2 ^ w) (hc : c < 2 ^ w) :
    WP w (decStep v d) (fun k ρ' => k = 9 ∧ St v d L (l ++ [dec q]) (dec q) (c - 1) f ρ') ρ := by
  wp_simp [decStep, hS.h, hS.r, hS.c20, hS.one]
  refine ⟨by omega, by omega, by omega, ?_⟩
  refine (pushPair_wp (q := dec q) (c := c) (f := f) ?_ hl hw).mono ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hS.cnt, hS.pos, hS.sch, hS.len, hS.z, hS.c20, hS.c40, hS.m, hS.fl, hS.one, dec]
  · rintro k ρ' ⟨rfl, hS'⟩
    simp only [hS'.m, hS'.one]
    exact ⟨by omega, trivial, hS'.setM _⟩

/-- One more decreasing update appends its pair. -/
theorem decRun_succ (q : ℕ × ℕ) (j : ℕ) : decRun q (j + 1) = decRun q j ++ [dec^[j + 1] q] := by
  simp [decRun, List.range_succ]

/-- Decreasing updates do not increase `h` or `r`. -/
theorem dec_iterate_le (q : ℕ × ℕ) (j : ℕ) : (dec^[j] q).1 ≤ q.1 ∧ (dec^[j] q).2 ≤ q.2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [dec]
    omega

/-- `m` decreasing updates with their pairs written. -/
theorem decLoop_wp (m : ℕ) (hS : St v d L l q m f ρ) (hl : l.length + m ≤ L)
    (hw : 2 * L < 2 ^ w) (hq1 : q.1 < 2 ^ w) (hq2 : q.2 < 2 ^ w) (hm : m < 2 ^ w) :
    WP w (decLoop v d) (fun k ρ' => k = m * 10 + 1 ∧
      St v d L (l ++ decRun q m) (dec^[m] q) 0 f ρ') ρ := by
  refine wp_loop_count_const m
    (fun j ρ' => St v d L (l ++ decRun q j) (dec^[j] q) (m - j) f ρ') 9 ?_ ?_ ?_ ?_
  · intro j ρ' hj hS'
    rw [hS'.m]
    omega
  · intro j ρ' hj hS'
    have hb := dec_iterate_le q j
    refine (decStep_wp hS' ?_ hw (by omega) (by omega) (by omega)).mono
      fun k ρ'' ⟨hk, hS''⟩ => ⟨hk, ?_⟩
    · simp only [List.length_append, decRun, List.length_map, List.length_range]
      omega
    · rw [decRun_succ, ← List.append_assoc, Function.iterate_succ_apply',
        show m - (j + 1) = m - j - 1 by omega]
      exact hS''
  · intro ρ' hS'
    refine ⟨rfl, ?_⟩
    simpa using hS'
  · simpa [decRun] using hS

/-- The doubling update with its pair written. -/
theorem dblStep_wp {H R : ℕ} (hS : St v d L l (H, R) c f ρ) (hl : l.length < L)
    (hw : 2 * L < 2 ^ w) (hR : 2 * R < 2 ^ w) (hH : 2 * H < 2 ^ w) :
    WP w (dblStep v d) (fun k ρ' => k = 9 ∧
      St v d L (l ++ [dbl (H, R)]) (dbl (H, R)) c f ρ') ρ := by
  wp_simp [dblStep, hS.h, hS.r, hS.c20]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  refine (pushPair_wp (q := dbl (H, R)) (c := c) (f := f) ?_ hl hw).mono
    fun k ρ' ⟨hk, hS'⟩ => ⟨by omega, hS'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hS.cnt, hS.pos, hS.sch, hS.len, hS.z, hS.c20, hS.c40, hS.m, hS.fl, hS.one, dbl] <;>
    omega

/-- A complete stage from `(H, R)`: the doubling stays below `⌊L / 16⌋`, then `H - 1`
decreasing updates. -/
theorem stage_full_wp {H R : ℕ} (hS : St v d L l (H, R) c 1 ρ) (hz : (dbl (H, R)).2 < L / 16)
    (hH : 1 ≤ H) (hl : l.length + H ≤ L) (hw : 2 * L < 2 ^ w) (hR : 2 * R < 2 ^ w)
    (hH2 : 2 * H < 2 ^ w) :
    WP w (stage v d) (fun k ρ' => k = 10 * H + 3 ∧
      St v d L (l ++ (dbl (H, R) :: decRun (dbl (H, R)) (H - 1))) (dec^[H - 1] (dbl (H, R)))
        0 1 ρ') ρ := by
  wp_simp [stage, hS.h, hS.one]
  refine ⟨by omega, ?_⟩
  refine (dblStep_wp (hS.setM (H - 1)) (by omega) hw hR hH2).mono ?_
  rintro k ρ' ⟨rfl, hS'⟩
  wp_simp [hS'.r, hS'.z, hz]
  refine ⟨by omega, ?_⟩
  refine (decLoop_wp (H - 1) (hS'.set49 1) ?_ hw ?_ ?_ (by omega)).mono ?_
  · simp only [List.length_append, List.length_singleton]
    omega
  · show 2 * H < 2 ^ w
    exact hH2
  · show 2 * (R - H) - 20 < 2 ^ w
    omega
  · rintro k ρ'' ⟨rfl, hS''⟩
    rw [List.append_assoc, List.singleton_append] at hS''
    exact ⟨by omega, hS''⟩

/-- The last stage from `(H, R)`: the doubling reaches `⌊L / 16⌋`, then `2 H - 40`
decreasing updates down to `h₀ = 40`, and the flag is cleared. -/
theorem stage_last_wp {H R : ℕ} (hS : St v d L l (H, R) c 1 ρ) (hz : L / 16 ≤ (dbl (H, R)).2)
    (hH : 20 ≤ H) (hl : l.length + 1 + (2 * H - 40) ≤ L) (hw : 2 * L < 2 ^ w)
    (hR : 2 * R < 2 ^ w) (hH2 : 2 * H < 2 ^ w) :
    WP w (stage v d) (fun k ρ' => k = 10 * (2 * H - 40) + 15 ∧
      St v d L (l ++ (dbl (H, R) :: decRun (dbl (H, R)) (2 * H - 40)))
        (dec^[2 * H - 40] (dbl (H, R))) 0 0 ρ') ρ := by
  wp_simp [stage, hS.h, hS.one]
  refine ⟨by omega, ?_⟩
  refine (dblStep_wp (hS.setM (H - 1)) (by omega) hw hR hH2).mono ?_
  rintro k ρ' ⟨rfl, hS'⟩
  have hz' : ¬ (dbl (H, R)).2 < L / 16 := not_lt.2 hz
  have hd1 : (dbl (H, R)).1 = 2 * H := rfl
  wp_simp [hS'.r, hS'.z, hz', hS'.h, hS'.c40, hd1]
  refine ⟨by omega, ?_⟩
  refine (decLoop_wp _ ((hS'.set49 0).setM _) ?_ hw ?_ ?_ ?_).mono ?_
  · simp only [List.length_append, List.length_singleton]
    show l.length + 1 + (2 * H - 40) ≤ L
    exact hl
  · show 2 * H < 2 ^ w
    exact hH2
  · show 2 * (R - H) - 20 < 2 ^ w
    omega
  · show 2 * H - 40 < 2 ^ w
    omega
  · rintro k ρ'' ⟨rfl, hS''⟩
    rw [List.append_assoc, List.singleton_append] at hS''
    exact ⟨by omega, hS''.setFl 0⟩

end SchedGen

end GraphLinear.NamingMachine
