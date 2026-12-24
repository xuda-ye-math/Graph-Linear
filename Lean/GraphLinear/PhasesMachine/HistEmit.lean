import GraphLinear.PhasesMachine.Words
import GraphLinear.PhasesMachine.FrTac

/-!
# Writing words into the log and comparing them with the reference log

`putWord v d dref X` writes the value of the variable `X` into the log `d + 100` at the position
`pos` (`v + 200`), reads the reference log `dref + 100` at the same position, clears the flag
`ok` (`v + 5`) when the two differ, and advances `pos`; at most `6` operations. When `dref = d`
the reference log is the log itself and the comparison always succeeds.

`EmitAt … W j` describes the state after the first `j` words of `W`: the log is the old log
with the cells `pos, …, pos + j - 1` replaced by these words, `pos` has advanced by `j`, and
`ok` is the old flag times the test that the reference log holds these words at `pos`
(`putWord_wp`). `at_iff` reads `At` cell by cell.
-/

namespace GraphLinear.PhasesMachine.HistRun

open Structured BlocksMachine
open scoped Classical

/-! ### Words at a position -/

/-- A prefix, cell by cell. -/
theorem prefix_iff_get {V M : List ℕ} :
    V <+: M ↔ ∀ i (h : i < V.length), M[i]? = some V[i] := by
  constructor
  · rintro ⟨t, rfl⟩ i h
    rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]
  · intro h
    refine List.prefix_iff_eq_take.2 (List.ext_getElem? fun i => ?_)
    rw [List.getElem?_take]
    split_ifs with hi
    · rw [h i hi, List.getElem?_eq_getElem hi]
    · rw [List.getElem?_eq_none (by omega)]

/-- `At`, cell by cell. -/
theorem at_iff {L : List ℕ} {p : ℕ} {V : List ℕ} :
    At L p V ↔ ∀ i (h : i < V.length), L[p + i]? = some V[i] := by
  rw [At, prefix_iff_get]
  simp only [List.getElem?_drop]

/-- One more word at a position. -/
theorem at_take_succ {L L' W : List ℕ} {p j : ℕ} (hj : j < W.length)
    (hag : ∀ i < j, L'[p + i]? = L[p + i]?) :
    At L' p (W.take (j + 1)) ↔ At L p (W.take j) ∧ L'[p + j]? = some W[j] := by
  rw [at_iff, at_iff]
  simp only [List.length_take, List.getElem_take]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, h j (by omega)⟩
    rw [← hag i (by omega)]
    exact h i (by omega)
  · rintro ⟨h, h'⟩ i hi
    by_cases e : i < j
    · rw [hag i e]
      exact h i (by omega)
    · obtain rfl : i = j := by omega
      exact h'

/-- The log after the first `j` words of `W` at `p`. -/
theorem log_set {L W : List ℕ} {p j : ℕ} (hj : j < W.length) (hl : p + W.length ≤ L.length) :
    (L.take p ++ W.take j ++ L.drop (p + j)).set (p + j) W[j] =
      L.take p ++ W.take (j + 1) ++ L.drop (p + (j + 1)) := by
  have h1 : (L.take p ++ W.take j).length = p + j := by
    simp only [List.length_append, List.length_take]; omega
  rw [List.set_append_right _ _ (by omega), h1, Nat.sub_self,
    List.drop_eq_getElem_cons (by omega), List.set_cons_zero, List.take_add_one,
    List.getElem?_eq_getElem hj, Option.toList_some, List.append_assoc, List.append_assoc,
    List.append_assoc, List.singleton_append, ← Nat.add_assoc]

/-- The words written so far stand at `p`. -/
theorem at_log {L W : List ℕ} {p j : ℕ} (hj : j ≤ W.length) (hl : p + W.length ≤ L.length) :
    At (L.take p ++ W.take j ++ L.drop (p + j)) p (W.take j) := by
  refine ⟨L.drop (p + j), ?_⟩
  rw [List.append_assoc, List.drop_left' (by simp; omega)]

/-! ### Writing one word -/

/-- Write the value of `X` at `pos`, compare it with the reference log, advance `pos`. -/
def putWord (v d dref X : ℕ) : Stmt :=
  .seq (.store (d + 100) (v + 200) X) <| .seq (.load (v + 1244) (dref + 100) (v + 200)) <|
  .seq (.alu .eq (v + 1245) X (v + 1244)) <|
  .seq (.ite (v + 1245) .skip (.const (v + 5) 0)) (.alu .add (v + 200) (v + 200) (v + 204))

/-- The state after the first `j` words of `W` written at `pos` from the state `σ`. -/
structure EmitAt (v d dref : ℕ) (σ : HState) (pos : ℕ) (W : List ℕ) (j : ℕ) (ρ : HState) :
    Prop where
  cur : ρ.var (v + 200) = pos + j
  log : ρ.arr (d + 100) =
    (σ.arr (d + 100)).take pos ++ W.take j ++ (σ.arr (d + 100)).drop (pos + j)
  ref : dref ≠ d → ρ.arr (dref + 100) = σ.arr (dref + 100)
  ok : ρ.var (v + 5) = σ.var (v + 5) * (if At (ρ.arr (dref + 100)) pos (W.take j) then 1 else 0)

theorem EmitAt.setVar {v d dref pos j : ℕ} {W : List ℕ} {σ ρ : HState}
    (h : EmitAt v d dref σ pos W j ρ) {x : ℕ} (h1 : x ≠ v + 200) (h2 : x ≠ v + 5) (a : ℕ) :
    EmitAt v d dref σ pos W j (ρ.setVar x a) :=
  ⟨by simp [Ne.symm h1, h.cur], h.log, h.ref,
    by simp only [HState.setVar_apply, Ne.symm h2, ↓reduceIte, HState.setVar_arr]; exact h.ok⟩

/-- Nothing is written yet. -/
theorem emitAt_zero {v d dref pos : ℕ} {W : List ℕ} {σ : HState} (hp : σ.var (v + 200) = pos) :
    EmitAt v d dref σ pos W 0 σ :=
  ⟨by simp [hp], by simp, fun _ => rfl, by simp [At]⟩

/-- The variables of `putWord`. -/
def WP1 (v : ℕ) (x : ℕ) : Prop := x = v + 5 ∨ x = v + 200 ∨ x = v + 1244 ∨ x = v + 1245

/-- **One word**: the word `W[j]` (in `X`) is written at `pos + j` and compared. -/
theorem putWord_wp {w v d dref X pos j : ℕ} {W : List ℕ} {σ ρ : HState} (hj : j < W.length)
    (hX : ρ.var X = W[j]) (hX1 : X ≠ v + 1244)
    (hE : EmitAt v d dref σ pos W j ρ) (h1 : ρ.var (v + 204) = 1)
    (hdr : dref = d ∨ dref + 2000 ≤ d ∨ d + 2000 ≤ dref)
    (hl : pos + W.length ≤ (σ.arr (d + 100)).length)
    (hlr : pos + W.length ≤ (σ.arr (dref + 100)).length) (hw : pos + W.length < 2 ^ w) :
    WP w (putWord v d dref X) (fun c ρ' => c ≤ 6 ∧ EmitAt v d dref σ pos W (j + 1) ρ' ∧
      Fr (WP1 v) (· = d + 100) ρ ρ') ρ := by
  have hll : (ρ.arr (d + 100)).length = (σ.arr (d + 100)).length := by
    rw [hE.log]; simp only [List.length_append, List.length_take, List.length_drop]; omega
  have hlog' : (ρ.arr (d + 100)).set (pos + j) W[j] =
      (σ.arr (d + 100)).take pos ++ W.take (j + 1) ++ (σ.arr (d + 100)).drop (pos + (j + 1)) := by
    rw [hE.log, log_set hj hl]
  rcases eq_or_ne dref d with rfl | hne
  · have hread : ((ρ.arr (dref + 100)).set (pos + j) W[j])[pos + j]?.getD 0 = W[j] := by
      rw [List.getElem?_set_self (by omega)]; rfl
    have hat : At ((σ.arr (dref + 100)).take pos ++ W.take (j + 1) ++
        (σ.arr (dref + 100)).drop (pos + (j + 1))) pos (W.take (j + 1)) := at_log hj hl
    have hat0 : At (ρ.arr (dref + 100)) pos (W.take j) := by
      rw [hE.log]; exact at_log hj.le hl
    wp_simp [putWord, hE.cur, hX, hX1, hread, h1]
    and_intros
    all_goals try omega
    · have hat' := hat
      simp only [List.append_assoc] at hat'
      exact ⟨by simp; omega, by simp [hlog'], fun h => absurd rfl h, by
        simp [hlog', hat', hE.ok, hat0]⟩
    · fr_close [WP1]
  · have hsep : dref + 100 ≠ d + 100 := by omega
    have hR := hE.ref hne
    have hlr' : pos + j < (ρ.arr (dref + 100)).length := by rw [hR]; omega
    obtain ⟨r, hr⟩ : ∃ r, (ρ.arr (dref + 100))[pos + j]? = some r :=
      ⟨_, List.getElem?_eq_getElem hlr'⟩
    have hread : (ρ.arr (dref + 100))[pos + j]?.getD 0 = r := by rw [hr]; rfl
    have hstep := at_take_succ (L := ρ.arr (dref + 100)) (L' := ρ.arr (dref + 100)) (p := pos)
      hj (fun _ _ => rfl)
    rw [hr] at hstep
    by_cases hrw : W[j] = r
    · wp_simp [putWord, hE.cur, hX, hX1, hread, h1, hsep, hrw]
      and_intros
      all_goals try omega
      · exact ⟨by simp; omega, by simp [← hrw, hlog'], fun _ => by simp [hne, hR], by
          simp [hne, hE.ok, hstep, hrw]⟩
      · fr_close [WP1]
    · wp_simp [putWord, hE.cur, hX, hX1, hread, h1, hsep, hrw]
      and_intros
      all_goals try omega
      · exact ⟨by simp; omega, by simp [hlog'], fun _ => by simp [hne, hR], by
          simp [hne, hstep, Ne.symm hrw]⟩
      · fr_close [WP1]

/-! ### The words of the histogram -/

/-- One sorted order: the index `OUT[k]` (`d + 303`), its key `KEY[OUT[k]]` (`d + 300`),
written and compared. -/
def emitBody (v d dref : ℕ) : Stmt :=
  .seq (.load (v + 1242) (d + 303) (v + 1240)) <| .seq (.load (v + 1243) (d + 300) (v + 1242))
    (putWord v d dref (v + 1243))

/-- The words: the count `v + 214`, then the keys in the sorted order of the indices. -/
def emit (v d dref : ℕ) : Stmt :=
  .seq (putWord v d dref (v + 214))
    (forLoop (v + 1240) (v + 214) (v + 1241) (v + 204) (emitBody v d dref))

/-- The variables of the words. -/
def WE (v : ℕ) (x : ℕ) : Prop := x = v + 5 ∨ x = v + 200 ∨ v + 1240 ≤ x ∧ x ≤ v + 1245

/-- **The words of the histogram**: the count `|o|`, then the keys `K[i]` of the indices `i`
of `o` in their order, written at `pos` and compared, in at most `11 |o| + 9` operations. -/
theorem emit_wp {w v d dref pos : ℕ} {o K : List ℕ} {σ ρ : HState}
    (hO : ρ.arr (d + 303) = o) (hK : ρ.arr (d + 300) = K) (ho : ∀ i ∈ o, i < K.length)
    (h14 : ρ.var (v + 214) = o.length) (h1 : ρ.var (v + 204) = 1)
    (hE : EmitAt v d dref σ pos (o.length :: o.map fun i => K[i]?.getD 0) 0 ρ)
    (hdr : dref = d ∨ dref + 2000 ≤ d ∨ d + 2000 ≤ dref)
    (hl : pos + (o.length + 1) ≤ (σ.arr (d + 100)).length)
    (hlr : pos + (o.length + 1) ≤ (σ.arr (dref + 100)).length)
    (hw : pos + (o.length + 1) < 2 ^ w) :
    WP w (emit v d dref) (fun c ρ' => c ≤ 11 * o.length + 9 ∧
      EmitAt v d dref σ pos (o.length :: o.map fun i => K[i]?.getD 0) (o.length + 1) ρ' ∧
      Fr (WE v) (· = d + 100) ρ ρ') ρ := by
  set W := o.length :: o.map fun i => K[i]?.getD 0 with hW
  have hWl : W.length = o.length + 1 := by simp [hW]
  rw [emit, wp_seq]
  refine (putWord_wp (j := 0) (by omega) (by simp [hW, h14]) (by omega) hE h1 hdr
    (by omega) (by omega) (by omega)).mono fun c₀ ρ₁ ⟨hc₀, hE₁, hf₁⟩ => ?_
  have hf₁' : Fr (WE v) (· = d + 100) ρ ρ₁ :=
    hf₁.mono (fun x hx => by simp only [WP1, WE] at hx ⊢; omega) fun _ h => h
  refine forLoop_wp_const o.length (fun k ρ' => EmitAt v d dref σ pos W (k + 1) ρ' ∧
      Fr (WE v) (· = d + 100) ρ ρ') 8 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [emitBody, putWord, Stmt.Assigns]) (by simp [emitBody, putWord, Stmt.Assigns])
    (by simp [emitBody, putWord, Stmt.Assigns]) (by rw [hf₁.var _ (by simp [WP1]), h14])
    (by rw [hf₁.var _ (by simp [WP1]), h1]) (by omega)
    (fun k ρ' x ⟨a, b⟩ => ⟨a.setVar (by omega) (by omega) x,
      b.trans (Fr.setVar _ (by simp [WE]) _)⟩)
    (fun k ρ' x ⟨a, b⟩ => ⟨a.setVar (by omega) (by omega) x,
      b.trans (Fr.setVar _ (by simp [WE]) _)⟩) ⟨hE₁, hf₁'⟩
    (fun k ρ' hk ⟨hEk, hfk⟩ hi _ hone => ?_) (fun c ρ' hc ⟨hEk, hfk⟩ _ _ _ _ => ?_)
  · have hOk : (ρ'.arr (d + 303))[ρ'.var (v + 1240)]?.getD 0 = o[k] := by
      rw [hfk.arr _ (by omega), hO, hi, List.getElem?_eq_getElem hk]; rfl
    have hOl : ρ'.var (v + 1240) < (ρ'.arr (d + 303)).length := by
      rw [hfk.arr _ (by omega), hO, hi]; exact hk
    have hlt := ho o[k] (List.getElem_mem hk)
    have hKl : o[k] < (ρ'.arr (d + 300)).length := by rw [hfk.arr _ (by omega), hK]; exact hlt
    rw [emitBody]
    wp_simp [hOk]
    refine ⟨hOl, hKl, ?_⟩
    refine (putWord_wp (j := k + 1) (by omega) ?_ (by omega)
      ((hEk.setVar (by omega) (by omega) _).setVar (by omega) (by omega) _)
      (by simp [hone]) hdr (by omega) (by omega) (by omega)).mono
      fun c ρ'' ⟨hc, hE'', hf''⟩ => ⟨by omega, hE'', ?_⟩
    · simp only [HState.setVar_apply, ite_true]
      rw [hfk.arr _ (by omega), hK]
      simp [hW]
    · refine ((hfk.trans (Fr.setVar _ (by simp [WE]) _)).trans
        (Fr.setVar _ (by simp [WE]) _)).trans
        (hf''.mono (fun x hx => by simp only [WP1, WE] at hx ⊢; omega) fun _ h => h)
  · exact ⟨by omega, hEk, hfk⟩

end GraphLinear.PhasesMachine.HistRun
