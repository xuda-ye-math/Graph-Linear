import GraphLinear.KernelMachine.Functional
import GraphLinear.Routines.Keeps
import GraphLinear.Routines.Queue
import GraphLinear.Structured.ForLoop

/-!
# The kernel procedure on the machine: the search of one ball

The search of the ball of radius `d` at a vertex `x` with one array of timestamps (`a + 1100`)
and a queue of arcs (`a + 1101`), for incidence lists given by offsets (`a + 1004`: the arcs of
`v` are the indices `koff v, …, koff (v + 1) - 1`), heads (`a + 1006`) and opposite arcs
(`a + 1007`). The queue holds the arcs of the current layer (`layer`); the arcs of a layer are
taken from the queue one by one, the head of each is compared with the stamp `s` of the search
(`a + 1100`) and stamped, and the arcs at the head other than the opposite arc are put into the
queue. The arcs of the last layer are only compared. The flag `ok` (`t + 1307`) ends as the bit
of `treeBall`.

This module has the programs and the rules of the innermost loops: the extension of the queue
by the arcs at a vertex (`expLoop_wp`) and the processing of one arc (`arcStep_wp`).
-/

namespace GraphLinear.KernelMachine

open Machine Structured Routines

namespace BallSearch

variable {w : ℕ}

/-- The incidence list of `v` given by offsets. -/
def outOf (koff : ℕ → ℕ) (v : ℕ) : List ℕ := List.range' (koff v) (koff (v + 1) - koff v)

/-! ### The programs -/

/-- One round of the extension: the arc `lo + c` is put into the queue unless it is the arc in
`t + 1329`. -/
def expRound (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 1316) (t + 1310) (t + 1331)) <|
    .seq (.alu .eq (t + 1333) (t + 1316) (t + 1329)) <|
      .ite (t + 1333) .skip (enq (a + 1101) (t + 1309) (t + 4) (t + 1316))

/-- The extension of the queue by the arcs `lo, …, lo + cnt - 1` (in `t + 1310`, `t + 1330`). -/
def expLoop (t a : ℕ) : Stmt := forLoop (t + 1331) (t + 1330) (t + 1332) (t + 4) (expRound t a)

/-- The processing of one arc of a layer before the last: take it from the queue, compare its
head with the stamp and stamp it, and put the arcs at the head other than the opposite arc into
the queue. -/
def arcStep (t a : ℕ) : Stmt :=
  .seq (deq (a + 1101) (t + 1308) (t + 4) (t + 1325)) <|
  .seq (.load (t + 1326) (a + 1006) (t + 1325)) <|
  .seq (.load (t + 1327) (a + 1100) (t + 1326)) <|
  .seq (.alu .eq (t + 1328) (t + 1327) (t + 1306)) <|
  .seq (.alu .sub (t + 1307) (t + 1307) (t + 1328)) <|
  .seq (.store (a + 1100) (t + 1326) (t + 1306)) <|
  .seq (.load (t + 1329) (a + 1007) (t + 1325)) <|
  .seq (.load (t + 1310) (a + 1004) (t + 1326)) <|
  .seq (.alu .add (t + 1311) (t + 1326) (t + 4)) <|
  .seq (.load (t + 1312) (a + 1004) (t + 1311)) <|
  .seq (.alu .sub (t + 1330) (t + 1312) (t + 1310)) <|
  expLoop t a

/-! ### The extension of the queue -/

theorem expLoop_wp {t a n lo cnt o : ℕ} {dq l : List ℕ} {ρ : HState}
    (hq : QueueAt (a + 1101) (t + 1308) (t + 1309) n dq l ρ) (h1 : ρ.var (t + 4) = 1)
    (hlo : ρ.var (t + 1310) = lo) (hcnt : ρ.var (t + 1330) = cnt) (ho : ρ.var (t + 1329) = o)
    (hcap : dq.length + l.length + ((List.range' lo cnt).filter (· ≠ o)).length ≤ n)
    (hw : lo + cnt + 1 < 2 ^ w) (hwn : n + 1 < 2 ^ w) :
    WP w (expLoop t a) (fun c τ => c ≤ 8 * cnt + 3 ∧
      QueueAt (a + 1101) (t + 1308) (t + 1309) n dq (l ++ (List.range' lo cnt).filter (· ≠ o))
        τ) ρ := by
  refine forLoop_wp_const cnt (fun c ρ' =>
      QueueAt (a + 1101) (t + 1308) (t + 1309) n dq (l ++ (List.range' lo c).filter (· ≠ o)) ρ' ∧
        ρ'.var (t + 1310) = lo ∧ ρ'.var (t + 1329) = o) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [expRound, enq, Stmt.Assigns]) (by simp [expRound, enq, Stmt.Assigns])
    (by simp [expRound, enq, Stmt.Assigns]) hcnt h1 (by omega)
    (fun c ρ' v ⟨h1, h2, h3⟩ => ⟨h1.setVar (by omega) (by omega) v, by simpa using h2,
      by simpa using h3⟩)
    (fun c ρ' v ⟨h1, h2, h3⟩ => ⟨h1.setVar (by omega) (by omega) v, by simpa using h2,
      by simpa using h3⟩)
    ⟨by simpa using hq, hlo, ho⟩ (fun c ρ' hc ⟨hq', hlo', ho'⟩ hi _ h1' => ?_)
    (fun c ρ' hc ⟨hq', _, _⟩ _ _ _ _ => ⟨by omega, hq'⟩)
  have hsub : ((List.range' lo (c + 1)).filter (· ≠ o)).length ≤
      ((List.range' lo cnt).filter (· ≠ o)).length :=
    ((List.range'_sublist_right.2 (by omega)).filter _).length_le
  rw [List.range'_1_concat, List.filter_append] at hsub
  by_cases heq : lo + c = o
  · simp only [expRound]
    wp_simp [hlo', hi, ho', heq]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [List.range'_1_concat, List.filter_append]
    simpa [heq] using (hq'.setVar (y := t + 1316) (by omega) (by omega) o).setVar
      (y := t + 1333) (by omega) (by omega) 1
  · have hne : (decide (lo + c ≠ o)) = true := by simpa using heq
    simp only [hne, List.filter_cons_of_pos, List.filter_nil, List.length_append,
      List.length_singleton] at hsub
    simp only [expRound]
    wp_simp [hlo', hi, ho', heq]
    have hq₂ := (hq'.setVar (y := t + 1316) (by omega) (by omega) (lo + c)).setVar
      (y := t + 1333) (by omega) (by omega) 0
    have hcap' : dq.length + (l ++ (List.range' lo c).filter (· ≠ o)).length < n := by
      simp only [List.length_append]
      omega
    refine ⟨by omega, wp_enq hq₂ hcap' (by simp [h1']) (by omega) ⟨by omega, ?_, ?_, ?_⟩⟩
    · rw [List.range'_1_concat, List.filter_append, ← List.append_assoc]
      simpa [heq] using hq₂.enq (by omega) hcap' (lo + c)
    · simp [hlo']
    · simp [ho']

/-! ### One arc of a layer -/

/-- The marks after stamping the elements of `S` with `s` over the marks `M0`. -/
def marks (n s : ℕ) (M0 : ℕ → ℕ) (S : List ℕ) : List ℕ := tab n fun v => if v ∈ S then s else M0 v

theorem marks_set {n s : ℕ} {M0 : ℕ → ℕ} {S : List ℕ} (h : ℕ) :
    (marks n s M0 S).set h s = marks n s M0 (S ++ [h]) := by
  rw [marks, set_tab]
  refine tab_congr fun v _ => ?_
  rw [Function.update_apply]
  by_cases hv : v = h
  · simp [hv]
  · simp [hv]

@[simp] theorem length_marks {n s : ℕ} {M0 : ℕ → ℕ} {S : List ℕ} :
    (marks n s M0 S).length = n := length_tab _ _

theorem getD_marks {n s : ℕ} {M0 : ℕ → ℕ} {S : List ℕ} {h : ℕ} (hh : h < n) :
    (marks n s M0 S)[h]?.getD 0 = if h ∈ S then s else M0 h := getD_tab _ hh

theorem arcStep_wp {t a n A s okv : ℕ} {koff hd op M0 : ℕ → ℕ} {S dq l : List ℕ} {j : ℕ}
    {ρ : HState} (hq : QueueAt (a + 1101) (t + 1308) (t + 1309) n dq (j :: l) ρ)
    (h1 : ρ.var (t + 4) = 1) (hs : ρ.var (t + 1306) = s) (hok : ρ.var (t + 1307) = okv)
    (hK : ρ.arr (a + 1004) = tab (n + 1) koff) (hH : ρ.arr (a + 1006) = tab A hd)
    (hO : ρ.arr (a + 1007) = tab A op) (hM : ρ.arr (a + 1100) = marks n s M0 S)
    (hj : j < A) (hhd : hd j < n) (hko : koff (hd j) ≤ koff (hd j + 1))
    (hM0 : M0 (hd j) < s)
    (hcap : dq.length + 1 + l.length + ((outOf koff (hd j)).filter (· ≠ op j)).length ≤ n)
    (hw : koff (hd j + 1) + n + 1 < 2 ^ w) (hws : s < 2 ^ w) (hwo : okv < 2 ^ w) :
    WP w (arcStep t a) (fun c τ => c ≤ 15 + 8 * (outOf koff (hd j)).length ∧
      QueueAt (a + 1101) (t + 1308) (t + 1309) n (dq ++ [j])
        (l ++ (outOf koff (hd j)).filter (· ≠ op j)) τ ∧
      τ.arr (a + 1100) = marks n s M0 (S ++ [hd j]) ∧
      τ.var (t + 1307) = okv - (if hd j ∈ S then 1 else 0) ∧
      Keeps (win t 1307 1334) (fun B => B = a + 1100 ∨ B = a + 1101) ρ τ) ρ := by
  have hql := hq.length_le
  simp only [List.length_cons] at hql
  rw [arcStep, wp_seq]
  refine wp_deq hq (by omega) (by omega) h1 (by omega) ?_
  have hm : (if hd j ∈ S then s else M0 (hd j)) = s ↔ hd j ∈ S := by
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false]
      omega
  wp_simp [hH, hM, hK, hO, hs, h1, hok, getD_tab hd hj, getD_tab op hj, getD_marks hhd,
    getD_tab koff (show hd j < n + 1 by omega), getD_tab koff (show hd j + 1 < n + 1 by omega),
    length_tab, hm, marks_set]
  have hb : (if hd j ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
  refine ⟨hj, by simp; omega, by omega, by omega, by simp; omega, hj, by omega, by omega,
    by omega, by omega, ?_⟩
  have hW : ∀ i, 1307 ≤ i ∧ i < 1334 → win t 1307 1334 (t + i) :=
    fun i h => ⟨Nat.add_le_add_left h.1 t, Nat.add_lt_add_left h.2 t⟩
  set ρ₂ := (((((((((((ρ.setVar (t + 1325) j).setVar (t + 1308) (dq.length + 1)).setVar
    (t + 1326) (hd j)).setVar (t + 1327) (if hd j ∈ S then s else M0 (hd j))).setVar
    (t + 1328) (if hd j ∈ S then 1 else 0)).setVar (t + 1307)
    (okv - if hd j ∈ S then 1 else 0)).setArr (a + 1100) (marks n s M0 (S ++ [hd j]))).setVar
    (t + 1329) (op j)).setVar (t + 1310) (koff (hd j))).setVar (t + 1311) (hd j + 1)).setVar
    (t + 1312) (koff (hd j + 1))).setVar (t + 1330) (koff (hd j + 1) - koff (hd j)) with hρ₂
  have K₂ : Keeps (win t 1307 1334) (fun B => B = a + 1100 ∨ B = a + 1101) ρ ρ₂ := by
    rw [hρ₂]
    exact (((((((((((((Keeps.refl ρ).setVar (hW 1325 (by decide)) _).setVar
      (hW 1308 (by decide)) _).setVar (hW 1326 (by decide)) _).setVar
      (hW 1327 (by decide)) _).setVar (hW 1328 (by decide)) _).setVar
      (hW 1307 (by decide)) _).setArr (Or.inl rfl) _).setVar (hW 1329 (by decide)) _).setVar
      (hW 1310 (by decide)) _).setVar (hW 1311 (by decide)) _).setVar
      (hW 1312 (by decide)) _).setVar (hW 1330 (by decide)) _)
  have hq₂ : QueueAt (a + 1101) (t + 1308) (t + 1309) n (dq ++ [j]) l ρ₂ :=
    ((hq.setVar (y := t + 1325) (by omega) (by omega) j).deq (by omega)).of_eq
      (by simp [hρ₂]) (by simp [hρ₂]) (by simp [hρ₂])
  refine ((expLoop_wp (lo := koff (hd j)) (cnt := koff (hd j + 1) - koff (hd j)) (o := op j)
    hq₂ (by simp [hρ₂, h1]) (by simp [hρ₂]) (by simp [hρ₂]) (by simp [hρ₂])
    (by simp only [List.length_append, List.length_singleton]; exact hcap) (by omega)
    (by omega)).frame').mono fun c τ ⟨⟨hc, hqτ⟩, F⟩ => ?_
  have K₃ : Keeps (win t 1307 1334) (fun B => B = a + 1100 ∨ B = a + 1101) ρ₂ τ :=
    F.keeps (fun x h => by
        simp [expLoop, forLoop, expRound, enq, Stmt.Assigns] at h
        simp only [win]
        omega)
      (fun B h => by simp [expLoop, forLoop, expRound, enq, Stmt.Writes] at h; exact Or.inr h)
      (by simp [expLoop, forLoop, expRound, enq, Stmt.Reads])
      (by simp [expLoop, forLoop, expRound, enq, Stmt.Prints])
      (by simp [expLoop, forLoop, expRound, enq, Stmt.Moves])
  refine ⟨by simp [outOf]; omega, hqτ, ?_, ?_, K₂.trans K₃⟩
  · rw [F.arr _ (by simp [expLoop, forLoop, expRound, enq, Stmt.Writes])]
    simp [hρ₂]
  · rw [F.var _ (by simp [expLoop, forLoop, expRound, enq, Stmt.Assigns])]
    simp [hρ₂]

end BallSearch

end GraphLinear.KernelMachine
