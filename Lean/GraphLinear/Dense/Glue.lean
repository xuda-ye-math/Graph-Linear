import GraphLinear.Dense.Contracts
import GraphLinear.Routines.Frames

/-!
# Filling, copying and comparing arrays

The contracts of the three array loops of the dense branch: `fillArr t v A c` stores the
constant `c` in the `n` cells of `A`, and `copyArr t v A B` copies the `n` cells of `A` into
`B`; each costs at most `6 n + 6` operations. `chkHist t v d dref` compares the tables of the
histograms in the arrays `d + 8` and `dref + 8` in at most `10 (n + 2)` operations. They use
the scratch variables `v + 20, …, v + 25`.
-/

namespace GraphLinear.Dense

open Machine Structured Routines

variable {w : ℕ}

/-- Filling an array of `n` cells with a constant costs at most `6 n + 6` operations. -/
theorem fillArr_spec : FillArrSpec fillArr := by
  intro w t v A c n σ hn h1 ht hA hw
  rw [fillArr, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  set σ₁ := σ.setVar (v + 20) c with hσ₁
  have hres : WP w (forLoop (v + 21) t (v + 22) (t + 4) (.store A (v + 21) (v + 20)))
      (fun k τ => k ≤ 4 * n + 3 ∧ τ.arr A = List.replicate n c) σ₁ := by
    refine forLoop_wp_const n (fun k ρ => ρ.var (v + 20) = c ∧
        ρ.arr A = tab n (fun i => if i < k then c else (σ.arr A)[i]?.getD 0)) 1
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
      (by simp [hσ₁, show t ≠ v + 20 by omega, hn])
      (by rw [hσ₁, HState.setVar_var, Function.update_of_ne (by omega)]; exact h1) (by omega)
      (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h) ⟨by simp [hσ₁], ?_⟩
      (fun k ρ hk ⟨hc, hP⟩ hi _ _ => ?_)
      (fun k ρ hk ⟨_, hP⟩ _ _ _ _ => ⟨by omega, ?_⟩)
    · simp only [Nat.not_lt_zero, ↓reduceIte, hσ₁, HState.setVar_arr]
      exact eq_tab hA
    · wp_simp [hi, hc, hP]
      refine ⟨by simpa using hk, by omega, ?_⟩
      rw [set_tab]
      refine tab_congr fun i hi' => ?_
      rw [Function.update_apply]
      by_cases h₁ : i = k
      · subst h₁; simp
      · simp only [h₁, ↓reduceIte]
        split_ifs <;> first | rfl | omega
    · rw [hP]
      refine List.ext_getElem (by simp) fun i h₁ _ => ?_
      have hi : i < n := by simpa using h₁
      simp [tab, hi]
  refine ((hres.frame').used_frame fun B _ => by simp [forLoop, Stmt.Pushes]).mono
    fun k τ ⟨⟨⟨hk, hr⟩, hf⟩, hu⟩ => ?_
  have hkp : Keeps (win v 20 30) (· = A) σ τ :=
    { var := fun x hx => by
        simp only [win] at hx
        rw [hf.var x (by simp [forLoop, Stmt.Assigns]; omega), hσ₁,
          HState.setVar_var, Function.update_of_ne (by omega)]
      arr := fun B hB => by
        rw [hf.arr B (by simp [forLoop, Stmt.Writes]; exact hB)]
        rfl
      inp := hf.inp (by simp [forLoop, Stmt.Reads])
      out := hf.out (by simp [forLoop, Stmt.Prints])
      tape := (hf.tape (by simp [forLoop, Stmt.Moves])).1
      head := (hf.tape (by simp [forLoop, Stmt.Moves])).2 }
  exact ⟨by omega, hr, hkp.inp, hkp.ext (new := []) (by rw [hf.live]; rfl) (by rw [hu]; rfl)⟩

/-- Copying an array of `n` cells costs at most `6 n + 6` operations. -/
theorem copyArr_spec : CopyArrSpec copyArr := by
  intro w t v A B n σ hn h1 ht hA hB hAB hw
  have hres : WP w (copyArr t v A B) (fun k τ => k ≤ 5 * n + 3 ∧ τ.arr B = σ.arr A) σ := by
    refine forLoop_wp_const n (fun k ρ => ρ.arr A = σ.arr A ∧
        ρ.arr B = tab n (fun i => if i < k then (σ.arr A)[i]?.getD 0
          else (σ.arr B)[i]?.getD 0)) 2
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega) (by simp [Stmt.Assigns]; omega)
      hn h1 hw
      (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h) ⟨rfl, ?_⟩
      (fun k ρ hk ⟨hL, hP⟩ hi _ _ => ?_)
      (fun k ρ hk ⟨hL, hP⟩ _ _ _ _ => ⟨by omega, ?_⟩)
    · simp only [Nat.not_lt_zero, ↓reduceIte]
      exact eq_tab hB
    · wp_simp [hi, hL, hP, hAB]
      refine ⟨by omega, by simpa using hk, by omega, ?_⟩
      rw [set_tab]
      refine tab_congr fun i hi' => ?_
      rw [Function.update_apply]
      by_cases h₁ : i = k
      · subst h₁; simp
      · simp only [h₁, ↓reduceIte]
        split_ifs <;> first | rfl | omega
    · rw [hP]
      refine (tab_congr fun i hi => ?_).trans (eq_tab hA).symm
      simp [hi]
  refine ((hres.frame').used_frame fun C _ => by simp [copyArr, forLoop, Stmt.Pushes]).mono
    fun k τ ⟨⟨⟨hk, hr⟩, hf⟩, hu⟩ => ?_
  have hkp : Keeps (win v 20 30) (· = B) σ τ :=
    { var := fun x hx => by
        simp only [win] at hx
        exact hf.var x (by simp [copyArr, forLoop, Stmt.Assigns]; omega)
      arr := fun C hC => hf.arr C (by simp [copyArr, forLoop, Stmt.Writes]; exact hC)
      inp := hf.inp (by simp [copyArr, forLoop, Stmt.Reads])
      out := hf.out (by simp [copyArr, forLoop, Stmt.Prints])
      tape := (hf.tape (by simp [copyArr, forLoop, Stmt.Moves])).1
      head := (hf.tape (by simp [copyArr, forLoop, Stmt.Moves])).2 }
  exact ⟨by omega, hr, hkp.inp, hkp.ext (new := []) (by rw [hf.live]; rfl) (by rw [hu]; rfl)⟩

/-! ### The check of the histogram -/

/-- Two lists agree on their first `k + 1` entries iff they agree on the first `k` and at the
position `k`. -/
theorem take_succ_eq_iff {l l' : List ℕ} {k : ℕ} (h : k < l.length) (h' : k < l'.length) :
    l.take (k + 1) = l'.take (k + 1) ↔ l.take k = l'.take k ∧ l[k]?.getD 0 = l'[k]?.getD 0 := by
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem h,
    List.getElem?_eq_getElem h']
  simp only [Option.toList_some, Option.getD_some]
  constructor
  · intro e
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp [Nat.min_eq_left h.le, Nat.min_eq_left h'.le])
    exact ⟨e1, by simpa using e2⟩
  · rintro ⟨e1, e2⟩
    rw [e1, e2]

/-- The check of the histogram costs at most `10 (n + 2)` operations. -/
theorem chkHist_spec : ChkHistSpec chkHist := by
  intro w t v d dref n σ hn h1 ht hl hl' hw
  rw [chkHist, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.setVar_var, Function.update_of_ne (show t ≠ v + 5 by omega),
    Function.update_of_ne (show t + 4 ≠ v + 5 by omega), hn, h1]
  refine ⟨by omega, ?_⟩
  set σ₁ := (σ.setVar (v + 5) 1).setVar (v + 25) (n + 1) with hσ₁
  have hres : WP w (forLoop (v + 21) (v + 25) (v + 22) (t + 4) (chkHistRound v d dref))
      (fun k τ => k ≤ 7 * (n + 1) + 3 ∧
        τ.var (v + 5) = (if σ.arr (d + 8) = σ.arr (dref + 8) then 1 else 0)) σ₁ := by
    refine forLoop_wp_const (n + 1) (fun k ρ => ρ.arr = σ.arr ∧ ρ.var (v + 5) =
        (if (σ.arr (d + 8)).take k = (σ.arr (dref + 8)).take k then 1 else 0)) 4
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [chkHistRound, Stmt.Assigns]) (by simp [chkHistRound, Stmt.Assigns])
      (by simp [chkHistRound, Stmt.Assigns]; omega)
      (by simp [hσ₁])
      (by rw [hσ₁, HState.setVar_var, Function.update_of_ne (by omega), HState.setVar_var,
        Function.update_of_ne (by omega)]; exact h1) (by omega)
      (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
      ⟨rfl, by simp [hσ₁]⟩
      (fun k ρ hk ⟨ha, hP⟩ hi _ _ => ?_)
      (fun k ρ hk ⟨_, hP⟩ _ _ _ _ => ⟨by omega, ?_⟩)
    · wp_simp [chkHistRound, hi, ha, hP]
      refine ⟨by omega, by omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
      have h := take_succ_eq_iff (l := σ.arr (d + 8)) (l' := σ.arr (dref + 8)) (k := k)
        (by omega) (by omega)
      refine ⟨le_rfl, ?_⟩
      by_cases e1 : (σ.arr (d + 8)).take k = (σ.arr (dref + 8)).take k <;>
        by_cases e2 : (σ.arr (d + 8))[k]?.getD 0 = (σ.arr (dref + 8))[k]?.getD 0 <;>
        simp [h, e1, e2]
    · rw [hP, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  refine ((hres.frame').used_frame fun B _ => by
    simp [chkHistRound, forLoop, Stmt.Pushes]).mono fun k τ ⟨⟨⟨hk, hr⟩, hf⟩, hu⟩ => ?_
  have hkp : Keeps (fun y => y = v + 5 ∨ win v 20 30 y) (fun _ => False) σ τ :=
    { var := fun x hx => by
        simp only [win, not_or] at hx
        rw [hf.var x (by simp [chkHistRound, forLoop, Stmt.Assigns]; omega), hσ₁,
          HState.setVar_var, Function.update_of_ne (by omega), HState.setVar_var,
          Function.update_of_ne (by omega)]
      arr := fun B _ => by
        rw [hf.arr B (by simp [chkHistRound, forLoop, Stmt.Writes])]
        rfl
      inp := hf.inp (by simp [chkHistRound, forLoop, Stmt.Reads])
      out := hf.out (by simp [chkHistRound, forLoop, Stmt.Prints])
      tape := (hf.tape (by simp [chkHistRound, forLoop, Stmt.Moves])).1
      head := (hf.tape (by simp [chkHistRound, forLoop, Stmt.Moves])).2 }
  exact ⟨by omega, hr, hkp.inp, hkp.ext (new := []) (by rw [hf.live]; rfl) (by rw [hu]; rfl)⟩

end GraphLinear.Dense
