import GraphLinear.KernelMachine.CycDfs
import GraphLinear.KernelMachine.Functional

/-!
# The next vertex of a walk through the core

`nextProg U one z0 P C N OFF CD` computes `nextCore R cd p c` into the variable `U`: the first
entry `x` of the row of `c` (the entries `N[OFF[c]], …, N[OFF[c + 1] - 1]`) with `CD[x] ≠ 0` and
`x ≠ p`, or `0` if there is none, where `p` and `c` are in the variables `P` and `C`. It scans
the whole row with a flag for the first hit, in at most `14 deg c + 12` operations
(`nextProg_wp`).
-/

namespace GraphLinear.KernelMachine

open Structured Routines

/-- A function on the vertices as a table. -/
theorem ofFn_eq_tab {n : ℕ} (f : Fin n → ℕ) : List.ofFn f = tab n (ext0 f) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₁
  simp [tab, ext0, h₁]

/-- One round of the scan of the row: test the entry at `U + 3` and step. -/
def nextRound (U one z0 P N CD : ℕ) : Stmt :=
  .seq (.load (U + 6) N (U + 3)) <| .seq (.load (U + 7) CD (U + 6)) <|
  .seq (.alu .lt (U + 8) z0 (U + 7)) <| .seq (.alu .eq (U + 9) (U + 6) P) <|
  .seq (.alu .sub (U + 9) one (U + 9)) <| .seq (.alu .mul (U + 8) (U + 8) (U + 9)) <|
  .seq (.alu .eq (U + 9) (U + 4) z0) <| .seq (.alu .mul (U + 8) (U + 8) (U + 9)) <|
  .seq (.ite (U + 8) (.seq (.alu .add U (U + 6) z0) (.alu .add (U + 4) one z0)) .skip) <|
  .seq (.alu .add (U + 3) (U + 3) one) (.alu .lt (U + 5) (U + 3) (U + 2))

/-- **The next vertex of a walk through the core** (variables `U, …, U + 9`). -/
def nextProg (U one z0 P C N OFF CD : ℕ) : Stmt :=
  .seq (.alu .add (U + 1) C one) <| .seq (.load (U + 2) OFF (U + 1)) <|
  .seq (.load (U + 3) OFF C) <| .seq (.const U 0) <| .seq (.const (U + 4) 0) <|
  .seq (.alu .lt (U + 5) (U + 3) (U + 2)) <| .loop (U + 5) (nextRound U one z0 P N CD)

variable {w : ℕ}

/-- The first hit of a prefix of a row, as computed by the scan. -/
theorem headD_filter_take_succ {l : List ℕ} {j : ℕ} (hj : j < l.length) (q : ℕ → Bool) :
    ((l.take (j + 1)).filter q).headD 0 =
      if (l.take j).filter q = [] then (if q l[j] then l[j] else 0)
      else ((l.take j).filter q).headD 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.filter_append]
  split_ifs with h1 h2
  · simp [h1, h2]
  · simp [h1, h2]
  · obtain ⟨a, l', e⟩ := List.exists_cons_of_ne_nil h1
    rw [e]
    rfl

theorem guard_eq (a x p f : ℕ) :
    (if 0 < a then 1 else 0) * (1 - if x = p then 1 else 0) * (if f = 0 then 1 else 0) =
      if 0 < a ∧ x ≠ p ∧ f = 0 then 1 else 0 := by
  by_cases h1 : 0 < a <;> by_cases h2 : x = p <;> by_cases h3 : f = 0 <;> simp [h1, h2, h3]

/-- **The contract of the next vertex.** -/
theorem nextProg_wp {U one z0 P C N OFF CD n : ℕ} {R : ℕ → List ℕ} {cd : ℕ → ℕ}
    {o : ℕ → ℕ} {p c : ℕ} {σ : HState}
    (hc : c < n) (hOFF : σ.arr OFF = tab (n + 1) o) (hoc : o c + (R c).length = o (c + 1))
    (hrow : ∀ k < (R c).length, (σ.arr N)[o c + k]? = (R c)[k]?)
    (hRn : ∀ x ∈ R c, x < n) (hCD : σ.arr CD = tab n cd)
    (hP : σ.var P = p) (hC : σ.var C = c) (h1 : σ.var one = 1) (h0 : σ.var z0 = 0)
    (hw : o (c + 1) + n + 2 < 2 ^ w) (hcdw : ∀ x < n, cd x < 2 ^ w)
    (hU : ∀ x ∈ [one, z0, P, C], x < U ∨ U + 9 < x) :
    WP w (nextProg U one z0 P C N OFF CD) (fun k τ =>
      k ≤ 14 * (R c).length + 12 ∧ τ.var U = nextCore R cd p c ∧
      Keeps (fun x => U ≤ x ∧ x ≤ U + 9) (fun _ => False) σ τ ∧ τ.live = σ.live ∧
      τ.used = σ.used) σ := by
  set q : ℕ → Bool := fun x => decide (cd x ≠ 0 ∧ x ≠ p)
  set Rc := R c
  have hU' : one ≠ U ∧ one ≠ U + 1 ∧ one ≠ U + 2 ∧ one ≠ U + 3 ∧ one ≠ U + 4 ∧ one ≠ U + 5 ∧
      one ≠ U + 6 ∧ one ≠ U + 7 ∧ one ≠ U + 8 ∧ one ≠ U + 9 ∧ z0 ≠ U ∧ z0 ≠ U + 1 ∧ z0 ≠ U + 2 ∧
      z0 ≠ U + 3 ∧ z0 ≠ U + 4 ∧ z0 ≠ U + 5 ∧ z0 ≠ U + 6 ∧ z0 ≠ U + 7 ∧ z0 ≠ U + 8 ∧ z0 ≠ U + 9 ∧
      P ≠ U ∧ P ≠ U + 1 ∧ P ≠ U + 2 ∧ P ≠ U + 3 ∧ P ≠ U + 4 ∧ P ≠ U + 5 ∧ P ≠ U + 6 ∧ P ≠ U + 7 ∧
      P ≠ U + 8 ∧ P ≠ U + 9 ∧ C ≠ U ∧ C ≠ U + 1 ∧ C ≠ U + 2 ∧ C ≠ U + 3 ∧ C ≠ U + 4 ∧ C ≠ U + 5 ∧
      C ≠ U + 6 ∧ C ≠ U + 7 ∧ C ≠ U + 8 ∧ C ≠ U + 9 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hU
    omega
  have hoc' : o c ≤ o (c + 1) := by omega
  have e1 : (tab (n + 1) o)[c + 1]?.getD 0 = o (c + 1) := getD_tab o (by omega)
  have e0 : (tab (n + 1) o)[c]?.getD 0 = o c := getD_tab o (by omega)
  have hcore : WP w (.loop (U + 5) (nextRound U one z0 P N CD)) (fun k τ =>
      k ≤ 14 * Rc.length + 1 ∧ τ.var U = nextCore R cd p c)
      ((((((σ.setVar (U + 1) (c + 1)).setVar (U + 2) (o (c + 1))).setVar (U + 3) (o c)).setVar
        U 0).setVar (U + 4) 0).setVar (U + 5) (if o c < o (c + 1) then 1 else 0)) := by
    refine wp_loop_count_le Rc.length (fun j ρ => ρ.var (U + 3) = o c + j ∧
        ρ.var (U + 2) = o (c + 1) ∧ ρ.var U = ((Rc.take j).filter q).headD 0 ∧
        ρ.var (U + 4) = (if (Rc.take j).filter q = [] then 0 else 1) ∧
        ρ.var (U + 5) = (if j < Rc.length then 1 else 0) ∧
        ρ.arr N = σ.arr N ∧ ρ.arr CD = tab n cd ∧ ρ.var P = p ∧ ρ.var one = 1 ∧
        ρ.var z0 = 0) (fun _ => 13) ?_ ?_ ?_ ?_
    · rintro j ρ hj ⟨-, -, -, -, hf, -⟩
      rw [hf]
      split_ifs <;> simp <;> omega
    · rintro j ρ hj ⟨hi, he, hr, hfd, -, hN', hCD', hP', h1', h0'⟩
      have hx : (σ.arr N)[o c + j]?.getD 0 = Rc[j] := by
        rw [hrow j hj, List.getElem?_eq_getElem hj, Option.getD_some]
      have hxn : Rc[j] < n := hRn _ (List.getElem_mem hj)
      have hlen : o c + j < (σ.arr N).length := by
        have := hrow j hj
        rw [List.getElem?_eq_getElem hj] at this
        exact (List.getElem?_eq_some_iff.1 this).1
      have hcdx : (tab n cd)[Rc[j]]?.getD 0 = cd Rc[j] := getD_tab cd hxn
      have hcw := hcdw _ hxn
      have hstep := headD_filter_take_succ hj q
      have hfil : (Rc.take (j + 1)).filter q =
          (Rc.take j).filter q ++ (if q Rc[j] then [Rc[j]] else []) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.filter_append]
        simp [List.filter_singleton]
      have hq : q Rc[j] = decide (cd Rc[j] ≠ 0 ∧ Rc[j] ≠ p) := rfl
      have hfd0 : (if (Rc.take j).filter q = [] then 0 else 1) = 0 ↔ (Rc.take j).filter q = [] :=
        by split_ifs with h <;> simp [h]
      wp_simp [nextRound, hi, hN', hCD', hP', h1', h0', hU', hx, hcdx, hfd, he, guard_eq]
      have hw1 : 1 < 2 ^ w := by omega
      refine ⟨hlen, by simp; omega, by split_ifs <;> omega, by split_ifs <;> omega,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
        by split_ifs <;> omega, ?_⟩
      simp only [hfd0]
      by_cases hg : 0 < cd Rc[j] ∧ Rc[j] ≠ p ∧ (Rc.take j).filter q = []
      · have hqx : q Rc[j] = true := by simp [hq]; omega
        rw [ite_eq_right (by simp [hg])]
        refine ⟨by omega, hw1, by omega, by split_ifs <;> omega, le_rfl, by omega, ?_, ?_, ?_⟩
        · rw [hfil, hg.2.2, hqx]; rfl
        · rw [hfil, hg.2.2, hqx]; simp
        · simp only [show o c + j + 1 < o (c + 1) ↔ j + 1 < Rc.length by omega]
      · rw [ite_eq_left (ite_eq_right hg)]
        have hqx : (Rc.take j).filter q = [] → q Rc[j] = false := fun hC => by
          simp only [hq, decide_eq_false_iff_not, not_and, not_not]
          intro hcd
          by_contra hne
          exact hg ⟨by omega, hne, hC⟩
        refine ⟨by omega, by split_ifs <;> omega, by omega, by omega, ?_, ?_, ?_⟩
        · rw [hr, hstep]
          split_ifs with hC h2
          · exact absurd h2 (by simp [hqx hC])
          · simp [hC]
          · rfl
        · rw [hfil]
          by_cases hC : (Rc.take j).filter q = []
          · simp [hC, hqx hC]
          · simp [hC]
        · simp only [show o c + j + 1 < o (c + 1) ↔ j + 1 < Rc.length by omega]
    · rintro k ρ hk ⟨-, -, hr, -⟩
      refine ⟨?_, ?_⟩
      · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hk
        omega
      · rw [hr, List.take_of_length_le le_rfl]
        rfl
    · refine ⟨by simp, by simp, by simp, by simp, ?_, by simp, by simp [hCD], by simp [hU', hP],
        by simp [hU', h1], by simp [hU', h0]⟩
      simp only [HState.setVar_apply, ↓reduceIte]
      split_ifs <;> omega
  suffices H : WP w (nextProg U one z0 P C N OFF CD) (fun k τ =>
      k ≤ 14 * Rc.length + 12 ∧ τ.var U = nextCore R cd p c) σ by
    refine ((H.frame').used_frame fun B _ => by
      simp [nextProg, nextRound, Stmt.Pushes]).mono
      fun k τ ⟨⟨⟨hk, hr⟩, hf⟩, hu⟩ => ⟨hk, hr, hf.keeps (fun x hx => ?_) (fun B hB => ?_)
        (by simp [nextProg, nextRound, Stmt.Reads]) (by simp [nextProg, nextRound, Stmt.Prints])
        (by simp [nextProg, nextRound, Stmt.Moves]), hf.live, hu⟩
    · simp only [nextProg, nextRound, Stmt.Assigns, or_false] at hx
      omega
    · simp [nextProg, nextRound, Stmt.Writes] at hB
  wp_simp [nextProg, hC, h1, h0, hU', hOFF, e0, e1]
  refine ⟨by omega, by simp; omega, by simp; omega, by split_ifs <;> omega, ?_⟩
  exact hcore.mono fun k τ ⟨hk, hr⟩ => ⟨by omega, hr⟩

end GraphLinear.KernelMachine
