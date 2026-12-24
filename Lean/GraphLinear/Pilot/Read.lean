import GraphLinear.Routines.Frames

/-!
# Reading the two graphs of the pilot

`readG fmt t a` is the parser `Parse.parse` of the first graph: it stores an edge list of `G` in
the array `a`, with `n` in `t` and `2 m` in `t + 1` (`readG_runs`, at most `20 (n + m + 1)`
operations).

`readH fmt t a c` reads the second graph `H` with the cutoff at the edge count `m` of `G`, held
as `2 m` in the variable `c`: it sets the capacity to `m` and runs `Parse.parseCap`; it rejects
when the cutoff fires (`|E(H)| > m`) and when the presentation ends with fewer than `m` edges,
so it rejects exactly when `|E(H)| ≠ m` (`readH_runs`). Its cost is at most `25 (n + m + 1)`,
whatever `H` is: this is the check discipline of `model lem::exact_comparison`.
-/

namespace GraphLinear.Pilot

open Machine Input Structured Structured.Incidence

variable {w : ℕ}

/-- Read a presentation of the first graph in the grammar `fmt` (variables `t, …, t + 11`, the
array `a`). -/
def readG (fmt : Format) (t a : ℕ) (k : Stmt) : Stmt := Parse.parse fmt t a k

/-- Read a presentation of the second graph in the grammar `fmt` with the cutoff at
`m = σ.var c / 2`: reject when it has more or fewer than `m` edges. -/
def readH (fmt : Format) (t a c : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (t + 5) 2) <| .seq (.alu .div (t + 2) c (t + 5)) <|
    Parse.parseCap fmt t a <| .ite (t + 3) (reject (t + 5)) <|
      .seq (.alu .eq (t + 5) (t + 1) c) (.ite (t + 5) k (reject (t + 5)))

/-- **The parser of the first graph.** Cost `20 (n + m + 1)`. -/
theorem readG_runs (fmt : Format) (t a : ℕ) {n : ℕ} {G : Graph n} {x : List ℕ}
    (hx : Presents fmt n G x) (rest : List ℕ) :
    Runs w (readG fmt t a)
      (fun σ => σ.inp = x ++ rest ∧ a ∉ σ.live ∧ σ.used + 2 * edgeCount G < 2 ^ w ∧
        2 * (n + n * n + 1) < 2 ^ w)
      (fun _ => False)
      (fun σ τ => τ.inp = rest ∧ τ.var t = n ∧ τ.var (t + 1) = 2 * edgeCount G ∧
        (∃ es, IsEdgeList G es ∧ τ.arr a = flat (vals es)) ∧
        Ext (win t 0 12) (· = a) [a] (2 * edgeCount G) σ τ)
      (fun _ => 20 * (n + edgeCount G + 1)) := by
  rintro k Q σ hQ ⟨hin, ha, hu, hw⟩ - hk
  refine Parse.parse_wp fmt hx hw hu hin ha fun τ c₀ hp hc₀ => ?_
  obtain ⟨es, hes, hE, h1⟩ := hp.edges
  refine (hk not_false τ ⟨hp.inp, hp.order, by rw [h1, hes.length_eq], ⟨es, hes, hE⟩,
    hp.ext⟩).mono fun c τ' h => hQ _ _ _ (by beta_reduce; omega) h

/-- **The parser of the second graph**, with the cutoff at the edge count `m` of the first
graph: it rejects exactly when `H` does not have `m` edges, and costs `25 (n + m + 1)` whatever
the presentation of `H` is. -/
theorem readH_runs (fmt : Format) (t a c : ℕ) {n : ℕ} {H : Graph n} {y : List ℕ}
    (hy : Presents fmt n H y) (rest : List ℕ) (m : ℕ) (hc : c < t ∨ t + 12 ≤ c) :
    Runs w (readH fmt t a c)
      (fun σ => σ.inp = y ++ rest ∧ σ.var c = 2 * m ∧ m ≤ n * n ∧ a ∉ σ.live ∧
        σ.used + 2 * (n * n) < 2 ^ w ∧ 2 * (n + n * n + 1) < 2 ^ w)
      (fun _ => edgeCount H ≠ m)
      (fun σ τ => τ.inp = rest ∧ τ.var t = n ∧ τ.var (t + 1) = 2 * m ∧
        (∃ es, IsEdgeList H es ∧ τ.arr a = flat (vals es)) ∧
        Ext (win t 0 12) (· = a) [a] (2 * m) σ τ)
      (fun _ => 25 * (n + m + 1)) := by
  rintro k Q σ hQ ⟨hin, hc2, hmn, ha, hu, hw⟩ hex hk
  have hmH := edgeCount_le_sq H
  have hc5 : c ≠ t + 5 := by omega
  have hc2' : c ≠ t + 2 := by omega
  rw [readH, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.setVar_apply, hc5, ↓reduceIte, hc2,
    Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]
  refine ⟨by omega, ?_⟩
  set σ₂ := (σ.setVar (t + 5) 2).setVar (t + 2) m with hσ₂
  have v₂ : ∀ x, x < t ∨ t + 11 < x → σ₂.var x = σ.var x := fun x hx => by
    simp [hσ₂, show x ≠ t + 2 by omega, show x ≠ t + 5 by omega]
  refine Parse.parseCap_wp fmt hy hw (by simp [hσ₂]; omega) hmn (by simp [hσ₂])
    (by simpa [hσ₂] using hin) (by simpa [hσ₂] using ha) (fun hle τ c₀ hp hc₀ => ?_)
    (fun hlt τ c₀ hf hc₀ => ?_)
  · obtain ⟨es, hes, hE, h1⟩ := hp.edges
    have hτc : τ.var c = 2 * m := by rw [hp.var c (by omega), v₂ c (by omega), hc2]
    rw [wp_ite]
    simp only [hp.ok, ↓reduceIte, wp_seq, wp_alu, AluOp.eval, h1, hτc, hes.length_eq]
    refine ⟨by split_ifs <;> omega, ?_⟩
    rw [wp_ite]
    by_cases hm : edgeCount H = m
    · simp only [HState.setVar_apply, ↓reduceIte, hm, one_ne_zero]
      have e : Ext (win t 0 12) (· = a) [a] (2 * m) σ (τ.setVar (t + 5) 1) :=
        { var := fun x hx => by
            simp only [win] at hx
            rw [HState.setVar_apply, ite_eq_right_iff.2 (fun h => absurd h (by omega)),
              hp.var x (by omega), v₂ x (by omega)]
          arr := fun B hB => by rw [HState.setVar_arr, hp.arr B hB]; simp [hσ₂]
          live := by simp [hp.live, hσ₂]
          used := by simp [hp.used, hσ₂, hm]
          out := by simp [hp.out, hσ₂]
          tape := by simp [hp.tape, hσ₂]
          head := by simp [hp.head, hσ₂] }
      refine (hk (fun h => h hm) (τ.setVar (t + 5) 1) ⟨by simp [hp.inp], by simp [hp.order],
        by simp [h1, hes.length_eq, hm], ⟨es, hes, by simpa using hE⟩, e⟩).mono
        fun c' τ' h => hQ _ _ _ ?_ (by simpa using h)
      omega
    · have h2 : 2 * edgeCount H ≠ 2 * m := by omega
      simp only [HState.setVar_apply, ↓reduceIte, h2, wp_reject]
      refine hQ _ _ _ ?_ (by simpa [hp.out, hσ₂] using hex hm)
      omega
  · rw [wp_ite]
    simp only [hf.fail, one_ne_zero, ↓reduceIte, wp_reject]
    refine hQ _ _ _ ?_ (by simpa [hf.out, hσ₂] using hex (by omega))
    omega

end GraphLinear.Pilot
