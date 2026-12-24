import GraphLinear.Pilot.Code

/-!
# The output of the canonical part

`writeArr t A len` writes the array `A` of `N` words, `N` in the variable `len`, in `5 N + 3`
operations (`writeArr_wp`); `outCanon t a` writes the canonical edge words `L` (array `a + 11`),
the marker `n` and the numbering `Π` (array `a + 4`) in at most `10 (n + 2 m + 1)` operations,
changing only the variables `t + 40, t + 41, t + 42` and the output (`outCanon_wp`).
-/

namespace GraphLinear.Pilot

open Machine Structured

variable {w : ℕ}

/-- Writing an array of `N` words costs `5 N + 3` operations. -/
theorem writeArr_wp {t A len N : ℕ} {σ : HState} (hN : σ.var len = N) (h1 : σ.var (t + 4) = 1)
    (hA : (σ.arr A).length = N) (hw : N + 1 < 2 ^ w) (hl : len < t + 40 ∨ t + 42 < len) :
    WP w (writeArr t A len) (fun c τ => c ≤ 5 * N + 3 ∧ τ.out = σ.out ++ σ.arr A ∧
      τ.arr = σ.arr) σ := by
  refine forLoop_wp_const N (fun k ρ => ρ.out = σ.out ++ (σ.arr A).take k ∧ ρ.arr = σ.arr) 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega) (by simp [Stmt.Assigns])
    hN h1 hw (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h) (by simp)
    (fun k ρ hk ⟨ho, ha⟩ hi _ _ => ?_) (fun c ρ hc ⟨ho, ha⟩ _ _ _ _ => ⟨by omega, ?_, ha⟩)
  · wp_simp [hi, ha, ho]
    refine ⟨by omega, le_rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
    simp
  · rw [ho, List.take_of_length_le (by omega)]

/-- **The output of the canonical part.** -/
theorem outCanon_wp (t a n : ℕ) (σ : HState) (h0 : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hL : (σ.arr (a + 11)).length = σ.var (t + 1)) (hP : (σ.arr (a + 4)).length = n)
    (hw : σ.var (t + 1) + n + 1 < 2 ^ w) :
    WP w (outCanon t a) (fun c τ => c ≤ 10 * (n + σ.var (t + 1) + 1) ∧
      τ.out = σ.out ++ σ.arr (a + 11) ++ n :: σ.arr (a + 4) ∧ τ.inp = σ.inp ∧
      (∀ x, ¬ win t 40 60 x → τ.var x = σ.var x) ∧ τ.arr = σ.arr ∧ τ.live = σ.live ∧
      τ.tape = σ.tape ∧ τ.head = σ.head) σ := by
  rw [outCanon, wp_seq]
  refine ((writeArr_wp rfl h1 hL (by omega) (by omega)).frame').mono
    fun c₁ τ₁ ⟨⟨hc₁, ho₁, ha₁⟩, hf₁⟩ => ?_
  have v₁ : ∀ x, ¬ win t 40 60 x → τ₁.var x = σ.var x := fun x hx =>
    hf₁.var x (by simp only [win] at hx; simp [writeArr, forLoop, Stmt.Assigns]; omega)
  rw [wp_seq, wp_write]
  set τ₂ := τ₁.setOut (τ₁.out ++ [τ₁.var t]) with hτ₂
  refine ((writeArr_wp (N := n) (σ := τ₂) (by simp [hτ₂, v₁ t (by simp [win]), h0])
    (by simp [hτ₂, v₁ (t + 4) (by simp [win]), h1]) (by simp [hτ₂, ha₁, hP]) (by omega)
    (by omega)).frame').mono fun c₃ τ₃ ⟨⟨hc₃, ho₃, ha₃⟩, hf₃⟩ => ?_
  refine ⟨by omega, ?_, ?_, fun x hx => ?_, by rw [ha₃]; simp [hτ₂, ha₁], ?_, ?_, ?_⟩
  · rw [ho₃, hτ₂, HState.setOut_out, ho₁, v₁ t (by simp [win]), h0]
    simp [ha₁]
  · rw [hf₃.inp (by simp [writeArr, forLoop, Stmt.Reads]), hτ₂, HState.setOut_inp,
      hf₁.inp (by simp [writeArr, forLoop, Stmt.Reads])]
  · simp only [win] at hx
    rw [hf₃.var x (by simp [writeArr, forLoop, Stmt.Assigns]; omega), hτ₂, HState.setOut_var,
      v₁ x (by simp only [win]; omega)]
  · rw [hf₃.live, hτ₂, HState.setOut_live, hf₁.live]
  · rw [(hf₃.tape (by simp [writeArr, forLoop, Stmt.Moves])).1, hτ₂, HState.setOut_tape,
      (hf₁.tape (by simp [writeArr, forLoop, Stmt.Moves])).1]
  · rw [(hf₃.tape (by simp [writeArr, forLoop, Stmt.Moves])).2, hτ₂, HState.setOut_head,
      (hf₁.tape (by simp [writeArr, forLoop, Stmt.Moves])).2]

end GraphLinear.Pilot
