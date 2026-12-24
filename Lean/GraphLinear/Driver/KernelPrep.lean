import GraphLinear.Driver.Contracts
import GraphLinear.Routines.ScaleInit
import GraphLinear.Structured.SaveVars

/-!
# The preparation of the entries of the kernel procedure

The kernel branch of `KernelMachine` reads the scale `ℓ n` in the variable `999` and writes the
variables `1000, …, 3600`, while the block of the kernel procedure in the driver ends at the
variable `2999`. Every entry of the kernel procedure therefore starts with the preparation
`prep t a`: it allocates the array `1900` of `601` cells, stores the variables
`3000, …, 3600` in it (`saveVars`), computes the scales (`ScaleInit.scales`, in the variables
`1000, …, 1019`) and puts `ℓ n` into the variable `999`. After the branch, `unprep t a` loads
the stored variables back.

* `prep_runs`: the contract of the preparation, with the description `Prepped` of the state
  after it;
* `Prepped.grows`: a frame of the branch after the preparation is a frame from the start;
* `decline_wp`, `accept_wp`: the ends of an entry, which restore the variables and, on
  acceptance, copy the number of ambiguous vertices into the variable `1500`.
-/

namespace GraphLinear.Driver.KernelEntry

open Machine Input Structured Structured.Incidence Scales Pilot Routines.ScaleInit
  Structured.SaveVars
open scoped Classical

variable {w : ℕ}

/-- **The preparation of an entry**: save the variables `3000, …, 3600` in the new array
`1900`, compute the scales and put `ℓ n` into the variable `999`. -/
def prep (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (t + 990) 601) <| .scope (a + 1900) (t + 990) <|
    .seq (saveVars (t + 991) (a + 1900) (t + 3000) 601) <| .seq (scales t (t + 1000)) <|
    .seq (.alu .mul (t + 999) (t + 1001) (t + 4)) k

/-- **The end of an entry**: load the variables `3000, …, 3600` back and continue. -/
def unprep (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (restoreVars (t + 991) (a + 1900) (t + 3000) 601) k

/-- The state `τ` after the preparation from the state `σ`: the incidence lists are intact,
the variable `999` holds the scale, the array `1900` is new and holds the variables
`3000, …, 3600` of `σ`, and only the variables `990, 991, 999, …, 1019` have changed. -/
structure Prepped (t a n : ℕ) (es : List (ℕ × ℕ)) (σ τ : HState) : Prop where
  rows : HasRows t a n es τ
  scale : τ.var (t + 999) = ℓ n
  saved : ∀ i, i < 601 → (τ.arr (a + 1900))[i]?.getD 0 = σ.var (t + 3000 + i)
  len : (τ.arr (a + 1900)).length = 601
  var : ∀ x, ¬ (t + 990 ≤ x ∧ x < t + 1020) → τ.var x = σ.var x
  var998 : τ.var (t + 998) = σ.var (t + 998)
  arr : ∀ B, B ≠ a + 1900 → τ.arr B = σ.arr B
  live : τ.live = (a + 1900) :: σ.live
  used : τ.used = σ.used + 601
  inp : τ.inp = σ.inp
  out : τ.out = σ.out
  tape : τ.tape = σ.tape
  head : τ.head = σ.head

/-- The scale is at most `n + 2`. -/
theorem scale_le (n : ℕ) : ℓ n ≤ n + 2 := by
  have h1 : Nat.clog 2 (b n) ≤ b n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h2 : b n ≤ n + 1 := Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  rw [ℓ]
  exact max_le (by omega) (by omega)

/-- **The contract of the preparation.** From the incidence lists, with the array `1900` dead
and `601` free cells, the preparation costs at most `20 (b n + 1) + 1806` operations. -/
theorem prep_runs {t a n : ℕ} {es : List (ℕ × ℕ)} :
    Runs w (prep t a)
      (fun σ => HasRows t a n es σ ∧ a + 1900 ∉ σ.live ∧ σ.used + 601 < 2 ^ w ∧
        4 * (n + 2) < 2 ^ w)
      (fun _ => False) (Prepped t a n es) (fun _ => 20 * (b n + 1) + 1806) := by
  rintro k Q σ hQ ⟨hr, hlive, hcap, hw4⟩ - hk
  have hℓ := scale_le n
  rw [prep, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_scope]
  simp only [HState.setVar_live, HState.used_setVar, HState.setVar_apply, ↓reduceIte]
  refine ⟨hlive, hcap, ?_⟩
  set σ₁ := (σ.setVar (t + 990) 601).alloc (a + 1900) 601 with hσ₁
  have v₁ : ∀ x, x ≠ t + 990 → σ₁.var x = σ.var x := fun x hx => by simp [hσ₁, hx]
  have a₁ : ∀ B, B ≠ a + 1900 → σ₁.arr B = σ.arr B := fun B hB => by simp [hσ₁, hB]
  have u₁ : σ₁.used = σ.used + 601 := by
    rw [hσ₁, HState.used_alloc _ (by simpa using hlive)]
    simp
  have l₁ : (σ₁.arr (a + 1900)).length = 601 := by
    simp only [hσ₁, HState.alloc_arr, ↓reduceIte, List.length_replicate]
  rw [wp_seq]
  refine (saveVars_wp (by omega : t + 991 < t + 3000) 601 σ₁ l₁.ge (by omega)).mono ?_
  rintro c₁ σ₂ ⟨rfl, hs⟩
  have v₂ : ∀ x, x ≠ t + 990 → x ≠ t + 991 → σ₂.var x = σ.var x := fun x h0 h1 => by
    rw [hs.var x h1, v₁ x h0]
  rw [wp_seq]
  refine (scales_wp w t (t + 1000) n σ₂ (by rw [v₂ _ (by omega) (by omega), hr.var_n])
    (by rw [v₂ _ (by omega) (by omega), hr.var_one]) (Or.inl (by omega)) hw4).mono ?_
  rintro c₂ σ₃ ⟨hc₂, -, hvℓ, -, -, hinp, he⟩
  have v₃ : ∀ x, ¬ (t + 990 ≤ x ∧ x < t + 1020) → σ₃.var x = σ.var x := fun x hx => by
    rw [he.var x (by simp only [win]; omega), v₂ x (by omega) (by omega)]
  have h998 : σ₃.var (t + 998) = σ.var (t + 998) := by
    rw [he.var _ (by simp only [win]; omega), v₂ _ (by omega) (by omega)]
  have a₃ : ∀ B, B ≠ a + 1900 → σ₃.arr B = σ.arr B := fun B hB => by
    rw [he.arr B not_false, hs.arr B hB, a₁ B hB]
  rw [wp_seq, wp_alu, show t + 1001 = t + 1000 + 1 from rfl, hvℓ, v₃ (t + 4) (by omega), hr.var_one]
  simp only [AluOp.eval, Nat.mul_one]
  refine ⟨by omega, ?_⟩
  refine (hk not_false _ ?_).mono fun c τ' h => ?_
  · refine ⟨hr.congr ?_ ?_ ?_ ?_ ?_ ?_, by simp, fun i hi => ?_, ?_, fun x hx => ?_, ?_,
      fun B hB => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [v₃ t (by omega)]
    · simp [v₃ (t + 1) (by omega)]
    · simp [v₃ (t + 4) (by omega)]
    · simpa using a₃ (a + 1) (by omega)
    · simpa using a₃ (a + 2) (by omega)
    · simpa using a₃ (a + 3) (by omega)
    · simp only [HState.setVar_arr]
      rw [he.arr _ not_false, hs.cells i hi, v₁ _ (by omega)]
    · simp only [HState.setVar_arr]
      rw [he.arr _ not_false, hs.len, l₁]
    · simp only [HState.setVar_apply, show x ≠ t + 999 by omega, ↓reduceIte]
      exact v₃ x hx
    · simpa using h998
    · simpa using a₃ B hB
    · simp only [HState.setVar_live]
      rw [he.live, hs.live]
      simp [hσ₁]
    · simp only [HState.used_setVar]
      rw [he.used, hs.used, u₁]
    · simp only [HState.setVar_inp]
      rw [hinp, hs.inp]
      simp [hσ₁]
    · simp only [HState.setVar_out]
      rw [he.out, hs.out]
      simp [hσ₁]
    · simp only [HState.setVar_tape]
      rw [he.tape, hs.tape]
      simp [hσ₁]
    · simp only [HState.setVar_head]
      rw [he.head, hs.head]
      simp [hσ₁]
  · simp only [HState.free_out]
    exact hQ _ _ _ (by beta_reduce; omega) h

/-- A frame of the branch after the preparation is a frame from the start of the entry, with
the cells of the array `1900` added. -/
theorem Prepped.grows {t a n c c' V₁ : ℕ} {es : List (ℕ × ℕ)} {σ σ₁ τ : HState}
    (h : Prepped t a n es σ σ₁)
    (g : Grows (win t 1000 V₁) (fun B => a + 1000 ≤ B ∧ B < a + 1350) c σ₁ τ)
    (hV : 1020 ≤ V₁) (hc : 601 + c ≤ c') :
    Grows (win t 990 V₁) (fun B => a + 1000 ≤ B ∧ B < a + 2000) c' σ τ where
  var x hx := by
    simp only [win] at hx
    rw [g.var x (by simp only [win]; omega), h.var x (by omega)]
  arr B hB := by rw [g.arr B (by omega), h.arr B (by omega)]
  live B hB hl := by
    have := g.live B (by omega) hl
    rw [h.live, List.mem_cons] at this
    exact this.resolve_left (by omega)
  used := by have := g.used; have := h.used; omega
  inp := g.inp.trans h.inp
  out := g.out.trans h.out
  tape := g.tape.trans h.tape
  head := g.head.trans h.head

/-- **The end of a declining entry.** After the branch, the stored variables are loaded back in
`1202` operations, and the continuation starts in a state that differs from the start of the
entry only inside the block of the kernel procedure. -/
theorem decline_wp {t a n c c' : ℕ} {es : List (ℕ × ℕ)} {σ σ₁ τ : HState} {k : Stmt}
    {Q : ℕ → HState → Prop} (h : Prepped t a n es σ σ₁)
    (g : Grows (win t 1000 3601) (fun B => a + 1000 ≤ B ∧ B < a + 1350) c σ₁ τ)
    (hc : 601 + c ≤ c') (hw : 601 ≤ 2 ^ w)
    (hk : ∀ ρ, Grows (win t 990 3000) (fun B => a + 1000 ≤ B ∧ B < a + 2000) c' σ ρ →
      (∀ x, x ≠ t + 991 → ¬ (t + 3000 ≤ x ∧ x < t + 3601) → ρ.var x = τ.var x) →
      ρ.arr = τ.arr → WP w k (fun d τ' => Q (1202 + d) τ') ρ) :
    WP w (unprep t a k) Q τ := by
  have g₀ := h.grows g (by omega) hc
  have hA : τ.arr (a + 1900) = σ₁.arr (a + 1900) := g.arr _ (by omega)
  rw [unprep, wp_seq]
  refine (restoreVars_wp (by omega : t + 991 < t + 3000) 601 τ (by rw [hA, h.len])
    hw).mono ?_
  rintro d ρ ⟨rfl, hr⟩
  refine hk ρ ⟨fun x hx => ?_, fun B hB => by rw [hr.arr]; exact g₀.arr B hB,
    fun B hB hl => g₀.live B hB (by rwa [hr.live] at hl), by rw [hr.used]; exact g₀.used,
    hr.inp.trans g₀.inp, hr.out.trans g₀.out, hr.tape.trans g₀.tape, hr.head.trans g₀.head⟩
    (fun x h1 h2 => hr.var x h1 (by omega)) hr.arr
  simp only [win] at hx
  by_cases h3 : t + 3000 ≤ x ∧ x < t + 3601
  · obtain ⟨i, rfl⟩ : ∃ i, x = t + 3000 + i := ⟨x - (t + 3000), by omega⟩
    rw [hr.vals i (by omega), hA, h.saved i (by omega)]
  · rw [hr.var x (by omega) (by omega), g₀.var x (by simp only [win]; omega)]

/-- **The end of an accepting entry.** After the branch, the stored variables are loaded back
and the number of ambiguous vertices is copied from the variable `1800` to the variable
`1500`, in `1203` operations; the continuation starts in a state described by `KernelPost`. -/
theorem accept_wp {C : Relations.GraphCanonizer} {t a n c c' : ℕ} {X : Graph n}
    {es : List (ℕ × ℕ)} {σ σ₁ τ : HState} {k : Stmt} {Q : ℕ → HState → Prop}
    (h : Prepped t a n es σ σ₁) (hone : σ.var (t + 4) = 1)
    (hπ : ∃ π : Equiv.Perm (Fin n), Kernel.kernelRel (Kernel.localCanonRel C) (ℓ n) X π ∧
      τ.arr (a + 1037) = permWords π)
    (hu : τ.var (t + 1800) = Kernel.numAmbiguous X (ℓ n))
    (g : Grows (win t 1000 3601) (fun B => a + 1000 ≤ B ∧ B < a + 1350) c σ₁ τ)
    (hc : 601 + c ≤ c') (hw : 601 ≤ 2 ^ w) (hun : Kernel.numAmbiguous X (ℓ n) < 2 ^ w)
    (hk : ∀ ρ, KernelPost C t a X c' σ ρ → WP w k (fun d τ' => Q (1203 + d) τ') ρ) :
    WP w (unprep t a (.seq (.alu .mul (t + 1500) (t + 1800) (t + 4)) k)) Q τ := by
  refine decline_wp h g hc hw fun ρ gρ hv ha => ?_
  rw [wp_seq, wp_alu, hv _ (by omega) (by omega), hu, gρ.var (t + 4) (by simp only [win]; omega),
    hone]
  simp only [AluOp.eval, Nat.mul_one]
  refine ⟨hun, ?_⟩
  refine (hk _ ⟨?_, by simp, ?_⟩).mono fun d τ' hq => by
    rwa [show 1203 + d = 1202 + (1 + d) by omega] at hq
  · obtain ⟨π, h1, h2⟩ := hπ
    exact ⟨π, h1, by simpa [ha] using h2⟩
  · exact ⟨fun x hx => by
        have hx' : x ≠ t + 1500 := fun e => hx (by simp only [win]; omega)
        simp only [HState.setVar_apply, hx', ↓reduceIte]
        exact gρ.var x hx,
      gρ.arr, gρ.live, gρ.used, gρ.inp, gρ.out, gρ.tape, gρ.head⟩

end GraphLinear.Driver.KernelEntry
