import GraphLinear.NamingMachine.NamesLoops
import GraphLinear.NamingMachine.ContractsSide
import GraphLinear.Naming.Threshold

/-!
# The names on the word RAM

The final test and the names of `Batches` (Algorithm batches: the receivers of the last send
with unique nonempty words, `Naming.names`, on lists `namesL`) as the routine `namesPassImpl`
of the naming, with its contract `NamesPassSpec` (`namesPassImpl_spec`): the singleton cells are
counted (`nmCntLoop_wp`); the constant `etaInv` is loaded, a word since `etaInv < N` above the
threshold (`Naming.etaInv_lt_of_large`); the test `N ≤ etaInv · k` sets the flag; on success the
names are appended (`nmWrLoop_wp`). The routine costs at most `23 nq + 15` operations.
-/

namespace GraphLinear.NamingMachine

open Structured Routines CellScan NamesLoops
open Naming (etaInv)

variable {n : ℕ} {w : ℕ}

/-- **The names**: the constant `1` into `v + 57`; the number `k` of singleton cells into
`v + 40`; the flag `v + 4 := [N ≤ etaInv · k]`; on success the names are appended to `d + 3`
and unmarked in `d + 4`. -/
def namesPassImpl (_t v d : ℕ) : Stmt :=
  .seq (.const (v + 57) 1) <| .seq (.const (v + 40) 0) <| .seq (nmCntLoop v d) <|
  .seq (.const (v + 58) etaInv) <| .seq (.alu .mul (v + 59) (v + 58) (v + 40)) <|
  .seq (.alu .lt (v + 59) (v + 59) (v + 20)) <| .seq (.const (v + 4) 0) <|
    .ite (v + 59) .skip (.seq (.const (v + 56) 0) <| .seq (nmWrLoop v d) (.const (v + 4) 1))

/-- **The names meet their contract**, in at most `23 nq + 15` operations. -/
theorem namesPassImpl_spec : NamesPassSpec namesPassImpl := by
  intro w t a v d n r N X es st ls K σ hI hB hS hK hNn _ hKn
  obtain ⟨hW1, hW2, -⟩ := hI.words
  have hnn : n * n + n < 2 ^ w := by nlinarith
  have hfl := length_flatten_le hS.wf
  have hlq : ls.length ≤ N := by
    have := congrArg List.length hS.qo
    rw [List.length_take, length_tab, hB.lenQO] at this
    omega
  have hw : ls.length + 1 < 2 ^ w := by nlinarith
  have hwf : ls.flatten.length < 2 ^ w := by nlinarith
  have hnames : Naming.names st.Q = namesL ls := by
    rw [← hS.cells]
    exact names_toCells fun l hl => hS.wf.nodup hl
  rw [hnames] at hKn ⊢
  have heta : etaInv < N := Naming.etaInv_lt_of_large hB.large
  have hk : (namesL ls).length ≤ n := (length_namesL_le ls).trans (by omega)
  have hek : etaInv * (namesL ls).length ≤ n * n := Nat.mul_le_mul (by omega) hk
  have core : WP w (namesPassImpl t v d) (fun c τ => c ≤ 30 * (ls.length + 1) ∧
      τ.var (v + 4) = (if N ≤ etaInv * (namesL ls).length then 1 else 0) ∧
      (N ≤ etaInv * (namesL ls).length → NamesAt v d (K ++ namesL ls) τ) ∧
      (τ.arr (d + 3)).length = (σ.arr (d + 3)).length ∧
      (τ.arr (d + 4)).length = (σ.arr (d + 4)).length) σ := by
    rw [namesPassImpl]
    wp_simp
    refine ⟨by omega, ?_⟩
    refine (nmCntLoop_wp (ls := ls) (by simpa using hS.qo) (by simpa using hS.nq) (by simp)
      (by simp) hw hwf).frame'.mono fun c₁ ρ₁ ⟨⟨hc₁, hk₁⟩, hf₁⟩ => ?_
    have ev : ∀ x, x ≠ v + 40 → x < v + 48 ∨ v + 54 < x →
        ρ₁.var x = ((σ.setVar (v + 57) 1).setVar (v + 40) 0).var x := fun x e1 e2 =>
      hf₁.var x (by
        simp only [nmCntLoop, forLoop, nmCntBody, cellSize, Stmt.Assigns, or_false]
        omega)
    have ea : ∀ B, ρ₁.arr B = σ.arr B := fun B => by
      rw [hf₁.arr B (by simp [nmCntLoop, forLoop, nmCntBody, cellSize, Stmt.Writes])]; simp
    have e6 : ρ₁.var (v + 6) = K.length := by
      rw [ev _ (by omega) (by omega)]; simpa using hK.nn
    have e20 : ρ₁.var (v + 20) = N := by rw [ev _ (by omega) (by omega)]; simpa using hB.vn
    have e25 : ρ₁.var (v + 25) = ls.length := by
      rw [ev _ (by omega) (by omega)]; simpa using hS.nq
    have e57 : ρ₁.var (v + 57) = 1 := by rw [ev _ (by omega) (by omega)]; simp
    rw [hk₁, e20]
    refine ⟨by omega, by omega, by split_ifs <;> omega, ?_⟩
    by_cases hs : N ≤ etaInv * (namesL ls).length
    · rw [ite_eq_right (by omega : ¬ etaInv * (namesL ls).length < N), ite_eq_left rfl]
      refine (nmWrLoop_wp (ls := ls) (K := K) (by simpa [ea] using hS.qo)
        (by simpa [ea] using hS.qv) (by simpa using e25) (by simpa using e57) (by simp)
        ⟨by simpa using e6, by simpa [ea] using hK.names, by simpa [ea] using hK.marks⟩
        (by simpa [ea] using hI.lenNames) (by omega) hw (by omega) hwf).mono
        fun c₂ τ ⟨hc₂, hN₂, h3₂⟩ => ⟨by omega, by omega, by rw [ite_eq_left hs],
          fun _ => namesAt_setVar hN₂ (by omega), by rw [h3₂, hI.lenNames],
          by rw [hN₂.marks, List.length_ofFn, hI.lenMarks]⟩
    · rw [ite_eq_left (by omega : etaInv * (namesL ls).length < N), ite_eq_right one_ne_zero]
      exact ⟨by omega, by rw [ite_eq_right hs], fun h' => absurd h' hs, by simp [ea],
        by simp [ea]⟩
  refine (core.frame'.used_frame fun B _ => by
    simp [namesPassImpl, nmCntLoop, nmWrLoop, forLoop, nmCntBody, nmWrBody, cellSize,
      Stmt.Pushes]).mono fun c τ ⟨⟨⟨hc, h4, hN, h3, h4'⟩, hf⟩, hu⟩ => ⟨hc, h4, hN, ?_⟩
  have hA : ∀ B, B ≠ d + 3 → B ≠ d + 4 → τ.arr B = σ.arr B := fun B e1 e2 => hf.arr B (by
    simp only [namesPassImpl, nmCntLoop, nmWrLoop, forLoop, nmCntBody, nmWrBody, cellSize,
      Stmt.Writes, false_or, or_false]
    omega)
  refine ⟨⟨fun x hx => hf.var x ?_, fun B hB => hA B (by omega)
    (by omega), by rw [hf.live]; rfl, hu, hf.out ?_, (hf.tape ?_).1,
    (hf.tape ?_).2⟩, hf.inp ?_, fun B => ?_⟩
  · beta_reduce at hx
    simp only [namesPassImpl, nmCntLoop, nmWrLoop, forLoop, nmCntBody, nmWrBody, cellSize,
      Stmt.Assigns, false_or, or_false]
    omega
  rotate_left 4
  · by_cases e3 : B = d + 3
    · rw [e3]; exact h3
    · by_cases e4 : B = d + 4
      · rw [e4]; exact h4'
      · rw [hA B e3 e4]
  all_goals simp [namesPassImpl, nmCntLoop, nmWrLoop, forLoop, nmCntBody, nmWrBody, cellSize,
    Stmt.Prints, Stmt.Moves, Stmt.Reads]

end GraphLinear.NamingMachine
