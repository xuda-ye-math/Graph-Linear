import GraphLinear.KernelMachine.BallOne

/-!
# The kernel procedure on the machine: the searches of the balls of all candidates

The loop over the candidates (`ballLoop`): the candidate of index `c` in the list `a + 1011` is
searched with the stamp `c + 1` (`searchOne`), and the bit of its search is stored at its
number in the array of flags `a + 1012`. The stamps of the earlier searches are smaller than
the current stamp, so the array of timestamps never has to be cleared. `ballLoop_wp`: the flags
end as the bits of `treeBall` at the candidates and `0` elsewhere, for at most `K + 6`
operations per candidate when every search costs at most `K`.
-/

namespace GraphLinear.KernelMachine

open Machine Structured Routines

namespace BallSearch

variable {w : ℕ}

/-- One round of the loop over the candidates: the candidate of index `c` (in `t + 1300`) is
searched with the stamp `c + 1` and its bit is stored. -/
def ballRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 1305) (a + 1011) (t + 1300)) <|
  .seq (.alu .add (t + 1306) (t + 1300) (t + 4)) <|
  .seq (searchOne t a) <|
  .store (a + 1012) (t + 1305) (t + 1307)

/-- The loop over the `N` candidates (`N` in `t + 1220`). -/
def ballLoop (t a : ℕ) : Stmt := forLoop (t + 1300) (t + 1220) (t + 1301) (t + 4) (ballRound t a)

/-- The bit of the search at `v`. -/
def ballBit (koff hd op : ℕ → ℕ) (d v : ℕ) : ℕ :=
  if treeBall (outOf koff) hd op v d = true then 1 else 0

theorem ballLoop_wp {t a n A N Δ d K : ℕ} {koff hd op : ℕ → ℕ} {C : List ℕ} {ρ : HState}
    (h1 : ρ.var (t + 4) = 1) (hN : ρ.var (t + 1220) = N) (hdv : ρ.var (t + 1317) = d)
    (hC : ρ.arr (a + 1011) = C) (hCl : C.length = N) (hCv : ∀ v ∈ C, v < n)
    (hK : ρ.arr (a + 1004) = tab (n + 1) koff) (hH : ρ.arr (a + 1006) = tab A hd)
    (hO : ρ.arr (a + 1007) = tab A op) (hF : ρ.arr (a + 1012) = List.replicate n 0)
    (hM : ρ.arr (a + 1100) = List.replicate n 0) (hQ : (ρ.arr (a + 1101)).length = n)
    (hko : ∀ v < n, koff v ≤ koff (v + 1) ∧ koff (v + 1) ≤ A) (hhd : ∀ j < A, hd j < n)
    (hdeg : ∀ v < n, (outOf koff v).length ≤ Δ)
    (hcap : ∀ v ∈ C, (below koff hd op v (d + 1)).length ≤ n)
    (hcost : ∀ v ∈ C, 30 + 8 * Δ +
      ∑ i ∈ Finset.range d, ((lay koff hd op v i).length * (18 + 8 * Δ) + 7) +
        9 * (lay koff hd op v d).length ≤ K)
    (hNn : N ≤ n) (hw : A + n + 1 < 2 ^ w) (hwd : d + 1 < 2 ^ w) :
    WP w (ballLoop t a) (fun c τ => c ≤ N * (K + 6) + 3 ∧
      τ.arr (a + 1012) = tab n (fun v => if v ∈ C then ballBit koff hd op d v else 0) ∧
      (τ.arr (a + 1100)).length = n ∧ (τ.arr (a + 1101)).length = n ∧
      Keeps (win t 1300 1400) (fun B => B = a + 1012 ∨ B = a + 1100 ∨ B = a + 1101) ρ τ) ρ := by
  have hW : ∀ i, 1300 ≤ i ∧ i < 1400 → win t 1300 1400 (t + i) :=
    fun i h => ⟨Nat.add_le_add_left h.1 t, Nat.add_lt_add_left h.2 t⟩
  have hrep : List.replicate n 0 = tab n fun _ => 0 := by simp [tab]
  refine forLoop_wp_const N (fun c ρ' =>
      ρ'.arr (a + 1012) = tab n (fun v => if v ∈ C.take c then ballBit koff hd op d v else 0) ∧
      (∃ M : ℕ → ℕ, ρ'.arr (a + 1100) = tab n M ∧ ∀ v < n, M v ≤ c) ∧
      (ρ'.arr (a + 1101)).length = n ∧ ρ'.var (t + 1317) = d ∧
      Keeps (win t 1300 1400) (fun B => B = a + 1012 ∨ B = a + 1100 ∨ B = a + 1101) ρ ρ')
    (K + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [ballRound, searchOne, layerStep, arcStep, finLoop, finStep, expLoop, forLoop,
      expRound, enq, deq, Stmt.Assigns])
    (by simp [ballRound, searchOne, layerStep, arcStep, finLoop, finStep, expLoop, forLoop,
      expRound, enq, deq, Stmt.Assigns])
    (by simp [ballRound, searchOne, layerStep, arcStep, finLoop, finStep, expLoop, forLoop,
      expRound, enq, deq, Stmt.Assigns])
    hN h1 (by omega)
    (fun c ρ' v ⟨h1, ⟨M, hM, hMc⟩, h3, h4, h5⟩ => ⟨by simpa using h1, ⟨M, by simpa using hM, hMc⟩,
      by simpa using h3, by simpa using h4, h5.setVar (hW 1300 (by decide)) v⟩)
    (fun c ρ' v ⟨h1, ⟨M, hM, hMc⟩, h3, h4, h5⟩ => ⟨by simpa using h1, ⟨M, by simpa using hM, hMc⟩,
      by simpa using h3, by simpa using h4, h5.setVar (hW 1301 (by decide)) v⟩)
    ⟨by rw [hF, hrep]; simp, ⟨fun _ => 0, by rw [hM, hrep], fun _ _ => le_refl 0⟩, hQ, hdv,
      Keeps.refl ρ⟩
    (fun c ρ' hc ⟨hFl, ⟨M, hM', hMc⟩, hQ', hd', K'⟩ hi _ h1' => ?_)
    (fun c ρ' hc ⟨hFl, ⟨M, hM', _⟩, hQ', _, K'⟩ _ _ _ _ => ⟨by omega,
      by rw [hFl, List.take_of_length_le (by omega)], by rw [hM']; simp, hQ', K'⟩)
  have hcC : c < C.length := by omega
  have hxC : C[c] ∈ C := List.getElem_mem hcC
  have hx : C[c] < n := hCv _ hxC
  have hC' : ρ'.arr (a + 1011) = C := (K'.arr _ (by simp)).trans hC
  have hK' : ρ'.arr (a + 1004) = tab (n + 1) koff := (K'.arr _ (by simp)).trans hK
  have hH' : ρ'.arr (a + 1006) = tab A hd := (K'.arr _ (by simp)).trans hH
  have hO' : ρ'.arr (a + 1007) = tab A op := (K'.arr _ (by simp)).trans hO
  rw [ballRound]
  wp_simp [hC', hi, h1', List.getElem?_eq_getElem hcC]
  refine ⟨hcC, by omega, ?_⟩
  set ρ₁ := (ρ'.setVar (t + 1305) C[c]).setVar (t + 1306) (c + 1) with hρ₁
  refine ((searchOne_wp (x := C[c]) (koff := koff) (hd := hd) (op := op) (M0 := M) (Δ := Δ)
    (s := c + 1) (A := A) (n := n) hx (by simp [hρ₁, h1']) (by simp [hρ₁]) (by simp [hρ₁])
    (by simp [hρ₁, hd']) (by simpa [hρ₁] using hK') (by simpa [hρ₁] using hH')
    (by simpa [hρ₁] using hO') (by simpa [hρ₁] using hM') (by simpa [hρ₁] using hQ') hko hhd
    hdeg (fun v hv => by have := hMc v hv; omega) (hcap _ hxC) hw (by omega)
    hwd).frame').mono fun c₁ τ ⟨⟨hc₁, hok, hMτ, hQτ, Kτ⟩, Fτ⟩ => ?_
  have hτx : τ.var (t + 1305) = C[c] := by rw [Kτ.var _ (by simp [win])]; simp [hρ₁]
  have hτF : τ.arr (a + 1012) = tab n (fun v => if v ∈ C.take c then ballBit koff hd op d v
      else 0) := by
    rw [Kτ.arr _ (by simp)]
    simpa [hρ₁] using hFl
  rw [hτx, hτF, length_tab]
  refine ⟨hx, ?_, ?_, ⟨fun v => if v ∈ stamped koff hd op C[c] d then c + 1 else M v, hMτ,
    fun v hv => ?_⟩, hQτ, ?_, ?_⟩
  · have := hcost _ hxC
    omega
  · rw [set_tab]
    refine tab_congr fun v _ => ?_
    have htk : v ∈ C.take (c + 1) ↔ v ∈ C.take c ∨ v = C[c] := by
      rw [List.take_succ_eq_append_getElem hcC, List.mem_append, List.mem_singleton]
    by_cases hv : v = C[c]
    · subst hv
      simp [hok, ballBit, htk]
    · simp only [Function.update_apply, hv, ↓reduceIte, htk, or_false]
  · have := hMc v hv
    dsimp only
    split_ifs <;> omega
  · rw [Fτ.var _ (by simp [searchOne, layerStep, arcStep, finLoop, finStep,
      expLoop, forLoop, expRound, enq, deq, Stmt.Assigns])]
    simp [hρ₁, hd']
  · have K₁ : Keeps (win t 1300 1400) (fun B => B = a + 1012 ∨ B = a + 1100 ∨ B = a + 1101)
        ρ' ρ₁ := by
      rw [hρ₁]
      exact ((Keeps.refl ρ').setVar (hW 1305 (by decide)) _).setVar (hW 1306 (by decide)) _
    have K₂ : Keeps (win t 1300 1400) (fun B => B = a + 1012 ∨ B = a + 1100 ∨ B = a + 1101)
        ρ₁ τ := Kτ.mono (fun y hy => ⟨by have := hy.1; omega, by have := hy.2; omega⟩)
          fun B hB => hB.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h)
    exact (K'.trans (K₁.trans K₂)).setArr (Or.inl rfl) _

end BallSearch

end GraphLinear.KernelMachine
