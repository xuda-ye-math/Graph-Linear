import GraphLinear.Structured.ForLoop
import GraphLinear.Routines.Keeps

/-!
# Prefix copies and the positions of the names

Two loops of the preparation of the phases:

* `copyPre i lim f one x src dst`: `dst[j] := src[j]` for `j < N` (`N` in the variable `lim`),
  into an array at least `N` long whose other cells are kept (`copyPre_wp`, at most `5 N + 3`
  operations); the data of the capacity arrays are their prefixes;
* `namesPass v d`: `π[N[k]] := k` for the `nn` names `N` (the array `d + 3`, `nn` in `v + 6`)
  into the labelling `d + 9` (`namesPass_wp`, at most `5 nn + 3` operations).
-/

namespace GraphLinear.PhasesMachine

open Structured Routines

variable {w : ℕ}

/-- `dst[j] := src[j]` for `j < N` (`N` in the variable `lim`, the constant `1` in `one`). -/
def copyPre (i lim f one x src dst : ℕ) : Stmt :=
  forLoop i lim f one (.seq (.load x src i) (.store dst i x))

/-- **A prefix copy.** -/
theorem copyPre_wp {i lim f one x src dst N : ℕ} {σ : HState} (hil : i ≠ lim) (hif : i ≠ f)
    (hio : i ≠ one) (hfl : f ≠ lim) (hfo : f ≠ one) (hxi : x ≠ i) (hxl : x ≠ lim)
    (hxo : x ≠ one) (hN : σ.var lim = N) (h1 : σ.var one = 1)
    (hs : N ≤ (σ.arr src).length) (hd : N ≤ (σ.arr dst).length) (hne : src ≠ dst)
    (hw : N + 1 < 2 ^ w) :
    WP w (copyPre i lim f one x src dst) (fun c τ => c ≤ 5 * N + 3 ∧
      τ.arr dst = tab (σ.arr dst).length
        (fun j => if j < N then (σ.arr src)[j]?.getD 0 else (σ.arr dst)[j]?.getD 0) ∧
      Keeps (fun y => y = i ∨ y = f ∨ y = x) (· = dst) σ τ ∧ τ.live = σ.live ∧
      τ.used = σ.used) σ := by
  refine (((?_ : WP w (copyPre i lim f one x src dst) (fun c τ => c ≤ 5 * N + 3 ∧
      τ.arr dst = tab (σ.arr dst).length
        (fun j => if j < N then (σ.arr src)[j]?.getD 0 else (σ.arr dst)[j]?.getD 0)) σ).frame'
      ).used_frame fun B _ => by simp [copyPre, forLoop, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hτ⟩, hf⟩, hu⟩ =>
    ⟨hc, hτ, hf.keeps (fun y h => by
        simp only [copyPre, forLoop, Stmt.Assigns, or_false] at h; omega)
      (fun B h => by simpa [copyPre, forLoop, Stmt.Writes] using h)
      (by simp [copyPre, forLoop, Stmt.Reads]) (by simp [copyPre, forLoop, Stmt.Prints])
      (by simp [copyPre, forLoop, Stmt.Moves]), hf.live, hu⟩
  refine forLoop_wp_const N (fun k ρ => ρ.arr src = σ.arr src ∧
      ρ.arr dst = tab (σ.arr dst).length (fun j => if j < k then (σ.arr src)[j]?.getD 0
        else (σ.arr dst)[j]?.getD 0)) 2
    hil hif hio hfl hfo (by simp [Stmt.Assigns]; omega) (by simp [Stmt.Assigns]; omega)
    (by simp [Stmt.Assigns]; omega) hN h1 hw (fun k ρ v h => by simpa using h)
    (fun k ρ v h => by simpa using h) ⟨rfl, ?_⟩ (fun k ρ hk ⟨hS, hD⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨_, hD⟩ _ _ _ _ => ⟨by omega, hD⟩)
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab rfl
  · wp_simp [copyPre, hi, hS, hD, hne, hxi.symm]
    refine ⟨by omega, by simp; omega, by omega, ?_⟩
    rw [set_tab]
    refine tab_congr fun j _ => ?_
    rw [Function.update_apply]
    split_ifs <;> first | rfl | omega | (subst_vars; rfl)

/-- `π[N[k]] := k` for the `nn` names (`nn` in `v + 6`, the names in `d + 3`, the constant `1`
in `v + 1201`), into the labelling `d + 9`. -/
def namesPass (v d : ℕ) : Stmt :=
  forLoop (v + 1260) (v + 6) (v + 1261) (v + 1201)
    (.seq (.load (v + 1262) (d + 3) (v + 1260)) (.store (d + 9) (v + 1262) (v + 1260)))

/-- **The positions of the names in the labelling.** -/
theorem namesPass_wp {v d n : ℕ} {N : List ℕ} {σ : HState} (hN : N.Nodup)
    (hlt : ∀ y ∈ N, y < n) (hnn : σ.var (v + 6) = N.length) (h1 : σ.var (v + 1201) = 1)
    (h3 : (σ.arr (d + 3)).take N.length = N) (h9 : (σ.arr (d + 9)).length = n)
    (hw : N.length + 1 < 2 ^ w) :
    WP w (namesPass v d) (fun c τ => c ≤ 5 * N.length + 3 ∧
      (∀ k (hk : k < N.length), (τ.arr (d + 9))[N[k]]? = some k) ∧
      (τ.arr (d + 9)).length = n ∧
      Keeps (fun y => y = v + 1260 ∨ y = v + 1261 ∨ y = v + 1262) (· = d + 9) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  have hget : ∀ k (hk : k < N.length), (σ.arr (d + 3))[k]?.getD 0 = N[k] := fun k hk => by
    have : (σ.arr (d + 3))[k]? = N[k]? := by rw [← h3, List.getElem?_take_of_lt hk]
    rw [this, List.getElem?_eq_getElem hk]
    rfl
  have hlen3 : N.length ≤ (σ.arr (d + 3)).length := by
    have := congrArg List.length h3
    rw [List.length_take] at this
    omega
  refine (((?_ : WP w (namesPass v d) (fun c τ => c ≤ 5 * N.length + 3 ∧
      (∀ k (hk : k < N.length), (τ.arr (d + 9))[N[k]]? = some k) ∧
      (τ.arr (d + 9)).length = n) σ).frame').used_frame
      fun B _ => by simp [namesPass, forLoop, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hτ, hl⟩, hf⟩, hu⟩ =>
    ⟨hc, hτ, hl, hf.keeps (fun y h => by
        simp only [namesPass, forLoop, Stmt.Assigns, or_false] at h; omega)
      (fun B h => by simpa [namesPass, forLoop, Stmt.Writes] using h)
      (by simp [namesPass, forLoop, Stmt.Reads]) (by simp [namesPass, forLoop, Stmt.Prints])
      (by simp [namesPass, forLoop, Stmt.Moves]), hf.live, hu⟩
  refine forLoop_wp_const N.length (fun k ρ => ρ.arr (d + 3) = σ.arr (d + 3) ∧
      (ρ.arr (d + 9)).length = n ∧ ∀ j (hj : j < k) (hjN : j < N.length),
        (ρ.arr (d + 9))[N[j]]? = some j) 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) hnn h1 hw
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨rfl, h9, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    (fun k ρ hk ⟨h3', h9', hP⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨_, h9', hP⟩ _ _ _ _ => ⟨by omega, fun k hk => hP k hk hk, h9'⟩)
  have hNk : N[k] < n := hlt _ (List.getElem_mem hk)
  wp_simp [namesPass, hi, h3', hget k hk]
  refine ⟨by omega, by rw [h9']; exact hNk, le_rfl, by simp [h9'], fun j hj hjN => ?_⟩
  by_cases hjk : j = k
  · subst hjk
    rw [List.getElem?_set_self (by rw [h9']; exact hNk)]
  · have hne : N[k] ≠ N[j] := fun e => hjk ((hN.getElem_inj_iff).1 e.symm)
    rw [List.getElem?_set_ne hne]
    exact hP j (by omega) hjN

end GraphLinear.PhasesMachine
