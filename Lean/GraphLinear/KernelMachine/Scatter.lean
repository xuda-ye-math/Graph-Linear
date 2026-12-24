import GraphLinear.Routines.Keeps
import GraphLinear.Structured.ForLoop

/-!
# Scatter loops

Three counting loops that write one array from others, used by the stages of the kernel branch:

* `copyLoop_wp`: `D[i] := S[i]` for `i < N`;
* `scatterLoop_wp`: `D[o + P[i]] := S[i]` for `i < N` (the entries of `S` placed at the positions
  given by `P`, shifted by `o`);
* `invertLoop_wp`: `D[S[i]] := i` for `i < N` (the inverse of the table `S`).

Each is stated for a target function: every entry written equals the target at its index, so the
array becomes the target on the written indices and keeps its old entries elsewhere. The loops
change only their counter, flag and temporary variables and the array `D`.
-/

namespace GraphLinear.KernelMachine.Scatter

open Finset Machine Structured Routines

variable {w : ℕ}

/-- The body of the copy loop. -/
def copyBody (i x S D : ℕ) : Stmt := .seq (.load x S i) (.store D i x)

/-- The body of the scatter loop. -/
def scatterBody (i x p o S P D : ℕ) : Stmt :=
  .seq (.load x S i) <| .seq (.load p P i) <| .seq (.alu .add p p o) (.store D p x)

/-- The body of the inversion loop. -/
def invertBody (i x S D : ℕ) : Stmt := .seq (.load x S i) (.store D x i)

/-- **The copy loop**: the first `N` entries of `D` become those of `S`, in `5 N + 3`
operations. -/
theorem copyLoop_wp {i lim fl one x S D N B : ℕ} {s g : ℕ → ℕ} {σ : HState}
    (hv : [i, lim, fl, one, x].Nodup) (hSD : S ≠ D) (hN : σ.var lim = N) (h1 : σ.var one = 1)
    (hS : σ.arr S = tab N s) (hD : σ.arr D = tab B g) (hNB : N ≤ B) (hw : N + 1 < 2 ^ w) :
    WP w (forLoop i lim fl one (copyBody i x S D)) (fun c τ => c ≤ 5 * N + 3 ∧
      τ.arr D = tab B (fun j => if j < N then s j else g j) ∧
      Keeps (fun y => y = i ∨ y = fl ∨ y = x) (· = D) σ τ ∧ τ.live = σ.live ∧
      τ.used = σ.used) σ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  obtain ⟨⟨h1l, h1f, h1o, h1x⟩, ⟨hlf, hlo, hlx⟩, ⟨hfo, hfx⟩, hox, -⟩ := hv
  have hloop : WP w (forLoop i lim fl one (copyBody i x S D)) (fun c τ => c ≤ 5 * N + 3 ∧
      τ.arr D = tab B (fun j => if j < N then s j else g j)) σ := by
    refine forLoop_wp_const N (fun k ρ => ρ.arr D = tab B (fun j => if j < k then s j else g j)
        ∧ ρ.arr S = tab N s) 2 h1l h1f h1o (Ne.symm hlf) hfo
      (by simp [copyBody, Stmt.Assigns]; omega) (by simp [copyBody, Stmt.Assigns]; omega)
      (by simp [copyBody, Stmt.Assigns]; omega) hN h1 hw
      (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
      ⟨by simpa using hD, hS⟩ (fun k ρ hk ⟨hD', hS'⟩ hi _ _ => ?_)
      (fun c ρ hc ⟨hD', _⟩ _ _ _ _ => ⟨by omega, hD'⟩)
    wp_simp [copyBody, hi, hS', hD', getD_tab _ hk, h1x, hSD, length_tab]
    refine ⟨hk, by omega, le_rfl, ?_⟩
    rw [set_tab]
    refine tab_congr fun j _ => ?_
    by_cases hj : j = k
    · subst hj
      simp
    · rw [Function.update_of_ne hj]
      have : j < k + 1 ↔ j < k := by omega
      simp only [this]
  refine (hloop.frame'.used_frame fun B _ => by
    simp [forLoop, copyBody, Stmt.Pushes]).mono fun c τ ⟨⟨⟨hc, hD'⟩, hf⟩, hu⟩ => ?_
  refine ⟨hc, hD', hf.keeps (fun y hy => ?_) (fun B hB => ?_) (by simp [forLoop, copyBody,
    Stmt.Reads]) (by simp [forLoop, copyBody, Stmt.Prints]) (by simp [forLoop, copyBody,
    Stmt.Moves]), hf.live, hu⟩
  · simp only [forLoop, copyBody, Stmt.Assigns, or_false] at hy
    omega
  · simpa [forLoop, copyBody, Stmt.Writes] using hB

/-- **The scatter loop**: `D[o + P[i]] := S[i]` for `i < N`, in `7 N + 3` operations. For a
target `g'` that equals `S[i]` at every index `o + P[i]`, the array becomes `g'` on these
indices. -/
theorem scatterLoop_wp {i lim fl one x p off S P D N B o : ℕ} {s q g g' : ℕ → ℕ} {σ : HState}
    (hv : [i, lim, fl, one, x, p, off].Nodup) (hSD : S ≠ D) (hPD : P ≠ D)
    (hN : σ.var lim = N) (h1 : σ.var one = 1) (ho : σ.var off = o)
    (hS : σ.arr S = tab N s) (hP : σ.arr P = tab N q) (hD : σ.arr D = tab B g)
    (hq : ∀ k < N, o + q k < B) (hg' : ∀ k < N, g' (o + q k) = s k) (hB : B < 2 ^ w)
    (hw : N + 1 < 2 ^ w) :
    WP w (forLoop i lim fl one (scatterBody i x p off S P D)) (fun c τ => c ≤ 7 * N + 3 ∧
      τ.arr D = tab B (fun j => if j ∈ (range N).image (fun k => o + q k) then g' j else g j) ∧
      Keeps (fun y => y = i ∨ y = fl ∨ y = x ∨ y = p) (· = D) σ τ ∧ τ.live = σ.live ∧
      τ.used = σ.used) σ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  obtain ⟨⟨h1l, h1f, h1o, h1x, h1p, h1v⟩, ⟨hlf, hlo, hlx, hlp, hlv⟩, ⟨hfo, hfx, hfp, hfv⟩,
    ⟨hox, hop, hov⟩, ⟨hxp, hxv⟩, hpv, -⟩ := hv
  have hloop : WP w (forLoop i lim fl one (scatterBody i x p off S P D)) (fun c τ =>
      c ≤ 7 * N + 3 ∧ τ.arr D =
        tab B (fun j => if j ∈ (range N).image (fun k => o + q k) then g' j else g j)) σ := by
    refine forLoop_wp_const N (fun k ρ => ρ.arr D =
        tab B (fun j => if j ∈ (range k).image (fun k => o + q k) then g' j else g j) ∧
        ρ.arr S = tab N s ∧ ρ.arr P = tab N q ∧ ρ.var off = o) 4 h1l h1f h1o (Ne.symm hlf) hfo
      (by simp [scatterBody, Stmt.Assigns]; omega) (by simp [scatterBody, Stmt.Assigns]; omega)
      (by simp [scatterBody, Stmt.Assigns]; omega) hN h1 hw
      (fun k ρ v ⟨a, b, c, d⟩ => ⟨by simpa using a, by simpa using b, by simpa using c,
        by simp [Ne.symm h1v, d]⟩)
      (fun k ρ v ⟨a, b, c, d⟩ => ⟨by simpa using a, by simpa using b, by simpa using c,
        by simp [Ne.symm hfv, d]⟩)
      ⟨by simpa using hD, hS, hP, ho⟩ (fun k ρ hk ⟨hD', hS', hP', ho'⟩ hi _ _ => ?_)
      (fun c ρ hc ⟨hD', _⟩ _ _ _ _ => ⟨by omega, hD'⟩)
    have hqk := hq k hk
    wp_simp [scatterBody, hi, hS', hP', hD', ho', getD_tab _ hk, h1x, h1p, hxp, hpv, hSD, hPD,
      hxv, Ne.symm hxp, Ne.symm hpv, Ne.symm hxv, length_tab]
    refine ⟨hk, hk, by omega, by omega, le_rfl, ?_⟩
    rw [set_tab]
    refine tab_congr fun j _ => ?_
    by_cases hj : j = q k + o
    · have hm : o + q k ∈ (range (k + 1)).image (fun k => o + q k) :=
        mem_image_of_mem _ (mem_range.2 (by omega))
      rw [hj, Nat.add_comm (q k) o]
      simp only [Function.update_self, hm, ↓reduceIte, hg' k hk]
    · rw [Function.update_of_ne hj]
      have : j ∈ (range (k + 1)).image (fun k => o + q k) ↔
          j ∈ (range k).image (fun k => o + q k) := by
        simp only [mem_image, mem_range]
        constructor
        · rintro ⟨m, hm, rfl⟩
          refine ⟨m, ?_, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
          · exact hm
          · exact absurd (Nat.add_comm _ _) hj
        · rintro ⟨m, hm, rfl⟩
          exact ⟨m, by omega, rfl⟩
      simp only [this]
  refine (hloop.frame'.used_frame fun B _ => by
    simp [forLoop, scatterBody, Stmt.Pushes]).mono fun c τ ⟨⟨⟨hc, hD'⟩, hf⟩, hu⟩ => ?_
  refine ⟨hc, hD', hf.keeps (fun y hy => ?_) (fun B hB => ?_) (by simp [forLoop, scatterBody,
    Stmt.Reads]) (by simp [forLoop, scatterBody, Stmt.Prints]) (by simp [forLoop, scatterBody,
    Stmt.Moves]), hf.live, hu⟩
  · simp only [forLoop, scatterBody, Stmt.Assigns, or_false] at hy
    omega
  · simpa [forLoop, scatterBody, Stmt.Writes] using hB

/-- **The inversion loop**: `D[S[i]] := i` for `i < N`, in `5 N + 3` operations. For a target
`h` with `h (S[i]) = i`, the array becomes `h` on the entries of `S`. -/
theorem invertLoop_wp {i lim fl one x S D N B : ℕ} {s g h : ℕ → ℕ} {σ : HState}
    (hv : [i, lim, fl, one, x].Nodup) (hSD : S ≠ D) (hN : σ.var lim = N) (h1 : σ.var one = 1)
    (hS : σ.arr S = tab N s) (hD : σ.arr D = tab B g) (hs : ∀ k < N, s k < B)
    (hh : ∀ k < N, h (s k) = k) (hw : N + 1 < 2 ^ w) :
    WP w (forLoop i lim fl one (invertBody i x S D)) (fun c τ => c ≤ 5 * N + 3 ∧
      τ.arr D = tab B (fun j => if j ∈ (range N).image s then h j else g j) ∧
      Keeps (fun y => y = i ∨ y = fl ∨ y = x) (· = D) σ τ ∧ τ.live = σ.live ∧
      τ.used = σ.used) σ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  obtain ⟨⟨h1l, h1f, h1o, h1x⟩, ⟨hlf, hlo, hlx⟩, ⟨hfo, hfx⟩, hox, -⟩ := hv
  have hloop : WP w (forLoop i lim fl one (invertBody i x S D)) (fun c τ => c ≤ 5 * N + 3 ∧
      τ.arr D = tab B (fun j => if j ∈ (range N).image s then h j else g j)) σ := by
    refine forLoop_wp_const N (fun k ρ => ρ.arr D =
        tab B (fun j => if j ∈ (range k).image s then h j else g j) ∧ ρ.arr S = tab N s) 2
      h1l h1f h1o (Ne.symm hlf) hfo
      (by simp [invertBody, Stmt.Assigns]; omega) (by simp [invertBody, Stmt.Assigns]; omega)
      (by simp [invertBody, Stmt.Assigns]; omega) hN h1 hw
      (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
      ⟨by simpa using hD, hS⟩ (fun k ρ hk ⟨hD', hS'⟩ hi _ _ => ?_)
      (fun c ρ hc ⟨hD', _⟩ _ _ _ _ => ⟨by omega, hD'⟩)
    have hsk := hs k hk
    wp_simp [invertBody, hi, hS', hD', getD_tab _ hk, h1x, hSD, length_tab]
    refine ⟨hk, hsk, le_rfl, ?_⟩
    rw [set_tab]
    refine tab_congr fun j _ => ?_
    by_cases hj : j = s k
    · subst hj
      have hm : s k ∈ (range (k + 1)).image s := mem_image_of_mem _ (mem_range.2 (by omega))
      simp only [Function.update_self, hm, ↓reduceIte, hh k hk]
    · rw [Function.update_of_ne hj]
      have : j ∈ (range (k + 1)).image s ↔ j ∈ (range k).image s := by
        simp only [mem_image, mem_range]
        constructor
        · rintro ⟨m, hm, rfl⟩
          refine ⟨m, ?_, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
          · exact hm
          · exact absurd rfl hj
        · rintro ⟨m, hm, rfl⟩
          exact ⟨m, by omega, rfl⟩
      simp only [this]
  refine (hloop.frame'.used_frame fun B _ => by
    simp [forLoop, invertBody, Stmt.Pushes]).mono fun c τ ⟨⟨⟨hc, hD'⟩, hf⟩, hu⟩ => ?_
  refine ⟨hc, hD', hf.keeps (fun y hy => ?_) (fun B hB => ?_) (by simp [forLoop, invertBody,
    Stmt.Reads]) (by simp [forLoop, invertBody, Stmt.Prints]) (by simp [forLoop, invertBody,
    Stmt.Moves]), hf.live, hu⟩
  · simp only [forLoop, invertBody, Stmt.Assigns, or_false] at hy
    omega
  · simpa [forLoop, invertBody, Stmt.Writes] using hB

end GraphLinear.KernelMachine.Scatter
