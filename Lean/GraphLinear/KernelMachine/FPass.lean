import GraphLinear.Routines.Keeps
import GraphLinear.Structured.ForLoop
import GraphLinear.Structured.Runs

/-!
# Three elementwise passes over arrays

Counting loops (`forLoop`) that write one array entry per round, with the variables
`t, …, t + 3` as their window; the number `N` of rounds is read from the variable `nv` and the
constant one from `one`.

* `FPass.fill`: `D[i] := y` for every `i < N`;
* `FPass.sel`: `D[i] := S[i]` when `C[i] ≠ 0` and `D[i] := y` otherwise;
* `FPass.gather`: `D[i] := S[E[i]]`;
* `FPass.copy`: `D[i] := S[i]`.

Each pass changes only its window and the array `D`, keeps the live arrays and the used cells,
and costs at most `4 N + 3`, `7 N + 3`, `6 N + 3` and `5 N + 3` operations.
-/

namespace GraphLinear.KernelMachine.FPass

open Structured Routines

variable {w : ℕ}

/-- A table of length `n` read at `i < n` gives the entry `f i`. -/
theorem getD_tab' {n i : ℕ} (f : ℕ → ℕ) (hi : i < n) : (tab n f)[i]?.getD 0 = f i :=
  getD_tab f hi

/-- The update of a partial table at the next index. -/
theorem update_tab_step {k : ℕ} (g d : ℕ → ℕ) :
    Function.update (fun i => if i < k then g i else d i) k (g k) =
      fun i => if i < k + 1 then g i else d i := by
  funext i
  rw [Function.update_apply]
  by_cases h : i = k
  · subst h; simp
  · simp only [h, ↓reduceIte]
    split_ifs <;> first | rfl | omega

/-! ### Filling -/

/-- `D[i] := y` for every `i < N` (`N` in the variable `nv`). -/
def fill (t nv one D y : ℕ) : Stmt := forLoop t nv (t + 1) one (.store D t y)

theorem fill_wp {t nv one D y N : ℕ} {σ : HState} (hn : σ.var nv = N) (h1 : σ.var one = 1)
    (hD : (σ.arr D).length = N) (hw : N + 1 < 2 ^ w) (hnv : nv ≠ t ∧ nv ≠ t + 1)
    (hone : one ≠ t ∧ one ≠ t + 1) (hy : y ≠ t ∧ y ≠ t + 1) :
    WP w (fill t nv one D y) (fun c τ => c ≤ 4 * N + 3 ∧ τ.arr D = tab N (fun _ => σ.var y) ∧
      Keeps (win t 0 4) (· = D) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set Y := σ.var y with hY
  refine (((?_ : WP w (fill t nv one D y) (fun c τ => c ≤ 4 * N + 3 ∧
    τ.arr D = tab N (fun _ => Y)) σ).frame').used_frame
    fun B _ => by simp [fill, forLoop, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hτ⟩, hf⟩, hu⟩ => ⟨hc, hτ, hf.keeps (fun x h => by
        simp [fill, forLoop, Stmt.Assigns] at h
        simp only [win]; omega)
      (fun B h => by simpa [fill, forLoop, Stmt.Writes] using h)
      (by simp [fill, forLoop, Stmt.Reads]) (by simp [fill, forLoop, Stmt.Prints])
      (by simp [fill, forLoop, Stmt.Moves]), hf.live, hu⟩
  refine forLoop_wp_const N (fun k ρ => ρ.var y = Y ∧
      ρ.arr D = tab N (fun i => if i < k then Y else (σ.arr D)[i]?.getD 0)) 1
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) hn h1 hw
    (fun k ρ v h => by simpa [hy.1] using h)
    (fun k ρ v h => by simpa [hy.2] using h) ⟨rfl, ?_⟩
    (fun k ρ hk ⟨hy', hP⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨_, hP⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab hD
  · wp_simp [hi, hP, hy']
    refine ⟨by simpa using hk, by omega, ?_⟩
    rw [set_tab, ← update_tab_step (fun _ => Y)]
  · rw [hP]
    exact tab_congr fun i hi => by simp [hi]

/-! ### Selecting -/

/-- `D[i] := S[i]` when `C[i] ≠ 0` and `D[i] := y` otherwise, for every `i < N`. -/
def sel (t nv one C S D y : ℕ) : Stmt :=
  forLoop t nv (t + 1) one <| .seq (.load (t + 2) C t) <|
    .ite (t + 2) (.seq (.load (t + 3) S t) (.store D t (t + 3))) (.store D t y)

theorem sel_wp {t nv one C S D y N : ℕ} {c s : ℕ → ℕ} {σ : HState} (hn : σ.var nv = N)
    (h1 : σ.var one = 1) (hC : σ.arr C = tab N c) (hS : σ.arr S = tab N s)
    (hD : (σ.arr D).length = N) (hDC : D ≠ C) (hDS : D ≠ S) (hw : N + 1 < 2 ^ w)
    (hnv : nv ≠ t ∧ nv ≠ t + 1 ∧ nv ≠ t + 2 ∧ nv ≠ t + 3)
    (hone : one ≠ t ∧ one ≠ t + 1 ∧ one ≠ t + 2 ∧ one ≠ t + 3)
    (hy : y ≠ t ∧ y ≠ t + 1 ∧ y ≠ t + 2 ∧ y ≠ t + 3) :
    WP w (sel t nv one C S D y) (fun k τ => k ≤ 7 * N + 3 ∧
      τ.arr D = tab N (fun i => if c i = 0 then σ.var y else s i) ∧
      Keeps (win t 0 4) (· = D) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set Y := σ.var y with hY
  refine (((?_ : WP w (sel t nv one C S D y) (fun k τ => k ≤ 7 * N + 3 ∧
    τ.arr D = tab N (fun i => if c i = 0 then Y else s i)) σ).frame').used_frame
    fun B _ => by simp [sel, forLoop, Stmt.Pushes]).mono
    fun k τ ⟨⟨⟨hc, hτ⟩, hf⟩, hu⟩ => ⟨hc, hτ, hf.keeps (fun x h => by
        simp only [sel, forLoop, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by
        simp only [sel, forLoop, Stmt.Writes, false_or, or_false, or_self] at h
        exact h)
      (by simp [sel, forLoop, Stmt.Reads]) (by simp [sel, forLoop, Stmt.Prints])
      (by simp [sel, forLoop, Stmt.Moves]), hf.live, hu⟩
  refine forLoop_wp_const N (fun k ρ => ρ.var y = Y ∧ ρ.arr C = tab N c ∧ ρ.arr S = tab N s ∧
      ρ.arr D = tab N (fun i => if i < k then (if c i = 0 then Y else s i)
        else (σ.arr D)[i]?.getD 0)) 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega) (by simp [Stmt.Assigns]; omega)
    hn h1 hw
    (fun k ρ v h => by simpa [hy.1] using h)
    (fun k ρ v h => by simpa [hy.2.1] using h) ⟨rfl, hC, hS, ?_⟩
    (fun k ρ hk ⟨hy', hC', hS', hP⟩ hi _ _ => ?_)
    (fun k ρ hc ⟨_, _, _, hP⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab hD
  · have e2 : y ≠ t + 2 := hy.2.2.1
    have e3 : y ≠ t + 3 := hy.2.2.2
    wp_simp [hi, hP, hy', hC', hS', hDC, hDS, Ne.symm hDC, Ne.symm hDS, getD_tab _ hk, e2, e3]
    refine ⟨by simpa using hk, ?_⟩
    by_cases hck : c k = 0
    · simp only [hck, ↓reduceIte]
      refine ⟨by simpa using hk, by omega, ?_⟩
      rw [set_tab, ← update_tab_step (fun i => if c i = 0 then Y else s i)]
      simp [hck]
    · simp only [hck, ↓reduceIte]
      refine ⟨by simpa using hk, by simpa using hk, by omega, ?_⟩
      rw [set_tab, ← update_tab_step (fun i => if c i = 0 then Y else s i)]
      simp [hck]
  · rw [hP]
    exact tab_congr fun i hi => by simp [hi]

/-! ### Gathering -/

/-- `D[i] := S[E[i]]` for every `i < N`. -/
def gather (t nv one E S D : ℕ) : Stmt :=
  forLoop t nv (t + 1) one <| .seq (.load (t + 2) E t) <| .seq (.load (t + 3) S (t + 2))
    (.store D t (t + 3))

theorem gather_wp {t nv one E S D N : ℕ} {l : List ℕ} {σ : HState} (hn : σ.var nv = N)
    (h1 : σ.var one = 1) (hE : σ.arr E = l) (hl : l.length = N)
    (hES : ∀ u ∈ l, u < (σ.arr S).length) (hD : (σ.arr D).length = N) (hDE : D ≠ E)
    (hDS : D ≠ S) (hw : N + 1 < 2 ^ w)
    (hnv : nv ≠ t ∧ nv ≠ t + 1 ∧ nv ≠ t + 2 ∧ nv ≠ t + 3)
    (hone : one ≠ t ∧ one ≠ t + 1 ∧ one ≠ t + 2 ∧ one ≠ t + 3) :
    WP w (gather t nv one E S D) (fun k τ => k ≤ 6 * N + 3 ∧
      τ.arr D = l.map (fun u => (σ.arr S)[u]?.getD 0) ∧
      Keeps (win t 0 4) (· = D) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set SS := σ.arr S with hSS
  refine (((?_ : WP w (gather t nv one E S D) (fun k τ => k ≤ 6 * N + 3 ∧
    τ.arr D = l.map (fun u => SS[u]?.getD 0)) σ).frame').used_frame
    fun B _ => by simp [gather, forLoop, Stmt.Pushes]).mono
    fun k τ ⟨⟨⟨hc, hτ⟩, hf⟩, hu⟩ => ⟨hc, hτ, hf.keeps (fun x h => by
        simp only [gather, forLoop, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by simpa [gather, forLoop, Stmt.Writes] using h)
      (by simp [gather, forLoop, Stmt.Reads]) (by simp [gather, forLoop, Stmt.Prints])
      (by simp [gather, forLoop, Stmt.Moves]), hf.live, hu⟩
  refine forLoop_wp_const N (fun k ρ => ρ.arr E = l ∧ ρ.arr S = SS ∧
      ρ.arr D = tab N (fun i => if i < k then SS[l[i]?.getD 0]?.getD 0
        else (σ.arr D)[i]?.getD 0)) 3
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega) (by simp [Stmt.Assigns]; omega)
    hn h1 hw (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨hE, rfl, ?_⟩ (fun k ρ hk ⟨hE', hS', hP⟩ hi _ _ => ?_)
    (fun k ρ hc ⟨_, _, hP⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab hD
  · have hk' : k < l.length := by omega
    have hu : l[k]?.getD 0 < SS.length := hES _ (by
      rw [List.getElem?_eq_getElem hk', Option.getD_some]; exact List.getElem_mem _)
    wp_simp [hi, hP, hE', hS', hDE, hDS, Ne.symm hDE, Ne.symm hDS]
    refine ⟨hk', hu, by simpa using hk, by omega, ?_⟩
    rw [set_tab, ← update_tab_step (fun i => SS[l[i]?.getD 0]?.getD 0)]
  · rw [hP]
    refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
    simp only [length_tab] at h₁
    simp [tab, h₁, List.getElem?_eq_getElem (show i < l.length by omega)]

/-! ### Copying -/

/-- `D[i] := S[i]` for every `i < N`. -/
def copy (t nv one S D : ℕ) : Stmt :=
  forLoop t nv (t + 1) one <| .seq (.load (t + 2) S t) (.store D t (t + 2))

theorem copy_wp {t nv one S D N : ℕ} {s : ℕ → ℕ} {σ : HState} (hn : σ.var nv = N)
    (h1 : σ.var one = 1) (hS : σ.arr S = tab N s) (hD : (σ.arr D).length = N) (hDS : D ≠ S)
    (hw : N + 1 < 2 ^ w) (hnv : nv ≠ t ∧ nv ≠ t + 1 ∧ nv ≠ t + 2)
    (hone : one ≠ t ∧ one ≠ t + 1 ∧ one ≠ t + 2) :
    WP w (copy t nv one S D) (fun k τ => k ≤ 5 * N + 3 ∧ τ.arr D = tab N s ∧
      Keeps (win t 0 4) (· = D) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine (((?_ : WP w (copy t nv one S D) (fun k τ => k ≤ 5 * N + 3 ∧
    τ.arr D = tab N s) σ).frame').used_frame
    fun B _ => by simp [copy, forLoop, Stmt.Pushes]).mono
    fun k τ ⟨⟨⟨hc, hτ⟩, hf⟩, hu⟩ => ⟨hc, hτ, hf.keeps (fun x h => by
        simp only [copy, forLoop, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by simpa [copy, forLoop, Stmt.Writes] using h)
      (by simp [copy, forLoop, Stmt.Reads]) (by simp [copy, forLoop, Stmt.Prints])
      (by simp [copy, forLoop, Stmt.Moves]), hf.live, hu⟩
  refine forLoop_wp_const N (fun k ρ => ρ.arr S = tab N s ∧
      ρ.arr D = tab N (fun i => if i < k then s i else (σ.arr D)[i]?.getD 0)) 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega) (by simp [Stmt.Assigns]; omega)
    hn h1 hw (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨hS, ?_⟩ (fun k ρ hk ⟨hS', hP⟩ hi _ _ => ?_)
    (fun k ρ hc ⟨_, hP⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab hD
  · wp_simp [hi, hP, hS', hDS, Ne.symm hDS, getD_tab _ hk]
    refine ⟨by simpa using hk, by simpa using hk, by omega, ?_⟩
    rw [set_tab, ← update_tab_step s]
  · rw [hP]
    exact tab_congr fun i hi => by simp [hi]

end GraphLinear.KernelMachine.FPass
