import GraphLinear.BlocksMachine.SymCore

/-!
# The symmetrization on the word RAM

`symStage v e nI S D Q OFF' ADJ' hO` (refinement def::thin, def::cut step 3) sets the constants
and the count `N` of the pair form `(nI, S, D)`, allocates two arrays `e`, `e + 1` of `2 N`
zeros and runs `symCore`: the pairs of `symPairs c P`, their radix sort by (row, column) and the
rows form of `symBy c U` with its number of ones. It meets the contract `SymSpec`
(`symStage_spec`): at most `114 N + 20 u + 50 ≤ 300 (u + N + 1)` operations, allocations and
zero-fillings included, and the peak `10 N + 2 u ≤ 16 (u + N + 1)` of free cells.
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured Routines

/-- The set-up: the constant one in `v + 41`, zero in `v + 47`, `N` (from `nI`) in `v + 48`,
`2 N` in `v + 49` and the count zero in `v + 50`. -/
def symPre (v nI : ℕ) : Stmt :=
  .seq (.const (v + 41) 1) <| .seq (.const (v + 47) 0) <|
  .seq (.alu .add (v + 48) nI (v + 47)) <| .seq (.alu .add (v + 49) (v + 48) (v + 48))
    (.const (v + 50) 0)

/-- **The symmetrization** (`SymSpec`): the set-up, two scopes of `2 N` cells and `symCore`.
Variables `v + 40, …, v + 65` and `hO`, scratch arrays `e, …, e + 6`. -/
def symStage (v e nI S D Q OFF' ADJ' hO : ℕ) : Stmt :=
  .seq (symPre v nI) <| .scope e (v + 49) <| .scope (e + 1) (v + 49) <|
    symCore v e S D Q OFF' ADJ' hO

theorem symPre_wp {w v nI N : ℕ} {σ : HState} (hN : σ.var nI = N) (hnI : ¬ win v 40 200 nI)
    (hw : 2 * N + 1 < 2 ^ w) :
    WP w (symPre v nI) (fun k τ => k = 5 ∧ τ.var (v + 41) = 1 ∧ τ.var (v + 47) = 0 ∧
      τ.var (v + 48) = N ∧ τ.var (v + 49) = 2 * N ∧ τ.var (v + 50) = 0 ∧
      Fr (win v 40 200) (fun _ => False) σ τ) σ := by
  have h1 : nI ≠ v + 41 := fun h => hnI (by rw [h]; simp only [win]; omega)
  have h2 : nI ≠ v + 47 := fun h => hnI (by rw [h]; simp only [win]; omega)
  have fs : ∀ (τ : HState) x y, v + 40 ≤ x → x < v + 200 →
      Fr (win v 40 200) (fun _ => False) τ (τ.setVar x y) := fun τ x y a b => Fr.setVar τ ⟨a, b⟩ y
  unfold symPre
  wp_simp [h1, h2, hN]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  exact (((fs _ _ _ (by omega) (by omega)).trans (fs _ _ _ (by omega) (by omega))).trans
    ((fs _ _ _ (by omega) (by omega)).trans (fs _ _ _ (by omega) (by omega)))).trans
    (fs _ _ _ (by omega) (by omega))

/-- **The symmetrization meets its contract** (refinement def::thin, def::cut step 3, lem::thin:
"choosing directions at most doubles the weight"). -/
theorem symStage_spec : SymSpec symStage := by
  intro w v e nI S D Q OFF' ADJ' hO u U c σ hu hP hQ hc hOFF hADJ hOA hOFFn hADJn hout hOv hOw
    hIw hdead hcap
  obtain ⟨P, hPU, hNP, hS, hD⟩ := hP
  have hN : P.length = onesOn U univ := hPU.length_eq
  have hout' := hout
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout'
  obtain ⟨oS, oD, oQ, oO, oA⟩ := hout'
  have d0 := hdead 0 (by omega)
  have d1 := hdead 1 (by omega)
  simp only [Nat.add_zero] at d0
  unfold symStage
  rw [wp_seq]
  refine (symPre_wp (N := P.length) hNP hIw (by omega)).mono
    fun k₀ σ₁ ⟨hk₀, h41, h47, h48, h49, h50, f1⟩ => ?_
  have e1 : ∀ X, σ₁.arr X = σ.arr X := fun X => f1.arr X id
  have l1 : σ₁.live = σ.live := f1.live
  have u1 : σ₁.used = σ.used := f1.used
  have v1 : σ₁.var v = u := by rw [f1.var v (by simp only [win]; omega), hu]
  refine (wp_scope_fr (N := 2 * P.length) (W := fun x => x = hO ∨ win v 40 200 x)
    (B := fun X => X = OFF' ∨ X = ADJ' ∨ e ≤ X ∧ X < e + 64)
    (Q := fun k τ => k₀ + k ≤ 300 * (u + onesOn U univ + 1) ∧
      RowsAt (symBy c U) OFF' ADJ' τ ∧ τ.var hO = onesOn (symBy c U) univ)
    (by rw [l1]; exact d0.1) (by rw [e1]; exact d0.2) h49 (by rw [u1]; omega) ?_).mono
    fun k τ ⟨⟨hk, hR, hv⟩, hf⟩ =>
      ⟨hk, hR, hv, (f1.mono (fun x h => Or.inr h) fun _ h => h.elim).trans hf⟩
  have hl2 : e + 1 ∉ (σ₁.alloc e (2 * P.length)).live := by
    simp only [HState.alloc_live, List.mem_cons, not_or, l1]
    exact ⟨by omega, d1.1⟩
  refine (wp_scope_fr (N := 2 * P.length) (W := fun x => x = hO ∨ win v 40 200 x)
    (B := fun X => X = OFF' ∨ X = ADJ' ∨ e ≤ X ∧ X < e + 64)
    (Q := fun k τ => k₀ + (k + 2 * P.length + 1) ≤ 300 * (u + onesOn U univ + 1) ∧
      RowsAt (symBy c U) OFF' ADJ' (τ.free e) ∧ (τ.free e).var hO = onesOn (symBy c U) univ)
    hl2 (by simp [e1, d1.2]) (by simp [h49])
    (by rw [HState.used_alloc _ (by rw [l1]; exact d0.1), u1]; omega) ?_).mono
    fun k τ h => h
  have a3 : ∀ X, X ≠ e → X ≠ e + 1 →
      ((σ₁.alloc e (2 * P.length)).alloc (e + 1) (2 * P.length)).arr X = σ.arr X :=
    fun X h1 h2 => by simp [h1, h2, e1]
  have hu3 : ((σ₁.alloc e (2 * P.length)).alloc (e + 1) (2 * P.length)).used =
      σ.used + 4 * P.length := by
    rw [HState.used_alloc _ hl2, HState.used_alloc _ (by rw [l1]; exact d0.1), u1]
    omega
  refine (symCore_wp (w := w) (U := U) (c := c) (P := P) hPU (by simp [v1]) (by simp [h41])
    (by simp [h48]) (by simp [h50]) (by rw [a3 _ (by omega) (by omega)]; exact hS)
    (by rw [a3 _ (by omega) (by omega)]; exact hD)
    (ColAt.of_eq hQ (a3 _ (by omega) (by omega))) (by simp) (by simp)
    (by rw [a3 _ (by omega) (by omega)]; exact hOFF)
    (by rw [a3 _ (by omega) (by omega), hN]; exact hADJ) hOA hout hOv hOw ?_
    (by rw [hu3]; omega) (by omega)).mono fun k τ ⟨hk, hR, hv, hf⟩ => ⟨⟨?_, ?_, ?_⟩, hf⟩
  · intro i h1 h2
    refine ⟨?_, by rw [a3 _ (by omega) (by omega)]; exact (hdead i (by omega)).2⟩
    simp only [HState.alloc_live, List.mem_cons, not_or, l1]
    exact ⟨by omega, by omega, (hdead i (by omega)).1⟩
  · rw [← hN]
    omega
  · exact RowsAt.of_eq hR (by simp [show OFF' ≠ e by omega, show OFF' ≠ e + 1 by omega])
      (by simp [show ADJ' ≠ e by omega, show ADJ' ≠ e + 1 by omega])
  · simpa using hv

end GraphLinear.BlocksMachine
