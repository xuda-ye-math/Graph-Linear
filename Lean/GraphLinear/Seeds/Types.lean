import GraphLinear.Seeds.Bits
import GraphLinear.Seeds.Region

/-!
# Small mass of a marked type (`seeds lem::type`)

With independent marks of probability `θ` on a half-edge multigraph of minimum degree three, every
marked type of height `h₀ + k` below an arc of a tree region has mass at most
`typeBound k = ½ (4/5)^(2^k)`, once `2^h₀ min(θ, 1 - θ) ≥ 50`; at the centre of a tree ball the
types of height `h₀ + k + 1` have mass at most `typeBound (k + 1)`.

Base: the code fixes the marked level count at depth `h₀`, which is binomial with at least
`2^h₀` trials on a tree region, so the atom bound gives `2/5`. Step: expose everything but two
continuation subtrees; at most two assignments of their codes remain, and the two subtrees are
independent, so `a_(d+1) ≤ 2 a_d²`. The binomial law of the level count and the two recursion
steps are the open steps of `TypeSteps`.
-/

namespace GraphLinear.Seeds

open Finset Real HEGraph

/-- The bound `½ (4/5)^(2^k)` of `seeds lem::type` at height `h₀ + k`. -/
noncomputable def typeBound (k : ℕ) : ℝ := 1 / 2 * (4 / 5) ^ (2 ^ k)

theorem two_mul_typeBound_sq (k : ℕ) : 2 * typeBound k ^ 2 = typeBound (k + 1) := by
  unfold typeBound
  rw [pow_succ 2 k, pow_mul]
  ring

theorem typeBound_nonneg (k : ℕ) : 0 ≤ typeBound k := by
  unfold typeBound
  positivity

theorem typeBound_succ_le (k : ℕ) : typeBound (k + 1) ≤ typeBound k := by
  unfold typeBound
  have h1 : (4 / 5 : ℝ) ^ (2 ^ (k + 1)) ≤ (4 / 5) ^ (2 ^ k) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  linarith

/-- The bound of `seeds lem::type` decreases with the height. -/
theorem typeBound_anti : Antitone typeBound := antitone_nat_of_succ_le typeBound_succ_le

/-- The open steps of `seeds lem::type`. -/
structure TypeSteps : Prop where
  /-- `seeds lem::type`, base step (b): on a tree region the marked level count is binomial,
  with as many trials as there are vertices at depth `d`. Proof: the continuation walks of
  length `d + 1` below `h` have distinct ends (`IsTreeBall.walk_unique`), so the level count is
  the number of `true` bits on the set of these ends (`bernProd_card_filter_eq`). -/
  bernProd_levelCount_eq : ∀ {V H : Type} [Fintype V] [DecidableEq V] [Fintype H]
    [DecidableEq H] (X : HEGraph V H) (θ : ℝ) {d : ℕ} {h : H}, InTreeRegion X h d → ∀ k : ℕ,
      bernProd θ {σ : V → Bool | levelCount X σ d h = k} =
        Atom.binomWeight (levelCount X (fun _ => true) d h) θ k
  /-- `seeds lem::type`, recursion step for arcs: expose all continuation subtrees but two; the
  remaining multiset of two child codes allows at most two assignments, and the two subtrees are
  independent (`bernProd_pair_le` with the two subtrees and the rest; in a tree region the
  subtrees of distinct continuations are disjoint and avoid the head of `h`,
  `disjoint_subtreeVerts_of_ne`, `head_not_mem_subtreeVerts`; codes are local,
  `arcCode_congr`; continuations stay in tree regions, `InTreeRegion.next`), so
  `a_(d+1) ≤ 2 a_d²`. -/
  arcType_step : ∀ {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (X : HEGraph V H), (∀ v, 3 ≤ X.degree v) → ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ 1 → ∀ {d : ℕ} {a : ℝ},
    (∀ k, InTreeRegion X k d → ∀ κ, bernProd θ {σ | X.arcCode σ d k = κ} ≤ a) →
    ∀ {h : H}, InTreeRegion X h (d + 1) → ∀ κ,
      bernProd θ {σ | X.arcCode σ (d + 1) h = κ} ≤ 2 * a ^ 2
  /-- `seeds lem::type`, recursion step for roots: the same at the centre of a tree ball, which
  has at least two arcs (the subtrees of distinct arcs at the centre are disjoint and avoid the
  centre, `disjoint_subtreeVerts_root`, `root_not_mem_subtreeVerts`; the arcs lie in tree
  regions, `InTreeRegion.of_isTreeBall`). -/
  rootType_step : ∀ {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (X : HEGraph V H), (∀ v, 3 ≤ X.degree v) → ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ 1 → ∀ {d : ℕ} {a : ℝ},
    (∀ k, InTreeRegion X k d → ∀ κ, bernProd θ {σ | X.arcCode σ d k = κ} ≤ a) →
    ∀ {v : V}, X.IsTreeBall v (d + 1) → ∀ κ,
      bernProd θ {σ | X.rootCode σ (d + 1) v = κ} ≤ 2 * a ^ 2

namespace TypeSteps

variable (hT : TypeSteps) {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
  (X : HEGraph V H)
include hT

/-- `seeds lem::type`, base case: at height `h₀` every type has mass at most `2/5`, once
`2^h₀ min(θ, 1-θ) ≥ 50`: the type fixes the number of marked vertices at depth `h₀`, which is
binomial with `N ≥ 2^h₀` trials, and `binomial_atom_le` gives `≤ 2/√(Nθ(1-θ)) ≤ 2/5`. -/
theorem arcType_base (hdeg : ∀ v, 3 ≤ X.degree v) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {h₀ : ℕ}
    (hbase : 50 ≤ (2 : ℝ) ^ h₀ * min θ (1 - θ)) {h : H} (hh : InTreeRegion X h h₀) (κ : ℕ) :
    bernProd θ {σ | X.arcCode σ h₀ h = κ} ≤ 2 / 5 := by
  by_cases hne : ∃ σ₀ : V → Bool, X.arcCode σ₀ h₀ h = κ
  · obtain ⟨σ₀, hσ₀⟩ := hne
    set N := levelCount X (fun _ => true) h₀ h with hNdef
    have hsub : {σ | X.arcCode σ h₀ h = κ} ⊆
        {σ | levelCount X σ h₀ h = levelCount X σ₀ h₀ h} := fun σ hσ =>
      levelCount_eq_of_arcCode_eq X (hσ.trans hσ₀.symm)
    have hN : 2 ^ h₀ ≤ N := two_pow_le_levelCount X hdeg h₀ h
    have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
    have hN' : (2 : ℝ) ^ h₀ ≤ N := by exact_mod_cast hN
    have h25 : (25 : ℝ) ≤ N * θ * (1 - θ) := by
      rcases le_total θ (1 - θ) with hθ | hθ
      · rw [min_eq_left hθ] at hbase
        have h50 : 50 ≤ (N : ℝ) * θ := hbase.trans (mul_le_mul_of_nonneg_right hN' h0.le)
        have := mul_le_mul h50 (show (1 : ℝ) / 2 ≤ 1 - θ by linarith) (by norm_num)
          (by positivity)
        linarith
      · rw [min_eq_right hθ] at hbase
        have h50 : 50 ≤ (N : ℝ) * (1 - θ) :=
          hbase.trans (mul_le_mul_of_nonneg_right hN' (by linarith))
        have := mul_le_mul h50 (show (1 : ℝ) / 2 ≤ θ by linarith) (by norm_num) (by positivity)
        nlinarith
    have h5 : (5 : ℝ) ≤ √(N * θ * (1 - θ)) := by
      rw [show (5 : ℝ) = √25 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h25
    calc bernProd θ {σ | X.arcCode σ h₀ h = κ}
        ≤ bernProd θ {σ | levelCount X σ h₀ h = levelCount X σ₀ h₀ h} :=
          bernProd_mono h0.le h1.le hsub
      _ = Atom.binomWeight N θ (levelCount X σ₀ h₀ h) := hT.bernProd_levelCount_eq X θ hh _
      _ ≤ 2 / √(N * θ * (1 - θ)) := Atom.binomial_atom_le N _ h0 h1 hN1
      _ ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
  · push Not at hne
    have : {σ : V → Bool | X.arcCode σ h₀ h = κ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun σ hσ => hne σ hσ
    rw [this, bernProd_empty]
    norm_num

/-- `seeds lem::type` for arcs: at height `h₀ + k` every marked type below an arc of a tree region
has mass at most `½ (4/5)^(2^k)` (iterate `2 a_i ≤ (2 a_(i-1))²` from `2 a_h₀ ≤ 4/5`). -/
theorem arcType (hdeg : ∀ v, 3 ≤ X.degree v) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {h₀ : ℕ}
    (hbase : 50 ≤ (2 : ℝ) ^ h₀ * min θ (1 - θ)) (k : ℕ) {h : H}
    (hh : InTreeRegion X h (h₀ + k)) (κ : ℕ) :
    bernProd θ {σ | X.arcCode σ (h₀ + k) h = κ} ≤ typeBound k := by
  induction k generalizing h κ with
  | zero =>
    refine (hT.arcType_base X hdeg h0 h1 hbase hh κ).trans (le_of_eq ?_)
    norm_num [typeBound]
  | succ k ih =>
    rw [← two_mul_typeBound_sq]
    exact hT.arcType_step X hdeg h0.le h1.le (fun k' hk' κ' => ih hk' κ') hh κ

/-- `seeds lem::type` for roots: at height `h₀ + k + 1` every marked type at the centre of a tree
ball has mass at most `½ (4/5)^(2^(k+1))`. -/
theorem rootType (hdeg : ∀ v, 3 ≤ X.degree v) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {h₀ : ℕ}
    (hbase : 50 ≤ (2 : ℝ) ^ h₀ * min θ (1 - θ)) (k : ℕ) {v : V}
    (hv : X.IsTreeBall v (h₀ + k + 1)) (κ : ℕ) :
    bernProd θ {σ | X.rootCode σ (h₀ + k + 1) v = κ} ≤ typeBound (k + 1) := by
  rw [← two_mul_typeBound_sq]
  exact hT.rootType_step X hdeg h0.le h1.le
    (fun k' hk' κ' => hT.arcType X hdeg h0 h1 hbase k hk' κ') hv κ

end TypeSteps

end GraphLinear.Seeds
