import GraphLinear.Structured.Logic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Loops and specifications

Rules for `while` loops in the weakest-precondition calculus of `GraphLinear.Structured.Logic`:

* `wp_loop`: an invariant `I k σ` that also records the cost `k` spent so far, and a variant
  that decreases in every round; the most general rule;
* `wp_loop_count`: a loop of exactly `N` rounds, round `i` costing exactly `b i`, with an
  invariant indexed by the number of rounds done; the loop costs `∑ (b i + 1) + 1`;
* `wp_loop_count_le`: the same with `b i` an upper bound on the cost of round `i`;
* `wp_loop_potential`: amortized bounds by a potential.

Specifications of procedures (`Spec`) are pairs of a precondition and a postcondition relating
the initial state, the cost and the final state; `Spec.call` uses a specification inside a
weakest precondition and `Spec.seq` composes specifications.
-/

namespace GraphLinear.Structured

variable {w : ℕ} {Q : ℕ → HState → Prop}

/-! ### Loop rules -/

/-- **Loop rule with an invariant and a variant.** `I k σ` is an invariant that holds after
rounds of total cost `k` (each round costing its body and one test); every round from a state
with a nonzero flag preserves it and decreases the variant `V`; on exit the postcondition holds
with the final test counted. -/
theorem wp_loop {c : ℕ} {body : Stmt} (I : ℕ → HState → Prop) (V : HState → ℕ)
    (hstep : ∀ k σ, I k σ → σ.var c ≠ 0 →
      WP w body (fun k' σ' => I (k + k' + 1) σ' ∧ V σ' < V σ) σ)
    (hexit : ∀ k σ, I k σ → σ.var c = 0 → Q (k + 1) σ) {σ : HState} (h0 : I 0 σ) :
    WP w (.loop c body) Q σ := by
  suffices H : ∀ N k σ, V σ < N → I k σ →
      WP w (.loop c body) (fun k' σ' => Q (k + k') σ') σ from
    (H _ 0 σ (Nat.lt_succ_self _) h0).mono fun k' σ' h => by rwa [Nat.zero_add] at h
  intro N
  induction N with
  | zero => intro k σ h; omega
  | succ N ih =>
    intro k σ hV hI
    rw [wp_loop_unfold]
    split_ifs with hc
    · exact hexit k σ hI hc
    · refine (hstep k σ hI hc).mono fun k' σ' ⟨hI', hV'⟩ => ?_
      refine (ih _ σ' (by omega) hI').mono fun k'' σ'' h => ?_
      rwa [show k + (k' + k'' + 1) = k + k' + 1 + k'' by omega]

/-- **Counting loop rule.** A loop of exactly `N` rounds: `I i σ` describes the state after
`i` rounds, the flag is zero exactly after the last round, and round `i` costs exactly `b i`.
The loop costs `∑_{i < N} (b i + 1) + 1`. -/
theorem wp_loop_count {c : ℕ} {body : Stmt} (N : ℕ) (I : ℕ → HState → Prop) (b : ℕ → ℕ)
    (hflag : ∀ i σ, i ≤ N → I i σ → (σ.var c = 0 ↔ i = N))
    (hstep : ∀ i σ, i < N → I i σ → WP w body (fun k σ' => k = b i ∧ I (i + 1) σ') σ)
    (hexit : ∀ σ, I N σ → Q (∑ i ∈ Finset.range N, (b i + 1) + 1) σ)
    {σ : HState} (h0 : I 0 σ) : WP w (.loop c body) Q σ := by
  suffices H : ∀ d i σ, N - i = d → i ≤ N → I i σ →
      WP w (.loop c body) (fun k σ' => Q (∑ j ∈ Finset.range i, (b j + 1) + k) σ') σ from
    (H N 0 σ (Nat.sub_zero N) (Nat.zero_le N) h0).mono fun k σ' h => by simpa using h
  intro d
  induction d with
  | zero =>
    intro i σ hd hi hI
    obtain rfl : i = N := by omega
    rw [wp_loop_unfold]
    split_ifs with hc
    · exact hexit σ hI
    · exact absurd ((hflag i σ le_rfl hI).2 rfl) hc
  | succ d ih =>
    intro i σ hd hi hI
    have hiN : i < N := by omega
    rw [wp_loop_unfold]
    split_ifs with hc
    · have := (hflag i σ hi hI).1 hc; omega
    refine (hstep i σ hiN hI).mono fun k σ' ⟨hk, hI'⟩ => ?_
    refine (ih (i + 1) σ' (by omega) hiN hI').mono fun k' σ'' h => ?_
    rw [Finset.sum_range_succ] at h
    rwa [hk, show ∑ j ∈ Finset.range i, (b j + 1) + (b i + k' + 1) =
      ∑ j ∈ Finset.range i, (b j + 1) + (b i + 1) + k' by omega]

/-- A loop of exactly `N` rounds of cost exactly `b` each costs `N (b + 1) + 1`. -/
theorem wp_loop_count_const {c : ℕ} {body : Stmt} (N : ℕ) (I : ℕ → HState → Prop) (b : ℕ)
    (hflag : ∀ i σ, i ≤ N → I i σ → (σ.var c = 0 ↔ i = N))
    (hstep : ∀ i σ, i < N → I i σ → WP w body (fun k σ' => k = b ∧ I (i + 1) σ') σ)
    (hexit : ∀ σ, I N σ → Q (N * (b + 1) + 1) σ) {σ : HState} (h0 : I 0 σ) :
    WP w (.loop c body) Q σ :=
  wp_loop_count N I (fun _ => b) hflag hstep
    (fun σ h => by simpa [Finset.sum_const, Finset.card_range] using hexit σ h) h0

/-- **Counting loop rule with bounded rounds.** As `wp_loop_count`, with `b i` an upper bound
on the cost of round `i`; the loop costs at most `∑_{i < N} (b i + 1) + 1`. -/
theorem wp_loop_count_le {c : ℕ} {body : Stmt} (N : ℕ) (I : ℕ → HState → Prop) (b : ℕ → ℕ)
    (hflag : ∀ i σ, i ≤ N → I i σ → (σ.var c = 0 ↔ i = N))
    (hstep : ∀ i σ, i < N → I i σ → WP w body (fun k σ' => k ≤ b i ∧ I (i + 1) σ') σ)
    (hexit : ∀ k σ, k ≤ ∑ i ∈ Finset.range N, (b i + 1) + 1 → I N σ → Q k σ)
    {σ : HState} (h0 : I 0 σ) : WP w (.loop c body) Q σ := by
  suffices H : ∀ d i σ, N - i = d → i ≤ N → I i σ → ∀ k₀, k₀ ≤ ∑ j ∈ Finset.range i, (b j + 1) →
      WP w (.loop c body) (fun k σ' => Q (k₀ + k) σ') σ from
    (H N 0 σ (Nat.sub_zero N) (Nat.zero_le N) h0 0 (by simp)).mono fun k σ' h => by
      simpa using h
  intro d
  induction d with
  | zero =>
    intro i σ hd hi hI k₀ hk₀
    obtain rfl : i = N := by omega
    rw [wp_loop_unfold]
    split_ifs with hc
    · exact hexit _ σ (by omega) hI
    · exact absurd ((hflag i σ le_rfl hI).2 rfl) hc
  | succ d ih =>
    intro i σ hd hi hI k₀ hk₀
    have hiN : i < N := by omega
    rw [wp_loop_unfold]
    split_ifs with hc
    · have := (hflag i σ hi hI).1 hc; omega
    refine (hstep i σ hiN hI).mono fun k σ' ⟨hk, hI'⟩ => ?_
    refine (ih (i + 1) σ' (by omega) hiN hI' (k₀ + k + 1)
      (by rw [Finset.sum_range_succ]; omega)).mono fun k' σ'' h => ?_
    rwa [show k₀ + (k + k' + 1) = k₀ + k + 1 + k' by omega]

/-- **Amortized loop rule.** If every round from a state with the invariant `I` and a nonzero
flag preserves `I` and pays its cost and its test out of the potential `Φ`, the loop costs at
most `Φ σ + 1`. -/
theorem wp_loop_potential {c : ℕ} {body : Stmt} (I : HState → Prop) (Φ : HState → ℕ)
    (hstep : ∀ σ, I σ → σ.var c ≠ 0 → WP w body (fun k σ' => I σ' ∧ k + 1 + Φ σ' ≤ Φ σ) σ)
    {σ : HState} (hI : I σ) :
    WP w (.loop c body) (fun k σ' => I σ' ∧ σ'.var c = 0 ∧ k ≤ Φ σ + 1) σ :=
  Exec.loop_potential I Φ hstep σ hI

/-! ### Specifications -/

/-- A specification of `s`: from every state `σ` with `P σ` the statement terminates, with a
cost `c` and a final state `σ'` such that `R σ c σ'`. -/
def Spec (w : ℕ) (P : HState → Prop) (s : Stmt) (R : HState → ℕ → HState → Prop) : Prop :=
  ∀ σ, P σ → WP w s (R σ) σ

variable {P P₂ : HState → Prop} {s t : Stmt} {R R₁ R₂ : HState → ℕ → HState → Prop}

/-- **Call rule.** A specified statement can be used inside a weakest precondition. -/
theorem Spec.call {σ : HState} (h : Spec w P s R) (hP : P σ)
    (hQ : ∀ c σ', R σ c σ' → Q c σ') : WP w s Q σ :=
  (h σ hP).mono hQ

/-- **Sequencing of specifications.** -/
theorem Spec.seq (h₁ : Spec w P s R₁) (h₂ : Spec w P₂ t R₂)
    (hmid : ∀ σ c σ', P σ → R₁ σ c σ' → P₂ σ')
    (hR : ∀ σ c₁ σ' c₂ σ'', P σ → R₁ σ c₁ σ' → R₂ σ' c₂ σ'' → R σ (c₁ + c₂) σ'') :
    Spec w P (.seq s t) R := fun σ hP =>
  wp_seq.2 <| (h₁ σ hP).mono fun c₁ σ' h₁' =>
    (h₂ σ' (hmid σ c₁ σ' hP h₁')).mono fun c₂ σ'' h₂' => hR σ c₁ σ' c₂ σ'' hP h₁' h₂'

/-- Weakening of a specification. -/
theorem Spec.mono {P' : HState → Prop} {R' : HState → ℕ → HState → Prop} (h : Spec w P s R)
    (hP : ∀ σ, P' σ → P σ) (hR : ∀ σ c σ', P' σ → R σ c σ' → R' σ c σ') : Spec w P' s R' :=
  fun σ hσ => (h σ (hP σ hσ)).mono fun c σ' h' => hR σ c σ' hσ h'

end GraphLinear.Structured
