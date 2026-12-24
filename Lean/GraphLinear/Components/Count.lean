import GraphLinear.Components.Dense
import GraphLinear.Input.Facts
import GraphLinear.Propagation.Active

/-!
# The counted cost of the second procedure: worst case and invariance

components thm::dense, last paragraph: for every graph the counted cost `denseCount` is at most
`n ℓ + m + b n · n + f_{A+1}(n)`, hence at most `f_{A+4}(n) = 2^{(A+4) b^j}` (`j ≥ 1`), the
`exp(O(b^j))` of the worst case.

The counted cost and the good event of thm::dense are isomorphism invariants (the selection
phase, the propagation steps and the component cost are carried by relabelling): a bound proved
for one presentation of the input holds for every presentation.
-/

namespace GraphLinear.Components

open Finset Scales GraphLinear.Refine GraphLinear.Propagation
open scoped Classical

variable {n : ℕ}

/-! ### The worst case -/

/-- thm::dense, worst case: the active sum is at most `b n · n` (every active set has at most
`n` vertices). -/
theorem activeSum_le_worst (G : Graph n) (c : Fin n → ℕ) : activeSum G c ≤ b n * n := by
  unfold activeSum
  calc ∑ k ∈ range (b n), #(Sset G c k) ≤ ∑ _k ∈ range (b n), n :=
        sum_le_sum fun k _ => (card_le_univ _).trans (by simp)
    _ = b n * n := by simp

/-- thm::dense, worst case: at most `n` local calls of cost at most `f(n)` each, and
`n f(n) ≤ f_{A+1}(n) = 2^{(A+1) b^j}` (`j ≥ 1`). -/
theorem componentCostOf_le_worst {A j : ℕ} (hj : 1 ≤ j) (G : Graph n) (c : Fin n → ℕ) :
    componentCostOf (f A j) G c ≤ f (A + 1) j n := by
  have hrest : #(Residual.rest (residualInput G c)) ≤ n := (card_le_univ _).trans (by simp)
  calc componentCostOf (f A j) G c
      ≤ #(Residual.rest (residualInput G c)) * f A j #(Residual.rest (residualInput G c)) :=
        componentCost_le_card (f_mono A j) G _
    _ ≤ n * f A j n := Nat.mul_le_mul hrest (f_mono A j hrest)
    _ ≤ (n + 2) ^ 1 * f A j n := Nat.mul_le_mul_right _ (by rw [pow_one]; omega)
    _ ≤ f (A + 1) j n := add_two_pow_mul_f_le A 1 n hj

/-- thm::dense, worst case of the counted cost, for every graph:
`n ℓ + m + b n · n + f_{A+1}(n)` (on a failed selection the whole-graph call costs
`f(n) ≤ f_{A+1}(n)`). -/
theorem denseCount_le_worst {A j : ℕ} (hj : 1 ≤ j) (G : Graph n) :
    denseCount A j G ≤ n * ℓ n + Input.edgeCount G + b n * n + f (A + 1) j n := by
  rcases hsel : selection G with _ | c
  · rw [denseCount_of_eq_none hsel]
    have h := f_mono_A j n (show A ≤ A + 1 by omega)
    omega
  · rw [denseCount_of_eq_some hsel]
    have h1 := activeSum_le_worst G c
    have h2 := componentCostOf_le_worst (A := A) hj G c
    omega

/-- thm::dense, the worst case in closed form: `denseCount ≤ f_{A+4}(n) = 2^{(A+4) b^j}`
(`j ≥ 1`). The polynomial part `n ℓ + m + b n · n` is at most `(n + 2)³ ≤ f_3(n)`, and
`f_3(n) + f_{A+1}(n) ≤ 2 f_{A+3}(n) ≤ f_1(n) f_{A+3}(n) = f_{A+4}(n)`. -/
theorem denseCount_le_f {A j : ℕ} (hj : 1 ≤ j) (G : Graph n) :
    denseCount A j G ≤ f (A + 4) j n := by
  have h1 := denseCount_le_worst (A := A) hj G
  have hpoly : n * ℓ n + Input.edgeCount G + b n * n ≤ (n + 2) ^ 3 := by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      have : Input.edgeCount G = 0 := by
        have := Input.edgeCount_le_sq G
        omega
      simp [this]
    · have hb : b n < n + 2 := by
        have h := two_pow_b_sub_one_lt n
        have h' : b n - 1 < 2 ^ (b n - 1) := Nat.lt_two_pow_self
        have := one_le_b n
        omega
      have hℓ : ℓ n ≤ b n := by
        have h := two_pow_ℓ_sub_one_le_b hn
        have h2 := two_le_ℓ n
        have h3 : ℓ n - 1 < 2 ^ (ℓ n - 1) := Nat.lt_two_pow_self
        omega
      have hm := Input.edgeCount_le_sq G
      have e1 : n * ℓ n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
      have e2 : b n * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
      have e3 : n * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
      have e4 : 3 * ((n + 2) * (n + 2)) ≤ (n + 2) ^ 3 := by
        rw [pow_succ, pow_two, mul_comm]
        exact Nat.mul_le_mul_left ((n + 2) * (n + 2)) (show 3 ≤ n + 2 by omega)
      omega
  have h3 : (n + 2) ^ 3 ≤ f (A + 3) j n :=
    (add_two_pow_le_f 3 n hj).trans (f_mono_A j n (by omega))
  have h4 : f (A + 1) j n ≤ f (A + 3) j n := f_mono_A j n (by omega)
  have h5 : 2 ≤ f 1 j n := by
    unfold f
    have : 1 ≤ 1 * b n ^ j := by simpa using Nat.one_le_pow _ _ (one_le_b n)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (1 * b n ^ j) := Nat.pow_le_pow_right (by norm_num) this
  have h6 : f 1 j n * f (A + 3) j n = f (A + 4) j n := by
    rw [f_mul_f]
    congr 1
    omega
  have h7 : 2 * f (A + 3) j n ≤ f 1 j n * f (A + 3) j n := Nat.mul_le_mul_right _ h5
  omega

/-! ### Invariance -/

/-- The component cost of the selection colouring is invariant under relabelling. -/
theorem componentCostOf_selection_smul (f : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) (G : Graph n)
    {c c' : Fin n → ℕ} (hc : selection G = some c) (hc' : selection (σ • G) = some c') :
    componentCostOf f (σ • G) c' = componentCostOf f G c := by
  have h1 : colOrZero G = c := by simp [colOrZero, hc]
  have h2 : colOrZero (σ • G) = c' := by simp [colOrZero, hc']
  have := componentCost_propInput_smul f σ G
  simp only [propInput, h1, h2] at this
  exact this

/-- The counted cost is invariant under relabelling. -/
theorem denseCount_smul (A j : ℕ) (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    denseCount A j (σ • G) = denseCount A j G := by
  have hsel := selection_iso (smulIso σ G)
  have hm : Input.edgeCount (σ • G) = Input.edgeCount G :=
    (Input.edgeCount_iso (smulIso σ G)).symm
  rcases h : selection G with _ | c
  · rw [h] at hsel
    rw [denseCount_of_eq_none h, denseCount_of_eq_none hsel, hm]
  · rw [h] at hsel
    simp only [Option.map_some] at hsel
    rw [denseCount_of_eq_some h, denseCount_of_eq_some hsel, hm,
      componentCostOf_selection_smul _ σ G h hsel,
      activeSum_iso (smulIso σ G) (c := c) (c' := fun v => c ((smulIso σ G).symm v))
        (fun v => show c ((smulIso σ G).symm (smulIso σ G v)) = c v by
          rw [RelIso.symm_apply_apply])]

/-- The good event of thm::dense is invariant under relabelling. -/
theorem denseGood_smul (A j : ℕ) (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    DenseGood A j (σ • G) ↔ DenseGood A j G := by
  have hsel := selection_iso (smulIso σ G)
  have hm : Input.edgeCount (σ • G) = Input.edgeCount G :=
    (Input.edgeCount_iso (smulIso σ G)).symm
  rcases h : selection G with _ | c
  · rw [h] at hsel
    constructor
    · rintro ⟨c', hc', -⟩
      rw [hsel] at hc'
      cases hc'
    · rintro ⟨c', hc', -⟩
      rw [h] at hc'
      cases hc'
  · rw [h] at hsel
    simp only [Option.map_some] at hsel
    have ha := activeSum_iso (smulIso σ G) (c := c) (c' := fun v => c ((smulIso σ G).symm v))
      (fun v => show c ((smulIso σ G).symm (smulIso σ G v)) = c v by
        rw [RelIso.symm_apply_apply])
    have hcc := componentCostOf_selection_smul (f A j) σ G h hsel
    constructor
    · rintro ⟨c', hc', h1, h2, h3⟩
      rw [hsel] at hc'
      cases hc'
      exact ⟨c, h, hm ▸ h1, ha ▸ h2, hcc ▸ h3⟩
    · rintro ⟨c', hc', h1, h2, h3⟩
      rw [h] at hc'
      cases hc'
      exact ⟨_, hsel, hm.symm ▸ h1, ha.symm ▸ h2, hcc.symm ▸ h3⟩

/-- The counted cost is an isomorphism invariant (the check-protocol form). -/
theorem isInvariant_denseCount (A j : ℕ) : IsInvariant n (denseCount A j : Graph n → ℕ) :=
  denseCount_smul A j

/-- The counted cost is an isomorphism invariant. -/
theorem denseCount_iso {A j : ℕ} {G H : Graph n} (φ : G ≃g H) :
    denseCount A j G = denseCount A j H := by
  rw [← φ.toEquiv_smul, denseCount_smul]

/-- The good event of thm::dense is an isomorphism invariant. -/
theorem denseGood_iso {A j : ℕ} {G H : Graph n} (φ : G ≃g H) :
    DenseGood A j G ↔ DenseGood A j H := by
  rw [← φ.toEquiv_smul, denseGood_smul]

end GraphLinear.Components
