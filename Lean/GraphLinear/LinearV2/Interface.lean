import GraphLinear.Input.Facts
import GraphLinear.Linear.Flow
import GraphLinear.Random.IndepRange
import GraphLinear.Seeds.Main

/-!
# The second procedure of the new version as the top level uses it

The algorithm of `linear def::algorithm` (new version) runs, after the two-round shortcut and
the choice of the orientation, the kernel procedure on the working graph and, when that
procedure declines, the second procedure: the naming by sides (`anchors def::sides`) followed by
the phases (`components def::phases`), with the canonization of the whole working graph when the
naming fails. The top level uses the second procedure only through the structure `SecondSide`:
the relation of its admissible outputs, its failure flag and its counted cost, with their
invariance, the worst case of the counted cost and the two properties of a failed naming. The
kernel procedure is `Linear.KernelSide`, unchanged.

The probability statements about the procedures are `IndepFacts Sec j`
(`components thm::independent`, uniformly over independent edges with probabilities in
`[D / n, 1 - D / n]`) and `SeedsFacts j` (`seeds thm::sparse` for every constant; it is proved,
`seedsFacts`).
-/

namespace GraphLinear.LinearV2

open Scales GraphLinear.Random Input

/-- The second procedure of the new version (`anchors def::sides`, `components def::phases`,
`components thm::independent`) on graphs on `[n]`, as the top level uses it: for each canonizer
`C` of the local instances the relation of the admissible outputs, the failure flag of the
naming, and for the constants `A`, `j` of the canonization bound `f A j` the counted cost,
together with the properties below. -/
structure SecondSide where
  /-- The admissible outputs of the second procedure with the canonizer `C`. -/
  output : Relations.GraphCanonizer → ∀ {n : ℕ}, Graph n → Equiv.Perm (Fin n) → Prop
  /-- The naming by sides declines the graph (`linear def::algorithm`, step 3: "on failure"). -/
  fails : ∀ {n : ℕ}, Graph n → Prop
  /-- The counted cost of the second procedure for the constants `A`, `j`: a pure function of
  the graph (`n + m` for the naming, then the work of the phases and the local calls, or the
  call on the whole graph when the naming fails). -/
  count : ℕ → ℕ → ∀ {n : ℕ}, Graph n → ℕ
  /-- The increase of the constant of the canonization bound in the worst case of the counted
  cost. -/
  slack : ℕ
  /-- `components lem::order` with `anchors def::sides`: all admissible outputs on isomorphic
  graphs give the same labelled graph. -/
  canonical : ∀ (C : Relations.GraphCanonizer) (n : ℕ), IsCanonicalRel (output C (n := n))
  /-- There is an admissible output on every graph. -/
  exists_output : ∀ (C : Relations.GraphCanonizer) {n : ℕ} (G : Graph n), ∃ τ, output C G τ
  /-- The failure of the naming is an isomorphism invariant. -/
  fails_iso : ∀ {n : ℕ} {G G' : Graph n}, G ≃g G' → (fails G' ↔ fails G)
  /-- On a failed naming the canonization of the whole graph is an admissible output. -/
  output_of_fails : ∀ (C : Relations.GraphCanonizer) {n : ℕ} (G : Graph n), fails G →
    output C G (C.canon n G)
  /-- The counted cost is an isomorphism invariant. -/
  count_iso : ∀ (A j : ℕ) {n : ℕ} {G G' : Graph n}, G ≃g G' → count A j G' = count A j G
  /-- On a failed naming the counted cost covers the naming attempt and the call on the whole
  graph: `n + m + f A j n ≤ count`. -/
  le_count_of_fails : ∀ (A j : ℕ) {n : ℕ} (G : Graph n), fails G →
    n + edgeCount G + f A j n ≤ count A j G
  /-- The counted cost is monotone in the constant of the canonization bound: it is a sum of
  terms that do not depend on `A` and of values of `f A j`. -/
  count_mono : ∀ {A A' : ℕ} (j : ℕ), A ≤ A' → ∀ {n : ℕ} (G : Graph n),
    count A j G ≤ count A' j G
  /-- `components thm::independent`, the deterministic guarantee (`linear lem::exact`): the
  counted cost is at most `f (A + slack) j n` on every graph. -/
  count_le_f : ∀ (A : ℕ) {j : ℕ}, 1 ≤ j → ∀ {n : ℕ} (G : Graph n),
    count A j G ≤ f (A + slack) j n

/-- The fields of `SecondSide` are consistent: the procedure that always declines, with the
canonization of the whole graph as its only output and the counted cost `n + m + f A j n`,
satisfies all of them with `slack = 2`. (It does not satisfy `IndepFacts`.) -/
noncomputable def SecondSide.whole : SecondSide where
  output := fun C n G τ => τ = C.canon n G
  fails := fun _ => True
  count := fun A j n G => n + edgeCount G + f A j n
  slack := 2
  canonical := fun C n => (isCanonical_iff_rel _).1 (C.isCanonical n)
  exists_output := fun _ _ _ => ⟨_, rfl⟩
  fails_iso := fun _ => Iff.rfl
  output_of_fails := fun _ _ _ _ => rfl
  count_iso := fun A j n G G' φ => by
    show n + edgeCount G' + f A j n = n + edgeCount G + f A j n
    rw [← φ.toEquiv_smul, Linear.edgeCount_smul]
  le_count_of_fails := fun _ _ _ _ _ => le_rfl
  count_mono := fun j h n _ => Nat.add_le_add_left (f_mono_A j n h) _
  count_le_f := fun A j hj n G => by
    have h2 := edgeCount_le_sq G
    have h3 := one_le_f A j n
    calc n + edgeCount G + f A j n ≤ (n + 2) ^ 2 * f A j n := by nlinarith
      _ ≤ f (A + 2) j n := add_two_pow_mul_f_le A 2 n hj

/-- `components thm::independent`, the probability statement, for the exponent `j`: for every
constant `A` of the canonization bound there are `D > 0` and `K` such that, uniformly over all
laws with independent edges whose probabilities lie in `[D / n, 1 - D / n]`, the counted cost of
the second procedure exceeds `K (n + m)` only with negligible probability. The statement is
unconditional: the procedure is started on the random graph itself, and `m` is the number of
edges of that graph. -/
structure IndepFacts (Sec : SecondSide) (j : ℕ) : Prop where
  /-- The counted cost is linear outside a negligible event, uniformly over the class. -/
  indep : ∀ A : ℕ, ∃ D K : ℝ, 0 < D ∧ Negligible j (IndepRange D) fun n pe =>
    hetProb (pe n) {X : Graph n | K * (n + edgeCount X) < Sec.count A j X}

/-- `seeds thm::sparse` for the exponent `j` and every constant `D > 0`: uniformly on
`0 ≤ n p ≤ D ℓ`, the kernel procedure declines some naming injective on the seeds only with
negligible probability. The new version uses it on the smaller range `n p ≤ D`. -/
structure SeedsFacts (j : ℕ) : Prop where
  /-- The probability of the event `Seeds.Declines n` is negligible on every sparse range. -/
  sparse : ∀ D : ℝ, 0 < D → Negligible j (SparseRange D) fun n p => prob n p (Seeds.Declines n)

/-- `seeds thm::sparse` holds for every constant. -/
theorem seedsFacts (j : ℕ) : SeedsFacts j :=
  ⟨fun _ hD => Seeds.declines_negligible j hD⟩

/-- The range `n p ≤ D` lies in the sparse range with the constant `D / 2`, because
`ℓ ≥ 2`. -/
theorem sparseRange_of_le {D : ℝ} {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (h : (n : ℝ) * p ≤ D) : SparseRange (D / 2) n p := by
  refine ⟨h0, h1, h.trans ?_⟩
  have h2 : (2 : ℝ) ≤ ℓ n := by exact_mod_cast two_le_ℓ n
  have hD : 0 ≤ D := le_trans (mul_nonneg (Nat.cast_nonneg n) h0) h
  nlinarith

end GraphLinear.LinearV2
