import GraphLinear.PhasesMachine.Compact

/-!
# The removed set of a phase as a local instance, and the labelling

records lem::pieces on the machine: the removed set of phase `i` (compact positions `remC`) is
renumbered `0, …, r - 1` in increasing order (`embR`); the dense completion of the library runs
on it as on a graph of order `r` (`graphR`, the off-diagonal ones of `E_i`) with no names and
the colours `rcol`, the dense ranks of `Pieces.loopCol` (below `r`). `OutAt` says what the
labelling array holds before phase `i`; an empty removed set leaves it as it is
(`outAt_succ_of_empty`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Phases Scales Input
open scoped Classical

variable {n : ℕ}

/-- The order `r` of the removed set. -/
noncomputable def rC (A : Mat n) (s₀ : State n) (i : ℕ) : ℕ := #(remC A s₀ i)

theorem card_remC (A : Mat n) (s₀ : State n) (i : ℕ) : #(remC A s₀ i) = rC A s₀ i := rfl

/-- The cut matrix on the removed set (compact). -/
noncomputable def matR (A : Mat n) (s₀ : State n) (i : ℕ) : Mat (rC A s₀ i) :=
  compressMat (cutC A s₀ i) (remC A s₀ i) (card_remC A s₀ i)

/-- The last colours on the removed set (compact). -/
noncomputable def qR (A : Mat n) (s₀ : State n) (i : ℕ) : Fin (rC A s₀ i) → ℕ :=
  compressCol (lastC A s₀ i) (remC A s₀ i) (card_remC A s₀ i)

/-- The graph of the local instance: the off-diagonal ones of `E_i` on the removed set. -/
noncomputable def graphR (A : Mat n) (s₀ : State n) (i : ℕ) : Graph (rC A s₀ i) :=
  Pieces.graph (matR A s₀ i) univ

/-- The colours of a local instance `(M, q)` of order `r`: the dense ranks of `2 q + loop bit`
(`Pieces.loopCol`), below `r` (what `RCOL` holds). -/
noncomputable def rcolOf {r : ℕ} (M : Mat r) (q : Fin r → ℕ) (b : Fin r) : ℕ :=
  Rank.rankIn (univ.image (Pieces.loopCol M q)) (Pieces.loopCol M q b)

theorem rcolOf_lt {r : ℕ} (M : Mat r) (q : Fin r → ℕ) (b : Fin r) : rcolOf M q b < r := by
  have h := Rank.rankIn_lt_card (mem_image_of_mem (Pieces.loopCol M q) (mem_univ b))
  exact h.trans_le (card_image_le.trans (by simp))

/-- The colours of the local instance of phase `i`. -/
noncomputable def rcol (A : Mat n) (s₀ : State n) (i : ℕ) (b : Fin (rC A s₀ i)) : ℕ :=
  rcolOf (matR A s₀ i) (qR A s₀ i) b

/-- The input of the dense completion on the removed set: no names, the colours `rcol`. -/
noncomputable def inputR (A : Mat n) (s₀ : State n) (i : ℕ) : Residual.Input (rC A s₀ i) :=
  ⟨[], rcol A s₀ i⟩

/-- The enumeration of the removed set in increasing order (into `Fin n`). -/
noncomputable def embR (A : Mat n) (s₀ : State n) (i : ℕ) (b : Fin (rC A s₀ i)) : Fin n :=
  embC A s₀ i ((remC A s₀ i).orderEmbOfFin (card_remC A s₀ i) b)

/-- The removed points (compact) in increasing order (what `RL` holds). -/
noncomputable def remL (A : Mat n) (s₀ : State n) (i : ℕ) : List ℕ :=
  List.ofFn fun b : Fin (rC A s₀ i) => ((remC A s₀ i).orderEmbOfFin (card_remC A s₀ i) b).val

theorem rcol_lt (A : Mat n) (s₀ : State n) (i : ℕ) (b : Fin (rC A s₀ i)) :
    rcol A s₀ i b < rC A s₀ i :=
  rcolOf_lt _ _ b

/-- The input of the local instance satisfies the hypotheses of `Dense.CompStageSpec`. -/
theorem inputR_colours (A : Mat n) (s₀ : State n) (i : ℕ) :
    (inputR A s₀ i).names.Nodup ∧ Residual.ColoursIn (inputR A s₀ i) :=
  ⟨List.nodup_nil, fun x _ => rcol_lt A s₀ i x⟩

/-- The removed set is at most the active set. -/
theorem rC_le (A : Mat n) (s₀ : State n) (i : ℕ) : rC A s₀ i ≤ uC A s₀ i := by
  have h := card_le_univ (remC A s₀ i)
  rwa [Fintype.card_fin] at h

/-! ### The labelling

`OutAt` says what the labelling array `d + 9` holds before phase `i`: the names at their
positions, and the vertices removed in the phases `i' < i` at the position `|names| +
|V \ S_i'| + ρ_i' v` for an admissible order `ρ_i'` of records lem::pieces of phase `i'`. -/

/-- The labelling before phase `i` (`g` is the content of the array `d + 9`). -/
def OutAt (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop) (X : Graph n)
    (I : Residual.Input n) (i : ℕ) (g : Fin n → ℕ) : Prop :=
  (∀ k (hk : k < I.names.length), g I.names[k] = k) ∧
    ∀ i' < i, ∃ ρ : Fin n → ℕ, Pieces.IsOrder lc (cutAt (matOf X I) (stateOf X I) i')
      (lastAt (matOf X I) (stateOf X I) i') (removedAt (matOf X I) (stateOf X I) i') ρ ∧
      ∀ v ∈ removedAt (matOf X I) (stateOf X I) i',
        g v = I.names.length + #((stateOf X I).act \ actAt (matOf X I) (stateOf X I) i') + ρ v

/-- An empty removed set leaves the labelling as it is. -/
theorem outAt_succ_of_empty {C : Relations.GraphCanonizer} {X : Graph n} {I : Residual.Input n}
    {i : ℕ} {g : Fin n → ℕ}
    (hg : OutAt (fun _ Y ρ => ρ = Relations.localCanon C Y) X I i g)
    (h0 : removedAt (matOf X I) (stateOf X I) i = ∅) :
    OutAt (fun _ Y ρ => ρ = Relations.localCanon C Y) X I (i + 1) g := by
  refine ⟨hg.1, fun i' hi' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
  · exact hg.2 i' h
  · refine ⟨fun _ => 0, ⟨[], ⟨⟨by simp, by simp, fun T => ?_, by simp⟩, by simp⟩,
      fun t ht => absurd ht (by simp)⟩, by simp [h0]⟩
    simp only [List.map_nil, List.not_mem_nil, iff_false]
    rw [h0]
    intro hT
    obtain ⟨x, hx, -⟩ := Finset.mem_image.1 hT
    simp [Residual.rest, Pieces.input] at hx

end GraphLinear.PhasesMachine
