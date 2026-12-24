import GraphLinear.Phases.Sides
import GraphLinear.Phases.Compress
import GraphLinear.Blocks.Transport
import GraphLinear.Blocks.AdjMat

/-!
# The compact instance of a phase

components def::phases on the machine: phase `i` runs on the compressed instance of the run
with compressed colours (`Phases.stateAtC`): the active set in increasing order (`origL`), the
fixed matrix restricted to it and renumbered (`matC`), the colours (`colC`, ranks below the
active order), the cut matrix `E_i` (`cutC`), the last colours `q_i` (`lastC`), the removed and
the surviving points (`remC`, `survC`). `Phases.stateAtC_spec` links them to `Phases.stateAt`
(`cutC_apply`, `lastC_apply`). The start of the phases is the compact graph `J` on `V` with
the compact initial colours (`matJ`, `colJ`): three rounds and `Thin` on it give the first
instance (`rounds_matJ`, `thin_matJ`, `kept_matJ`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Phases Scales Input
open scoped Classical

variable {n : ℕ}

/-- The active set of phase `i` (of the run with compressed colours). -/
noncomputable def actC (A : Mat n) (s₀ : State n) (i : ℕ) : Finset (Fin n) :=
  (stateAtC A s₀ i).act

/-- The active order `u_i`. -/
noncomputable def uC (A : Mat n) (s₀ : State n) (i : ℕ) : ℕ := #(actC A s₀ i)

theorem card_actC (A : Mat n) (s₀ : State n) (i : ℕ) : #(actC A s₀ i) = uC A s₀ i := rfl

/-- The enumeration of the active set in increasing order. -/
noncomputable def embC (A : Mat n) (s₀ : State n) (i : ℕ) : Fin (uC A s₀ i) ↪o Fin n :=
  (actC A s₀ i).orderEmbOfFin (card_actC A s₀ i)

/-- The compact fixed matrix of phase `i` (what `OFFA`, `ADJA` hold). -/
noncomputable def matC (A : Mat n) (s₀ : State n) (i : ℕ) : Mat (uC A s₀ i) :=
  compressMat A (actC A s₀ i) (card_actC A s₀ i)

/-- The compact colours of phase `i` (what `COL` holds). -/
noncomputable def colC (A : Mat n) (s₀ : State n) (i : ℕ) : Fin (uC A s₀ i) → ℕ :=
  compressCol (stateAtC A s₀ i).col (actC A s₀ i) (card_actC A s₀ i)

/-- The active set as words (what `ORIG` holds). -/
noncomputable def origL (A : Mat n) (s₀ : State n) (i : ℕ) : List ℕ :=
  List.ofFn fun a => (embC A s₀ i a).val

/-- The compact cut matrix `E_i` (what `OFFE`, `ADJE` hold after `cutStage`). -/
noncomputable def cutC (A : Mat n) (s₀ : State n) (i : ℕ) : Mat (uC A s₀ i) :=
  cut (matC A s₀ i) univ (colC A s₀ i) (2 ^ i)

/-- The compact last colours `q_i` (what `COL2` holds after `cutStage`). -/
noncomputable def lastC (A : Mat n) (s₀ : State n) (i : ℕ) : Fin (uC A s₀ i) → ℕ :=
  roundsOn (matC A s₀ i) univ (colC A s₀ i) (5 * 2 ^ i + 1)

/-- The compact removed set: the points in components of `E_i` (loops ignored) of order at most
`2 t`. -/
noncomputable def remC (A : Mat n) (s₀ : State n) (i : ℕ) : Finset (Fin (uC A s₀ i)) :=
  Pieces.small (cutC A s₀ i) univ (2 * 2 ^ i)

/-- The compact survivors. -/
noncomputable def survC (A : Mat n) (s₀ : State n) (i : ℕ) : Finset (Fin (uC A s₀ i)) :=
  univ \ remC A s₀ i

theorem actC_eq (A : Mat n) (s₀ : State n) (i : ℕ) : actC A s₀ i = actAt A s₀ i :=
  (stateAtC_spec A s₀ i).1

theorem uC_eq (A : Mat n) (s₀ : State n) (i : ℕ) : uC A s₀ i = #(actAt A s₀ i) := by
  rw [uC, actC_eq]

/-- **Link**: the ones of the compact matrix are the ones of `A` inside the active set (`h_i`
of the compared data). -/
theorem onesOn_matC (A : Mat n) (s₀ : State n) (i : ℕ) :
    onesOn (matC A s₀ i) univ = onesOn A (actAt A s₀ i) := by
  rw [matC, onesOn_compress, actC_eq]

/-- **Link**: the compact cut matrix is `E_i = Phases.cutAt` on the active set. -/
theorem cutC_apply (A : Mat n) (s₀ : State n) (i : ℕ) (x y : Fin (uC A s₀ i)) :
    cutC A s₀ i x y = cutAt A s₀ i (embC A s₀ i x) (embC A s₀ i y) := by
  have hx : embC A s₀ i x ∈ actAt A s₀ i := by
    rw [← actC_eq]; exact (actC A s₀ i).orderEmbOfFin_mem (card_actC A s₀ i) x
  have hy : embC A s₀ i y ∈ actAt A s₀ i := by
    rw [← actC_eq]; exact (actC A s₀ i).orderEmbOfFin_mem (card_actC A s₀ i) y
  rw [cutC, matC, colC, cut_compress]
  exact (stateAtC_spec A s₀ i).2.2.1 _ hx _ hy

/-- **Link**: the compact last colours are `q_i = Phases.lastAt` on the active set. -/
theorem lastC_apply (A : Mat n) (s₀ : State n) (i : ℕ) (x : Fin (uC A s₀ i)) :
    lastC A s₀ i x = lastAt A s₀ i (embC A s₀ i x) := by
  have hx : embC A s₀ i x ∈ actAt A s₀ i := by
    rw [← actC_eq]; exact (actC A s₀ i).orderEmbOfFin_mem (card_actC A s₀ i) x
  rw [lastC, matC, colC, roundsOn_compress]
  exact (stateAtC_spec A s₀ i).2.2.2.1 _ hx


/-! ### The start of the phases -/

/-- The compact graph `J` on `V` (what `OFFJ`, `ADJJ` hold after the preparation). -/
noncomputable def matJ (J : Graph n) (V : Finset (Fin n)) : Mat #V :=
  compressMat (adjMat J) V rfl

/-- The compact initial colours. -/
noncomputable def colJ (V : Finset (Fin n)) (c₀ : Fin n → ℕ) : Fin #V → ℕ :=
  compressCol c₀ V rfl

/-- **Link**: three rounds on the compact `J` are the compact `P` of `def::phases`. -/
theorem rounds_matJ (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) (k : ℕ) :
    roundsOn (matJ J V) univ (colJ V c₀) k = compressCol (prepCol J V c₀ k) V rfl :=
  funext fun a => roundsOn_compress (adjMat J) V rfl c₀ k a

/-- **Link**: `Thin` on the compact `J` with the compact `P` is the compact first matrix. -/
theorem thin_matJ (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) :
    thin (matJ J V) univ (compressCol (prepCol J V c₀ 3) V rfl) =
      compressMat (startMat J V c₀) V rfl :=
  funext fun a => funext fun b => thin_compress (adjMat J) V rfl _ a b

/-- **Link**: the kept colours of `Thin` (two more rounds) are the compact colours of the first
state. -/
theorem kept_matJ (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) :
    roundsOn (matJ J V) univ (compressCol (prepCol J V c₀ 3) V rfl) 2 =
      compressCol (start J V c₀).col V rfl := by
  rw [← rounds_matJ, ← roundsOn_add, rounds_matJ]
  rfl

/-- The first phase of the run is the start (`stateAtC 0 = start`): its compact instance is the
compact first matrix with the compact colours `P⁺⁺`. -/
theorem matC_zero (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) :
    matC (startMat J V c₀) (start J V c₀) 0 = compressMat (startMat J V c₀) V rfl := rfl

theorem colC_zero (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) :
    colC (startMat J V c₀) (start J V c₀) 0 = compressCol (start J V c₀).col V rfl := rfl

theorem origL_zero (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) :
    origL (startMat J V c₀) (start J V c₀) 0 =
      List.ofFn fun a : Fin #V => (V.orderEmbOfFin rfl a).val := rfl

/-- The compact `J` is symmetric (`Thin` needs it). -/
theorem matJ_isSymmOn (J : Graph n) (V : Finset (Fin n)) : IsSymmOn (matJ J V) univ :=
  fun _ _ _ _ => adjMat_isSymm J _ _

/-- The initial colours `sigRank` are below `|V|` (ranks among the unnamed vertices). -/
theorem colJ_lt (X : Graph n) (I : Residual.Input n) (a : Fin #(Residual.rest I)) :
    colJ (Residual.rest I) (Residual.sigRank X I) a < #(Residual.rest I) := by
  have hx := (Residual.rest I).orderEmbOfFin_mem rfl a
  have h := Rank.rankIn_lt_card (mem_image_of_mem (Residual.sig X I) hx)
  exact h.trans_le card_image_le

/-- The colours of the first state are below `|V|` (at least one round). -/
theorem stateOf_col_lt (X : Graph n) (I : Residual.Input n) :
    ∀ x ∈ (stateOf X I).act, (stateOf X I).col x < #(stateOf X I).act :=
  fun _ hx => roundsOn_succ_lt_card _ _ 4 hx

theorem uC_le (A : Mat n) (s₀ : State n) (i : ℕ) : uC A s₀ i ≤ n := by
  have h := card_le_univ (actC A s₀ i)
  rwa [Fintype.card_fin] at h

theorem lastC_lt (A : Mat n) (s₀ : State n) (i : ℕ) (x : Fin (uC A s₀ i)) :
    lastC A s₀ i x < uC A s₀ i := by
  have h := roundsOn_succ_lt_card (matC A s₀ i) (colC A s₀ i) (5 * 2 ^ i) (mem_univ x)
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- The compact fixed matrix is symmetric (`Phases.startMat_isSymmOn`). -/
theorem matC_isSymmOn (X : Graph n) (I : Residual.Input n) (i : ℕ) :
    IsSymmOn (matC (matOf X I) (stateOf X I) i) univ := by
  intro a _ b _
  have hs := startMat_isSymmOn (Residual.restGraph X I) (Residual.rest I) (Residual.sigRank X I)
  have hsub : actC (matOf X I) (stateOf X I) i ⊆ Residual.rest I := by
    rw [actC_eq]; exact actAt_subset _ _ i
  exact hs _ (hsub ((actC _ _ i).orderEmbOfFin_mem _ a)) _
    (hsub ((actC _ _ i).orderEmbOfFin_mem _ b))

theorem cutC_isSymmOn (X : Graph n) (I : Residual.Input n) (i : ℕ) :
    IsSymmOn (cutC (matOf X I) (stateOf X I) i) univ :=
  cut_isSymmOn (matC_isSymmOn X I i) _ _

theorem onesOn_cutC_le (A : Mat n) (s₀ : State n) (i : ℕ) :
    onesOn (cutC A s₀ i) univ ≤ 2 * onesOn (matC A s₀ i) univ :=
  onesOn_cut_le _ _ _ _

/-- The offset of the next phase. -/
theorem card_sdiff_actAt_succ (A : Mat n) (s₀ : State n) (i : ℕ) :
    #(s₀.act \ actAt A s₀ (i + 1)) = #(s₀.act \ actAt A s₀ i) + #(removedAt A s₀ i) := by
  rw [card_sdiff_actAt, card_sdiff_actAt, sum_range_succ]

/-- The value of the active set as words. -/
theorem getD_origL (A : Mat n) (s₀ : State n) (i : ℕ) (a : Fin (uC A s₀ i)) :
    (origL A s₀ i).getD a.val 0 = (embC A s₀ i a).val := by
  simp [origL]

/-- An empty phase has an empty histogram. -/
theorem histAt_of_uC_eq_zero {A : Mat n} {s₀ : State n} {i : ℕ} (h0 : uC A s₀ i = 0) :
    histAt A s₀ i = 0 := by
  rw [uC_eq, card_eq_zero] at h0
  simp [histAt, Pieces.hist, Components.comps, h0]

/-- An empty phase removes nothing. -/
theorem removedAt_of_uC_eq_zero {A : Mat n} {s₀ : State n} {i : ℕ} (h0 : uC A s₀ i = 0) :
    removedAt A s₀ i = ∅ := by
  rw [uC_eq, card_eq_zero] at h0
  exact subset_empty.1 (h0 ▸ removedAt_subset A s₀ i)

/-- The ones inside a set grow with the set. -/
theorem onesOn_mono (M : Mat n) {S T : Finset (Fin n)} (h : S ⊆ T) :
    onesOn M S ≤ onesOn M T := by
  rw [onesOn_eq_between, onesOn_eq_between]
  exact card_le_card (filter_subset_filter _ (product_subset_product h h))

/-- The ones of a later phase are at most those of the first phase (restriction). -/
theorem onesOn_matC_le (A : Mat n) (s₀ : State n) (i : ℕ) :
    onesOn (matC A s₀ i) univ ≤ onesOn A s₀.act := by
  rw [onesOn_matC]
  exact onesOn_mono A (actAt_subset A s₀ i)

/-- The ones of the compact `J` are at most twice the edges of `X` (`J` is a subgraph). -/
theorem onesOn_matJ_le (X : Graph n) (I : Residual.Input n) :
    onesOn (matJ (Residual.restGraph X I) (Residual.rest I)) univ ≤ 2 * edgeCount X := by
  have h1 : onesOn (matJ (Residual.restGraph X I) (Residual.rest I)) univ =
      onesOn (adjMat (Residual.restGraph X I)) (Residual.rest I) := onesOn_compress _ _ _
  have h2 := onesOn_mono (adjMat (Residual.restGraph X I)) (subset_univ (Residual.rest I))
  rw [onesOn_adjMat_univ] at h2
  have hle : Residual.restGraph X I ≤ X := fun a b h => by
    rw [Residual.restGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h' | h'
    · exact h'.1
    · exact h'.1.symm
  have h3 : edgeCount (Residual.restGraph X I) ≤ edgeCount X :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hle) (Set.toFinite _)
  omega

/-- The compact colours are below the active order, if the first colours are (ranks of the
last colours on the survivors after the first phase). -/
theorem colC_lt {A : Mat n} {s₀ : State n} (h0 : ∀ x ∈ s₀.act, s₀.col x < #s₀.act) (i : ℕ)
    (x : Fin (uC A s₀ i)) : colC A s₀ i x < uC A s₀ i := by
  have hx : embC A s₀ i x ∈ actC A s₀ i := (actC A s₀ i).orderEmbOfFin_mem _ x
  cases i with
  | zero => exact h0 _ hx
  | succ i =>
    have h := Rank.rankIn_lt_card (mem_image_of_mem (lastCol A (stateAtC A s₀ i) (2 ^ i)) hx)
    exact h.trans_le card_image_le

end GraphLinear.PhasesMachine
