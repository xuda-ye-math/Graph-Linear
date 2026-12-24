import GraphLinear.KernelMachine.StagesBack
import GraphLinear.Routines.LocalCanon

/-!
# The kernel procedure on the machine: the local canonization as a stage

The stage of the local canonization of the small relation (`kernel prop::completion` step 3,
`records lem::local_ranks`, `model lem::relations`) is the library routine
`Routines.Local.localCall` for a tape program `W` of the Wiebking hypothesis: with the number
`u` of points in the variable `1800`, the vertex colours in the array `1027` and the pair
colours, row by row, in the array `1028`, the stage allocates the array `1029` of `u` cells and
fills it with the words of the labelling `Relations.localCanon C X` for the canonizer
`C = hW.canonizerAt w` of the word length of the run. It uses the variables `2600, …, 2699` and
the scratch arrays `1300, …, 1349`, needs `locPeak u = u + 8 N + 1` free cells for the order
`N = gadgetOrder u` of the gadget and spends at most `locCost A j W u = localCost A j W u + u + 3`
operations.

`localStage_spec` is its contract, under the word conditions `LocalOK w κW u` of the routine;
`localOK_wordSize` gives them on words of `wordSize κ n` bits for `u ≤ n`.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Structured Decomp HEGraph Kernel Routines Routines.Local Relations
  Routines.Tape

variable {w : ℕ}

/-- The shape of the stage of the local canonization. -/
def localShape : Shape where
  needA := [1027, 1028]
  needV := [1800]
  giveA := [1029]
  vlo := 2600
  vhi := 2700
  scratch := List.range' 1300 50

/-- The program of the stage of the local canonization, with its continuation: the array of the
marks of the tape encoding is emptied, the array of the labelling allocated, and the routine
`localCall` called. -/
def localP (W : Program) (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (t + 2699) 0) <| .seq (.scope (a + 1306) (t + 2699) .skip) <|
    .scope (a + 1029) (t + 1800) <|
      .seq (localCall W (t + 2600) (t + 1800) (a + 1027) (a + 1028) (a + 1029) (a + 1300)) k

/-- The free cells that the local canonization on `u` points needs. -/
def locPeak (u : ℕ) : ℕ := u + 8 * gadgetOrder u + 1

/-- The bound on the operations of the stage of the local canonization on `u` points. -/
def locCost (A j : ℕ) (W : Program) (u : ℕ) : ℕ := localCost A j W u + u + 3

/-- **The local canonization** on `u` points as a stage. -/
def localStage (W : Program) (A j t a u : ℕ) : Stage where
  toShape := localShape
  prog := fun k _ => localP W t a k
  keep := u
  peak := locPeak u
  cost := locCost A j W u

/-- The word conditions of the local canonization on `u` points: the word length is admissible
for the tape program on the gadget, and the square of the order of the gadget is a word. -/
def LocalOK (w κW u : ℕ) : Prop :=
  κW * Scales.b (gadgetOrder u) ≤ w ∧
    gadgetOrder u * gadgetOrder u + gadgetOrder u + 9 < 2 ^ w

/-- The word conditions hold on words of `wordSize κ n` bits for at most `n` points. -/
theorem localOK_wordSize {κ κW n u : ℕ} (hu : u ≤ n) (hκ : 18 ≤ κ) (hκW : 9 * κW ≤ κ) :
    LocalOK (wordSize κ n) κW u :=
  localCall_wordSize hu hκ hκW

/-- The local canonization function of a graph canonizer: compression, the relation gadget and
the canonizer (`Relations.localCanon`). -/
noncomputable def locOf (C : GraphCanonizer) : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) :=
  fun _ X => localCanon C X

/-- The relation of the local canonization function of a graph canonizer. -/
theorem lcOf_locOf (C : GraphCanonizer) : lcOf (locOf C) = localCanonRel C := rfl

/-- The number of ambiguous vertices is at most the number of vertices. -/
theorem numAmbiguous_le {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (ℓ : ℕ) :
    numAmbiguous G ℓ ≤ n :=
  calc numAmbiguous G ℓ ≤ Fintype.card (KVert G) := Finset.card_le_univ _
    _ ≤ #(core G) := card_kVert_le G
    _ ≤ n := by simpa using Finset.card_le_univ (core G)

/-- The vertex colours of a coloured structure as a table. -/
theorem ofFn_vc_eq_tab {u : ℕ} (X : Coloured u) : List.ofFn X.vc = tab u (vcN X) := by
  rw [List.ofFn_eq_map, tab, ← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun a _ => by simp [vcN]

/-- **The contract of the local canonization as a stage.** -/
theorem localStage_spec {A j κW : ℕ} {W : Program} {F : ∀ u, Graph u → Graph u}
    (hW : WiebkingSpec A j W κW F) (t a : ℕ) {u : ℕ} (X : Coloured u) (hok : LocalOK w κW u) :
    (localStage W A j t a u).Spec w t a
      [is 1027 (List.ofFn X.vc), is 1028 (pcMat X),
        is 1029 (Input.permWords (localCanon (hW.canonizerAt w) X))] [(1800, u)] := by
  intro k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, hT, hh⟩ := hp
  have hV : σ.arr (a + 1027) = List.ofFn X.vc :=
    hH.arr_eq (by mem_tac) (by simp [localStage, localShape])
  have hP : σ.arr (a + 1028) = pcMat X :=
    hH.arr_eq (by mem_tac) (by simp [localStage, localShape])
  have hu : σ.var (t + 1800) = u := hH.var_eq (by mem_tac) (by simp [localStage, localShape])
  have hsc : ∀ i, 1300 ≤ i → i < 1350 → a + i ∉ σ.live := fun i h1 h2 =>
    hdead _ ⟨i, Or.inl (by simp [localStage, localShape, List.mem_range'_1]; omega), rfl⟩
  have hres : a + 1029 ∉ σ.live :=
    hdead _ ⟨1029, Or.inr (by simp [localStage, localShape]), rfl⟩
  change WP w (localP W t a k) _ σ
  wp_simp [localP, hu, hsc 1306 (by omega) (by omega), hres]
  set σ₁ := ((σ.setVar (t + 2699) 0).alloc (a + 1306) 0).free (a + 1306) with hσ₁
  have hl₁ : σ₁.live = σ.live := by simp [hσ₁]
  have hu₁ : σ₁.used = σ.used := by
    have h := HState.used_free ((σ.setVar (t + 2699) 0).alloc (a + 1306) 0) (A := a + 1306)
      (L := σ.live) rfl (hsc 1306 (by omega) (by omega))
    have h' := HState.used_alloc (σ.setVar (t + 2699) 0) (A := a + 1306)
      (hsc 1306 (by omega) (by omega)) 0
    simp only [HState.alloc_arr, ↓reduceIte, List.length_replicate, Nat.add_zero,
      HState.used_setVar] at h h'
    rw [hσ₁, h, h']
  have hpk : σ.used + (u + 8 * gadgetOrder u + 1) < 2 ^ w := hcap
  refine ⟨by omega, by omega, ?_⟩
  set σ₂ := σ₁.alloc (a + 1029) u with hσ₂
  have hu₂ : σ₂.used = σ.used + u := by
    rw [hσ₂, HState.used_alloc _ (by rw [hl₁]; exact hres), hu₁]
  have hcost := tapeTime_add_le_localCost hW X hok.1
  refine (localCall_wp hW X hok.1 hok.2 (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (σ := σ₂) (by rw [hu₂]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_).mono fun c σ' ⟨hc, hr, hkp, hlv, hus⟩ => ?_
  · intro B h1 h2 hB
    rw [hσ₂, HState.alloc_live, hl₁, List.mem_cons] at hB
    rcases hB with rfl | hB
    · omega
    · exact hsc (B - a) (by omega) (by omega) (by rwa [show a + (B - a) = B by omega])
  · simp [hσ₂, hσ₁]
  · simp [hσ₂, hσ₁, hu]
  · simp [hσ₂, hσ₁, hV, ofFn_vc_eq_tab]
  · simp [hσ₂, hσ₁, hP, pcMat]
  · simp [hσ₂]
  · simp [hσ₂, hσ₁, hT]
  · simp [hσ₂, hσ₁, hh]
  · have hv₂ : ∀ x, x ≠ t + 2699 → σ₂.var x = σ.var x := fun x hx => by simp [hσ₂, hσ₁, hx]
    have ha₂ : ∀ B, B ≠ a + 1306 → B ≠ a + 1029 → σ₂.arr B = σ.arr B := fun B h1 h2 => by
      simp [hσ₂, hσ₁, h1, h2]
    refine (hk (fun h => h) σ' ⟨⟨fun p hp hi => ?_, fun p hp hx => ?_⟩, ?_, ?_⟩).mono
      fun c' τ' hq => hQ _ _ _ ?_ hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simp [localStage, localShape, is] at hi
      · simp [localStage, localShape, is] at hi
      · change σ'.arr (a + 1029) = _
        rw [hr, permWords_eq_tab]
    · simp [localStage, localShape] at hx
    · rw [hkp.inp]
      simp [hσ₂, hσ₁]
    · refine ⟨fun x hx => ?_, fun B hB => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hx' : ¬ (t + 2600 ≤ x ∧ x < t + 2700) := hx
        rw [hkp.var x (by omega), hv₂ x (by omega)]
      · have h1 : B ≠ a + 1029 := fun h => hB ⟨1029, Or.inr (by simp [localStage, localShape]), h⟩
        have h2 : ¬ (a + 1300 ≤ B ∧ B < a + 1350) := fun h => hB ⟨B - a,
          Or.inl (by simp [localStage, localShape, List.mem_range'_1]; omega), by omega⟩
        rw [hkp.arr B (by omega), ha₂ B (by omega) h1]
      · rw [hlv, hσ₂, HState.alloc_live, hl₁]
        rfl
      · rw [hus, hu₂]
        rfl
      · rw [hkp.out]
        simp [hσ₂, hσ₁]
      · rw [hkp.tape]
        simp [hσ₂, hσ₁]
      · rw [hkp.head]
        simp [hσ₂, hσ₁]
    · change 1 + (1 + (c + c' + u + 1)) ≤ locCost A j W u + c'
      unfold locCost
      omega

end GraphLinear.KernelMachine
