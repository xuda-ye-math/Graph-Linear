import GraphLinear.Canon.Cells
import GraphLinear.Input.Spec
import GraphLinear.Pilot.Rounds
import GraphLinear.Structured.Arrays

/-!
# The check log and the canonical form of the pilot

The pilot algorithm (Theorem 1 at a fixed edge probability) runs two full rounds of colour
refinement from the constant colouring, as the machine computes them (`mrounds`); if the
colouring is discrete it numbers the vertices by colour, otherwise it calls the canonization
program of the Wiebking hypothesis.

* `cellLog G` is the check log of the comparison (`model lem::exact_comparison`): the
  discreteness bit `discBit G`, then the sizes of the cells after rounds one and two indexed by
  the colour (the colours are dense ranks below `n`). It has the fixed length `2 n + 1` and is
  an isomorphism invariant (`cellLog_iso`).
* `canonPilot F n G` is the canonical form: the relabelling by colour order when two rounds
  give a discrete colouring, and `F n G` otherwise; it is one function of the isomorphism class
  when `F` is (`isCanonForm_canonPilot`).
* In the discrete case the numbering is the colour array itself (`numbers_of_isDiscrete`), since
  a discrete colouring by dense ranks is its own dense rank (`denseRank_eq_self`).
-/

namespace GraphLinear.Pilot

open Input Structured Refine

variable {n : ℕ}

/-- The size of the cell of the colour `k`. -/
def cellCount (c : Fin n → ℕ) (k : ℕ) : ℕ := (Finset.univ.filter fun v => c v = k).card

theorem cellCount_comp_equiv (c : Fin n → ℕ) (e : Fin n ≃ Fin n) :
    cellCount (c ∘ e) = cellCount c :=
  funext fun _ => Finset.card_equiv e (by simp)

open Classical in
/-- The discreteness bit: `1` when two rounds of refinement give a discrete colouring. -/
noncomputable def discBit (G : Graph n) : ℕ := if IsDiscrete (mrounds G 2) then 1 else 0

/-- The check log of `G`: the discreteness bit, then the sizes of the cells after rounds one and
two, indexed by the colour (the colours are dense ranks below `n`). -/
noncomputable def cellLog (G : Graph n) : List ℕ :=
  discBit G :: (tab n (cellCount (mrounds G 1)) ++ tab n (cellCount (mrounds G 2)))

theorem length_cellLog (G : Graph n) : (cellLog G).length = 2 * n + 1 := by
  simp [cellLog, length_tab]; ring

theorem isDiscrete_iff_of_iso {G H : Graph n} (φ : G ≃g H) :
    IsDiscrete (mrounds H 2) ↔ IsDiscrete (mrounds G 2) :=
  (isInvariantColouring_mrounds 2).isDiscrete_iff φ

theorem discBit_iso {G H : Graph n} (φ : G ≃g H) : discBit G = discBit H := by
  have hd := isDiscrete_iff_of_iso φ
  unfold discBit
  by_cases hG : IsDiscrete (mrounds G 2)
  · simp only [hG, hd.2 hG, ↓reduceIte]
  · have hH : ¬ IsDiscrete (mrounds H 2) := fun h => hG (hd.1 h)
    simp only [hG, hH, ↓reduceIte]

/-- The check log is an isomorphism invariant. -/
theorem cellLog_iso {G H : Graph n} (φ : G ≃g H) : cellLog G = cellLog H := by
  have h : ∀ k, mrounds G k = mrounds H k ∘ φ.toEquiv := fun k =>
    funext fun v => (mrounds_iso φ k v).symm
  simp only [cellLog, discBit_iso φ, h 1, h 2, cellCount_comp_equiv]

theorem discBit_eq_of_cellLog {G H : Graph n} (h : cellLog G = cellLog H) :
    discBit G = discBit H :=
  (List.cons_eq_cons.1 h).1

theorem isDiscrete_iff_of_discBit {G H : Graph n} (h : discBit G = discBit H) :
    IsDiscrete (mrounds G 2) ↔ IsDiscrete (mrounds H 2) := by
  unfold discBit at h
  by_cases hG : IsDiscrete (mrounds G 2) <;> by_cases hH : IsDiscrete (mrounds H 2) <;>
    simp_all

theorem discBit_of_isDiscrete {G : Graph n} (h : IsDiscrete (mrounds G 2)) : discBit G = 1 := by
  simp [discBit, h]

theorem discBit_of_not_isDiscrete {G : Graph n} (h : ¬ IsDiscrete (mrounds G 2)) :
    discBit G = 0 := by
  simp [discBit, h]

open Classical in
/-- The canonical form of the pilot: the relabelling by colour order when two rounds of
refinement give a discrete colouring, and the canonical form `F` of the hypothesis otherwise. -/
noncomputable def canonPilot (F : ∀ u, Graph u → Graph u) (n : ℕ) (G : Graph n) : Graph n :=
  if IsDiscrete (mrounds G 2) then canonForm G (mrounds G 2) else F n G

/-- The canonical form of the pilot is one function of the isomorphism class (`IsCanonForm`). -/
theorem isCanonForm_canonPilot {F : ∀ u, Graph u → Graph u} (hF : IsCanonForm F) :
    IsCanonForm (canonPilot F) := by
  rintro n G G' ⟨φ⟩
  have hd := isDiscrete_iff_of_iso φ
  by_cases hG : IsDiscrete (mrounds G 2)
  · have hG' : IsDiscrete (mrounds G' 2) := hd.2 hG
    simp only [canonPilot, hG, hG', ↓reduceIte]
    exact (canonForm_eq_iff (χ := fun G : Graph n => mrounds G 2)
      (isInvariantColouring_mrounds 2) hG).2 ⟨φ⟩
  · have hG' : ¬ IsDiscrete (mrounds G' 2) := fun h => hG (hd.1 h)
    simp only [canonPilot, hG, hG', ↓reduceIte]
    exact hF n G G' ⟨φ⟩

theorem canonPilot_of_not_isDiscrete (F : ∀ u, Graph u → Graph u) {G : Graph n}
    (h : ¬ IsDiscrete (mrounds G 2)) : canonPilot F n G = F n G := by
  simp [canonPilot, h]

/-- A discrete colouring with values below `n` is its own dense rank. -/
theorem denseRank_eq_self {c : Fin n → ℕ} (hc : IsDiscrete c) (hlt : ∀ v, c v < n)
    (v : Fin n) : Rank.denseRank c v = c v := by
  have himg : Finset.univ.image c = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (hlt u)
    · rw [Finset.card_range, Finset.card_image_of_injective _ hc, Finset.card_univ,
        Fintype.card_fin]
  have hf : (Finset.range n).filter (· < c v) = Finset.range (c v) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    have := hlt v
    omega
  rw [Rank.denseRank, Rank.rankIn, himg, hf, Finset.card_range]

/-- In the discrete case the numbering is the colour after two rounds. -/
theorem numbers_of_isDiscrete (F : ∀ u, Graph u → Graph u) {G : Graph n}
    (hd : IsDiscrete (mrounds G 2)) :
    labelling (mrounds G 2) • G = canonPilot F n G ∧
      permWords (labelling (mrounds G 2)) = List.ofFn (mrounds G 2) := by
  refine ⟨by simp [canonPilot, hd, Refine.canonForm_eq_smul], ?_⟩
  simp only [permWords]
  congr 1
  funext v
  rw [labelling_of_isDiscrete hd, denseRank_eq_self hd (fun v => mrounds_succ_lt G 1 v)]

end GraphLinear.Pilot
