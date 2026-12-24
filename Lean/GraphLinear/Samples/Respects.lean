import GraphLinear.Samples.Marks
import GraphLinear.Trials.Stages
import GraphLinear.Trials.Probe

/-!
# Colourings that respect the marks, erasure, queries of one sample

`anchors def::marks`: a colouring of the active set respects the marks if every vertex of the
union of the four mark sets has a singleton colour; only the union matters
(`respects_iff_isolates`). Erasing the marks on an exceptional set `Z` costs at most the factor
`100^(4 |Z|)` (`markProb_eraseMarks_le`, `anchors prop::transfer`, steps X8 and X9). The query
lemma for one sample is `sample_misses_le`.
-/

namespace GraphLinear

open Finset

namespace Samples

open Random

variable {n : ℕ}

/-- A colouring isolates the vertices of the sample `Γ` inside the active set `act`: every
vertex of `Γ ∩ act` is alone in its colour class inside `act`. -/
def Isolates (act : Finset (Fin n)) (Γ : Sample n) (χ : Fin n → ℕ) : Prop :=
  ∀ x ∈ act, Γ x = true → ∀ y ∈ act, χ y = χ x → y = x

/-- `anchors def::marks`: a colouring of the active set **respects the marks** if every
vertex of the union of the four mark sets has a singleton colour. (The graph `J` lives on
`Fin n` with the active set `act`; the marks outside `act` play no role.) -/
def Respects (act : Finset (Fin n)) (M : Marks n) (χ : Fin n → ℕ) : Prop :=
  ∀ x ∈ act, (∃ i, M i x = true) → ∀ y ∈ act, χ y = χ x → y = x

/-- Only the union of the marks matters for `Respects`. -/
theorem respects_iff_isolates (act : Finset (Fin n)) (M : Marks n) (χ : Fin n → ℕ) :
    Respects act M χ ↔ Isolates act (markUnion M) χ := by
  unfold Respects Isolates
  simp only [markUnion_eq_true_iff]

/-- Isolating a larger set is a stronger requirement. -/
theorem Isolates.anti {act : Finset (Fin n)} {Γ Γ' : Sample n} {χ : Fin n → ℕ}
    (h : ∀ v, Γ v = true → Γ' v = true) (hI : Isolates act Γ' χ) : Isolates act Γ χ :=
  fun x hx hΓ => hI x hx (h x hΓ)

/-- A colouring that respects the marks respects each mark set: the form used by
`disparity` and `isolation`, which use the four sets separately. -/
theorem Respects.isolates {act : Finset (Fin n)} {M : Marks n} {χ : Fin n → ℕ}
    (h : Respects act M χ) (i : Fin 4) : Isolates act (M i) χ :=
  fun x hx hM => h x hx ⟨i, hM⟩

/-- A colouring that is finer on the active set still respects the marks. -/
theorem Respects.of_refines {act : Finset (Fin n)} {M : Marks n} {χ χ' : Fin n → ℕ}
    (h : Respects act M χ) (hr : ∀ x ∈ act, ∀ y ∈ act, χ' y = χ' x → χ y = χ x) :
    Respects act M χ' :=
  fun x hx hM y hy hc => h x hx hM y hy (hr x hx y hy hc)

/-- The sample without the vertices of `Z`. -/
def eraseSample (Z : Finset (Fin n)) (Γ : Sample n) : Sample n :=
  fun v => Γ v && decide (v ∉ Z)

/-- The marks erased on `Z` (`anchors prop::transfer`, step X8). -/
def eraseMarks (Z : Finset (Fin n)) (M : Marks n) : Marks n := fun i => eraseSample Z (M i)

theorem eraseSample_eq_true_iff (Z : Finset (Fin n)) (Γ : Sample n) (v : Fin n) :
    eraseSample Z Γ v = true ↔ Γ v = true ∧ v ∉ Z := by
  simp [eraseSample]

theorem markUnion_eraseMarks (Z : Finset (Fin n)) (M : Marks n) :
    markUnion (eraseMarks Z M) = eraseSample Z (markUnion M) := by
  funext v
  rw [Bool.eq_iff_iff, markUnion_eq_true_iff, eraseSample_eq_true_iff, markUnion_eq_true_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨⟨i, ((eraseSample_eq_true_iff Z (M i) v).1 hi).1⟩,
      ((eraseSample_eq_true_iff Z (M i) v).1 hi).2⟩
  · rintro ⟨⟨i, hi⟩, hv⟩
    exact ⟨i, (eraseSample_eq_true_iff Z (M i) v).2 ⟨hi, hv⟩⟩

/-- A colouring that isolates the union of the marks outside an exceptional set `Z` respects
the marks erased on `Z` (`anchors prop::transfer`, step X9). -/
theorem respects_eraseMarks_iff (act Z : Finset (Fin n)) (M : Marks n) (χ : Fin n → ℕ) :
    Respects act (eraseMarks Z M) χ ↔
      ∀ x ∈ act, x ∉ Z → (∃ i, M i x = true) → ∀ y ∈ act, χ y = χ x → y = x := by
  rw [respects_iff_isolates, markUnion_eraseMarks]
  unfold Isolates
  simp only [eraseSample_eq_true_iff, markUnion_eq_true_iff]
  constructor
  · intro h x hx hZ hM
    exact h x hx ⟨hM, hZ⟩
  · intro h x hx hM
    exact h x hx hM.2 hM.1

/-- **Erasure** (`anchors prop::transfer`, step X8): the marks erased on `Z` are the marks
conditioned on the `4 |Z|` misses on `Z`, an event of probability `100^(-4 |Z|)`; hence an
event of the erased marks has at most `100^(4 |Z|)` times the probability of the event. -/
theorem markProb_eraseMarks_le (Z : Finset (Fin n)) (E : Set (Marks n)) :
    markProb {M | eraseMarks Z M ∈ E} ≤ (100 : ℝ) ^ (4 * #Z) * markProb E := by
  rw [markProb_eq_prob, markProb_eq_prob E]
  have h := Trials.prob_erase_le (isRates_markRate (ι := Fin 4 × Fin n))
    ((Finset.univ : Finset (Fin 4)) ×ˢ Z) (fun _ _ => by unfold markRate; norm_num)
    {x | (fun i v => x (i, v)) ∈ E}
  have e1 : {x : Fin 4 × Fin n → Bool | (fun i v => x (i, v)) ∈ {M | eraseMarks Z M ∈ E}} =
      {x | Trials.erase ((Finset.univ : Finset (Fin 4)) ×ˢ Z) x ∈
        {x | (fun i v => x (i, v)) ∈ E}} := by
    ext x
    show eraseMarks Z (fun i v => x (i, v)) ∈ E ↔
      (fun i v => Trials.erase ((Finset.univ : Finset (Fin 4)) ×ˢ Z) x (i, v)) ∈ E
    have e : eraseMarks Z (fun i v => x (i, v)) =
        fun i v => Trials.erase ((Finset.univ : Finset (Fin 4)) ×ˢ Z) x (i, v) := by
      funext i v
      simp [eraseMarks, eraseSample, Trials.erase]
    rw [e]
  have e2 : (∏ _i ∈ (Finset.univ : Finset (Fin 4)) ×ˢ Z, (1 - markRate))⁻¹ =
      (100 : ℝ) ^ (4 * #Z) := by
    rw [Finset.prod_const, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    unfold markRate
    rw [← inv_pow]
    norm_num
  rw [e1]
  rw [e2] at h
  exact h

/-- **The query lemma for one sample** (`isolation lem::third` step T5 with `ρ = 1/100`): a
search that queries distinct vertices makes at least `r` queries with at least `k` misses
among the first `r` with probability at most `2^r (1/100)^k`. -/
theorem sample_misses_le {σ : Type*} (P : Probe (Fin n) σ) (s : σ) (hP : P.Fresh s)
    (r k : ℕ) :
    sampleProb {M | (P.trace M r s).length = r ∧ k ≤ Probe.misses (P.trace M r s)} ≤
      2 ^ r * (1 / 100 : ℝ) ^ k :=
  Probe.prob_misses_le isRates_markRate (by norm_num) (by norm_num)
    (fun _ => by unfold markRate; norm_num) P s hP r k

end Samples

end GraphLinear
