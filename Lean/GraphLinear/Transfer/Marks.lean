import GraphLinear.Samples.Respects
import GraphLinear.Naming.SidesFacts
import GraphLinear.Random.IndepRange
import GraphLinear.Trials.Stages
import GraphLinear.Propagation.Extract
import GraphLinear.Propagation.HighFixed

/-!
# The marked graph and the events of the transfer (`anchors def::marks`, `prop::transfer`)

The hypothesis of `anchors prop::transfer` on the marked graph (`MarkedBound`), the event of its
conclusion (`Fails`: the naming declines, or it succeeds and the property fails for the residual
graph with its initial colours), and the hypothesis `SidesDecline j` taken from
`anchors lem::success`.

The marks on a fixed graph: only the union of the four mark sets matters, a sample of rate
`1 - 10⁻⁸` (`markProb_viol_eq`); the event "some colouring that isolates the sample violates
the property" is decreasing in the sample; requiring the property after the erasure of the marks
of at most `l` vertices costs the factor `(n + 1)^l 100^(4 l)` (`prob_erasedViol_le`), also for
any independent indicators of rates at least `1 - 10⁻⁸` (`prob_erasedViol_le_of_rates`); every
colouring isolates the sample erased on its collision set; more than `l` collisions give
`l / 3 + 1` disjoint ordered pairs (`exists_pairing_of_collSet`).
-/

namespace GraphLinear

open Finset

namespace Transfer

open Random Samples Trials Real Scales
open scoped Classical

noncomputable section

variable {n : ℕ}

/-- The hypothesis of `anchors prop::transfer` on the marked graph (`anchors def::marks`), with
the constant `c` and the threshold `N₁` explicit: for every `n ≥ N₁`, every graph `J` on `[n]`
and every active set, except with probability `exp (-c L)` over the four mark sets the property
`Q n J act` holds simultaneously for every colouring that respects the marks. The scale
`L = b^(j+3)` is that of the ambient `n`. -/
def MarkedBound (j : ℕ) (Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop) (c : ℝ)
    (N₁ : ℕ) : Prop :=
  ∀ n, N₁ ≤ n → ∀ (J : Graph n) (act : Finset (Fin n)),
    markProb {M : Marks n | ∃ χ, Respects act M χ ∧ ¬ Q n J act χ} ≤ exp (-c * (L j n : ℝ))

/-- The event of `anchors prop::transfer`: the naming declines, or it succeeds and the property
fails for its output, the residual graph `J = G[V ∖ K]` on the unnamed vertices with its
initial colours. -/
def Fails (Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop) (n : ℕ) : Set (Graph n) :=
  {G | ∀ I, Naming.sides G = some I →
    ¬ Q n (Residual.restGraph G I) (Residual.rest I) (Residual.sigRank G I)}

/-- The part of `Fails` on which the naming succeeds. -/
def FailsOn (Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop) (n : ℕ) : Set (Graph n) :=
  {G | ∃ I, Naming.sides G = some I ∧
    ¬ Q n (Residual.restGraph G I) (Residual.rest I) (Residual.sigRank G I)}

theorem fails_subset (Q : ∀ n, Graph n → Finset (Fin n) → (Fin n → ℕ) → Prop) (n : ℕ) :
    Fails Q n ⊆ {G | Naming.sides G = none} ∪ FailsOn Q n := by
  intro G hG
  rcases h : Naming.sides G with _ | I
  · exact Or.inl h
  · exact Or.inr ⟨I, h, hG I h⟩

/-- `J` has no edge outside the active set. -/
def Supported (J : Graph n) (act : Finset (Fin n)) : Prop :=
  ∀ a b, J.Adj a b → a ∈ act ∧ b ∈ act

/-- The residual graph of an input has no edge outside the unnamed vertices. -/
theorem supported_restGraph (G : Graph n) (I : Residual.Input n) :
    Supported (Residual.restGraph G I) (Residual.rest I) := by
  intro a b h
  rw [Residual.restGraph, SimpleGraph.fromRel_adj] at h
  simp only [Residual.rest, mem_filter, mem_univ, true_and]
  rcases h.2 with h1 | h1
  · exact ⟨h1.2.1, h1.2.2⟩
  · exact ⟨h1.2.2, h1.2.1⟩

/-- The statement of `anchors lem::success`, a hypothesis of the transfer: for every `D ≥ D₀` the
naming declines with negligible probability, uniformly over the laws of the range. -/
def SidesDecline (j : ℕ) : Prop :=
  ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
    ∀ pe : Sym2 (Fin n) → ℝ, HetRange D n pe →
      hetProb pe {G | Naming.sides G = none} ≤ exp (-c * (b n : ℝ) ^ (j + 2))

/-! ## The marks on a fixed graph (`anchors def::marks`)

`V` is the set of the violating colourings (`V χ = ¬ Q n J act χ` for the fixed `J`). -/

theorem isRates_unionRate {ι : Type*} : IsRates (fun _ : ι => unionRate) := fun _ => by
  unfold unionRate
  constructor <;> norm_num

/-- The samples for which some colouring that isolates the sample is a violation. -/
def violSet (act : Finset (Fin n)) (V : (Fin n → ℕ) → Prop) : Set (Sample n) :=
  {Γ | ∃ χ, Isolates act Γ χ ∧ V χ}

/-- The samples for which, after the erasure of at most `l` vertices, some colouring that
isolates the sample is a violation. -/
def erasedViol (act : Finset (Fin n)) (V : (Fin n → ℕ) → Prop) (l : ℕ) : Set (Sample n) :=
  {Γ | ∃ Z : Finset (Fin n), #Z ≤ l ∧ eraseSample Z Γ ∈ violSet act V}

/-- Monotonicity: fewer marks leave more colourings admissible. -/
theorem decreasing_violSet (act : Finset (Fin n)) (V : (Fin n → ℕ) → Prop) :
    Decreasing (violSet act V) := by
  rintro x y hxy ⟨χ, hχ, hV⟩
  exact ⟨χ, hχ.anti hxy, hV⟩

theorem decreasing_erasedViol (act : Finset (Fin n)) (V : (Fin n → ℕ) → Prop) (l : ℕ) :
    Decreasing (erasedViol act V l) := by
  rintro x y hxy ⟨Z, hZ, hmem⟩
  refine ⟨Z, hZ, decreasing_violSet act V _ _ (fun v hv => ?_) hmem⟩
  rw [eraseSample_eq_true_iff] at hv ⊢
  exact ⟨hxy v hv.1, hv.2⟩

/-- `def::marks` ("no colours need to identify which sets supplied the marks"): the event of
the hypothesis is an event of the union of the four mark sets, a sample of rate `1 - 10⁻⁸`. -/
theorem markProb_viol_eq (act : Finset (Fin n)) (V : (Fin n → ℕ) → Prop) :
    markProb {M : Marks n | ∃ χ, Respects act M χ ∧ V χ} =
      prob (fun _ => unionRate) (violSet act V) := by
  rw [← markProb_markUnion]
  refine congrArg markProb (Set.ext fun M => ?_)
  constructor
  · rintro ⟨χ, h, hV⟩
    exact ⟨χ, (respects_iff_isolates act M χ).1 h, hV⟩
  · rintro ⟨χ, h, hV⟩
    exact ⟨χ, (respects_iff_isolates act M χ).2 h, hV⟩

/-- One exceptional set `Z`: the erased sample is the sample conditioned on the
`4 |Z|` misses on `Z`. -/
theorem prob_erase_viol_le (act : Finset (Fin n)) (V : (Fin n → ℕ) → Prop) (Z : Finset (Fin n)) :
    prob (fun _ => unionRate) {Γ : Sample n | eraseSample Z Γ ∈ violSet act V} ≤
      (100 : ℝ) ^ (4 * #Z) * markProb {M : Marks n | ∃ χ, Respects act M χ ∧ V χ} := by
  have h := markProb_eraseMarks_le Z {M : Marks n | ∃ χ, Respects act M χ ∧ V χ}
  refine le_trans (le_of_eq ?_) h
  rw [← markProb_markUnion]
  refine congrArg markProb (Set.ext fun M => ?_)
  show eraseSample Z (markUnion M) ∈ violSet act V ↔
    ∃ χ, Respects act (eraseMarks Z M) χ ∧ V χ
  rw [← markUnion_eraseMarks]
  constructor
  · rintro ⟨χ, h, hV⟩
    exact ⟨χ, (respects_iff_isolates act _ χ).2 h, hV⟩
  · rintro ⟨χ, h, hV⟩
    exact ⟨χ, (respects_iff_isolates act _ χ).1 h, hV⟩

theorem card_le_of_mem_setsUpTo {l : ℕ} {Z : Finset (Fin n)}
    (h : Z ∈ Propagation.setsUpTo n l) : #Z ≤ l := by
  obtain ⟨Lst, hL, rfl⟩ := mem_image.1 h
  exact (List.toFinset_card_le Lst).trans (Propagation.mem_listsUpTo.1 hL)

/-- The union bound over the exceptional sets: requiring the property after every
erasure of at most `l` vertices costs the factor `(n + 1)^l 100^(4 l)`. (The outline has
`n^(2 l) 100^(4 l)`.) -/
theorem prob_erasedViol_le (act : Finset (Fin n)) (V : (Fin n → ℕ) → Prop) (l : ℕ) :
    prob (fun _ => unionRate) (erasedViol act V l) ≤
      ((n : ℝ) + 1) ^ l * (100 : ℝ) ^ (4 * l) *
        markProb {M : Marks n | ∃ χ, Respects act M χ ∧ V χ} := by
  have hr : IsRates (fun _ : Fin n => unionRate) := isRates_unionRate
  have hsub : erasedViol act V l ⊆ ⋃ Z ∈ Propagation.setsUpTo n l,
      {Γ : Sample n | eraseSample Z Γ ∈ violSet act V} := by
    rintro Γ ⟨Z, hZ, h⟩
    exact Set.mem_biUnion (Propagation.mem_setsUpTo hZ) h
  refine (prob_mono hr hsub).trans ((prob_biUnion_le hr _ _).trans ?_)
  have hm0 : 0 ≤ markProb {M : Marks n | ∃ χ, Respects act M χ ∧ V χ} := markProb_nonneg _
  have hterm : ∀ Z ∈ Propagation.setsUpTo n l,
      prob (fun _ => unionRate) {Γ : Sample n | eraseSample Z Γ ∈ violSet act V} ≤
        (100 : ℝ) ^ (4 * l) * markProb {M : Marks n | ∃ χ, Respects act M χ ∧ V χ} := by
    intro Z hZ
    refine (prob_erase_viol_le act V Z).trans (mul_le_mul_of_nonneg_right ?_ hm0)
    exact pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_left 4 (card_le_of_mem_setsUpTo hZ))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hm0)
  have h := Propagation.card_setsUpTo_le n l
  exact_mod_cast h

/-- Monotonicity and the union bound together: for independent indicators with rates at least
`1 - 10⁻⁸` the event of the erased samples is at most as likely as for the union of the marks. -/
theorem prob_erasedViol_le_of_rates {γ : Fin n → ℝ} (hγ : IsRates γ)
    (hle : ∀ v, unionRate ≤ γ v) (act : Finset (Fin n)) (V : (Fin n → ℕ) → Prop) (l : ℕ) :
    prob γ (erasedViol act V l) ≤
      ((n : ℝ) + 1) ^ l * (100 : ℝ) ^ (4 * l) *
        markProb {M : Marks n | ∃ χ, Respects act M χ ∧ V χ} :=
  (prob_le_of_decreasing isRates_unionRate hγ hle (decreasing_erasedViol act V l)).trans
    (prob_erasedViol_le act V l)

/-- The collision set of a colouring and a sample: the vertices of the sample (inside the
active set) that share their colour with another active vertex. -/
def collSet (act : Finset (Fin n)) (Γ : Sample n) (χ : Fin n → ℕ) : Finset (Fin n) :=
  act.filter fun x => Γ x = true ∧ ∃ y ∈ act, y ≠ x ∧ χ y = χ x

/-- Every colouring isolates the sample erased on its collision set. -/
theorem isolates_erase_collSet (act : Finset (Fin n)) (Γ : Sample n) (χ : Fin n → ℕ) :
    Isolates act (eraseSample (collSet act Γ χ) Γ) χ := by
  intro x hx hΓ y hy hc
  rw [eraseSample_eq_true_iff] at hΓ
  by_contra hne
  exact hΓ.2 (mem_filter.2 ⟨hx, hΓ.1, y, hy, hne, hc⟩)

/-- A violating colouring with at most `l` collisions puts the sample in the event of
the erased samples. -/
theorem mem_erasedViol_of_card_collSet_le {act : Finset (Fin n)} {Γ : Sample n}
    {χ : Fin n → ℕ} {V : (Fin n → ℕ) → Prop} {l : ℕ} (hV : V χ)
    (hl : #(collSet act Γ χ) ≤ l) : Γ ∈ erasedViol act V l :=
  ⟨_, hl, χ, isolates_erase_collSet act Γ χ, hV⟩

/-- The pairing of `propagation prop::names`: more than `l` collisions give
`l / 3 + 1` vertex-disjoint ordered pairs with equal colours whose first vertex is in the
sample. -/
theorem exists_pairing_of_collSet {act : Finset (Fin n)} {Γ : Sample n} {χ : Fin n → ℕ}
    {l : ℕ} (h : l < #(collSet act Γ χ)) :
    ∃ prs : List (Fin n × Fin n), prs.length = l / 3 + 1 ∧ Refine.IsPairing prs ∧
      ∀ p ∈ prs, p.1 ∈ act ∧ p.2 ∈ act ∧ Γ p.1 = true ∧ χ p.1 = χ p.2 := by
  have hS2 : ∀ v ∈ act.filter (fun v => 2 ≤ #(act.filter fun w => χ w = χ v)),
      2 ≤ #((act.filter fun v => 2 ≤ #(act.filter fun w => χ w = χ v)).filter
        fun w => χ w = χ v) := by
    intro v hv
    have hv' := mem_filter.1 hv
    refine hv'.2.trans (card_le_card fun w hw => ?_)
    have hw' := mem_filter.1 hw
    refine mem_filter.2 ⟨mem_filter.2 ⟨hw'.1, ?_⟩, hw'.2⟩
    rw [hw'.2]
    exact hv'.2
  obtain ⟨prs, hpair, hmem, hcard, -⟩ := Propagation.exists_pairs_cells
    (univ.filter fun v => Γ v = true)
    (act.filter fun v => 2 ≤ #(act.filter fun w => χ w = χ v)) χ hS2
  have hsub : collSet act Γ χ ⊆ (univ.filter fun v => Γ v = true) ∩
      (act.filter fun v => 2 ≤ #(act.filter fun w => χ w = χ v)) := by
    intro x hx
    obtain ⟨hxa, hΓ, y, hy, hne, hc⟩ := mem_filter.1 hx
    refine mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, hΓ⟩, mem_filter.2 ⟨hxa, ?_⟩⟩
    have hxy : ({x, y} : Finset (Fin n)) ⊆ act.filter fun w => χ w = χ x := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_filter.2 ⟨hxa, rfl⟩
      · rw [mem_singleton.1 hz]
        exact mem_filter.2 ⟨hy, hc⟩
    calc 2 = #({x, y} : Finset (Fin n)) := (card_pair hne.symm).symm
      _ ≤ _ := card_le_card hxy
  have hlen : l / 3 + 1 ≤ prs.length := by
    have h1 := card_le_card hsub
    omega
  refine ⟨prs.take (l / 3 + 1), by rw [List.length_take]; omega, hpair.take _, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hmem p (List.mem_of_mem_take hp)
  have h1' := mem_inter.1 h1
  exact ⟨(mem_filter.1 h1'.2).1, (mem_filter.1 h2).1, (mem_filter.1 h1'.1).2, h3⟩


end

end Transfer

end GraphLinear
