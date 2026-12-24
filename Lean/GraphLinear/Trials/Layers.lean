import GraphLinear.Trials.Product

/-!
# Layers of elementary bits

`anchors lem::tree`, part 1. Four independent layers of bits on every position, auxiliary bits
`ξ` of rate `α`, a mask `μ` of rate `β`, fair bits `φ` and remaining bits `υ` of rates `u i`,
combine to `ξ xor (μ and φ) xor υ`; these bits are independent with the rates
`q + u i (1 - 2 q)`, `q = α + β/2 - α β` (`prob_layers`). The identity holds for arbitrary
real rates.
-/

namespace GraphLinear

open Finset

namespace Trials

open Random Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem indicator_preimage_one {α β : Type*} (f : α → β) (E : Set β) (y : α) :
    ({x | f x ∈ E} : Set α).indicator (1 : α → ℝ) y = E.indicator 1 (f y) := by
  by_cases h : f y ∈ E
  · rw [Set.indicator_of_mem (show y ∈ {x | f x ∈ E} from h), Set.indicator_of_mem h]
    rfl
  · rw [Set.indicator_of_notMem (show y ∉ {x | f x ∈ E} from h), Set.indicator_of_notMem h]

/-- The four layers of elementary bits on every position: auxiliary bits `ξ`, the mask `μ`,
fair bits `φ` and the remaining bits `υ`. -/
inductive Layer
  | aux
  | mask
  | fair
  | rest
  deriving DecidableEq

instance : Fintype Layer :=
  ⟨{Layer.aux, Layer.mask, Layer.fair, Layer.rest}, fun l => by cases l <;> simp⟩

/-- The combination `ξ xor (μ and φ) xor υ` of the four layers. -/
def combine {ι : Type*} (y : Layer × ι → Bool) : ι → Bool :=
  fun i => xor (xor (y (Layer.aux, i)) (y (Layer.mask, i) && y (Layer.fair, i)))
    (y (Layer.rest, i))

/-- The rates of the layers: `α` for the auxiliary bits, `β` for the mask, `1/2` for the fair
bits and `u i` for the remaining bit of the position `i`. -/
noncomputable def layerRates {ι : Type*} (α β : ℝ) (u : ι → ℝ) : Layer × ι → ℝ := fun z =>
  match z.1 with
  | Layer.aux => α
  | Layer.mask => β
  | Layer.fair => 1 / 2
  | Layer.rest => u z.2

/-- The rate `q = α + β/2 - α β` of `ξ xor (μ and φ)`. -/
noncomputable def layerBase (α β : ℝ) : ℝ := α + β / 2 - α * β

omit [Fintype ι] [DecidableEq ι] in
theorem isRates_layerRates {α β : ℝ} {u : ι → ℝ} (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hu : IsRates u) : IsRates (layerRates α β u) := by
  rintro ⟨l, i⟩
  cases l
  · exact hα
  · exact hβ
  · show (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1
    constructor <;> norm_num
  · exact hu i

/-- An outcome of the layers is a quadruple of outcomes: remaining bits, auxiliary bits, mask,
fair bits. -/
def Layer.splitEquiv : (Layer × ι → Bool) ≃ (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool) where
  toFun y := (fun i => y (Layer.rest, i), fun i => y (Layer.aux, i), fun i => y (Layer.mask, i),
    fun i => y (Layer.fair, i))
  invFun t := fun z =>
    match z.1 with
    | Layer.aux => t.2.1 z.2
    | Layer.mask => t.2.2.1 z.2
    | Layer.fair => t.2.2.2 z.2
    | Layer.rest => t.1 z.2
  left_inv y := by
    funext z
    obtain ⟨l, i⟩ := z
    cases l <;> rfl
  right_inv t := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem Layer.prod_univ (g : Layer → ℝ) :
    ∏ l, g l = g Layer.aux * g Layer.mask * g Layer.fair * g Layer.rest := by
  show ∏ l ∈ ({Layer.aux, Layer.mask, Layer.fair, Layer.rest} : Finset Layer), g l = _
  simp [mul_assoc]

omit [DecidableEq ι] in
/-- The weight of the layers is the product of the weights of the four layers. -/
theorem Layer.weight_rates (α β : ℝ) (u : ι → ℝ) (y : Layer × ι → Bool) :
    weight (layerRates α β u) y = weight (fun _ => α) (Layer.splitEquiv y).2.1 *
      weight (fun _ => β) (Layer.splitEquiv y).2.2.1 *
        weight (fun _ => (1 : ℝ) / 2) (Layer.splitEquiv y).2.2.2 *
          weight u (Layer.splitEquiv y).1 := by
  unfold weight
  rw [Fintype.prod_prod_type, Layer.prod_univ]
  rfl

/-- **The identity of laws of `anchors lem::tree`, part 1**: if the four layers are
independent with the rates `α`, `β`, `1/2`, `u i`, then the bits `ξ_i xor (μ_i and φ_i) xor υ_i`
are independent with the rates `q + u_i (1 - 2 q)`, `q = α + β/2 - α β`. (Three applications of
`prob_zip`: `prob_xor` twice and `prob_and`.) -/
theorem prob_layers (α β : ℝ) (u : ι → ℝ) (S : Set (ι → Bool)) :
    prob (layerRates α β u) {y | combine y ∈ S} =
      prob (fun i => layerBase α β + u i * (1 - 2 * layerBase α β)) S := by
  have e1 : prob (fun i => layerBase α β + u i * (1 - 2 * layerBase α β)) S =
      prob (fun i => u i * (1 - layerBase α β) + (1 - u i) * layerBase α β) S := by
    congr 1
    funext i
    ring
  have hR : ∀ T : Set (ι → Bool), prob (fun _ => layerBase α β) T =
      ∑ a, weight (fun _ => α) a * ∑ m, weight (fun _ => β) m *
        ∑ f, weight (fun _ : ι => (1 : ℝ) / 2) f *
          T.indicator 1 (fun i => xor (a i) (m i && f i)) := by
    intro T
    have e2 : prob (fun _ : ι => layerBase α β) T =
        prob (fun _ : ι => α * (1 - β / 2) + (1 - α) * (β / 2)) T := by
      congr 1
      funext i
      unfold layerBase
      ring
    rw [e2, prob_xor (fun _ => α) (fun _ => β / 2) T]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e3 : prob (fun _ : ι => β / 2) {φ | (fun i => xor (a i) (φ i)) ∈ T} =
        prob (fun _ : ι => β * (1 / 2)) {φ | (fun i => xor (a i) (φ i)) ∈ T} := by
      congr 1
      funext i
      ring
    rw [e3, prob_and (fun _ => β) (fun _ => 1 / 2)]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => congrArg _ ?_)
    unfold prob wprob
    refine Finset.sum_congr rfl fun f _ => ?_
    rfl
  rw [e1, prob_xor u (fun _ => layerBase α β) S]
  simp_rw [hR]
  unfold prob wprob
  rw [Fintype.sum_equiv Layer.splitEquiv _ (fun t => weight (fun _ => α) t.2.1 *
      weight (fun _ => β) t.2.2.1 * weight (fun _ => (1 : ℝ) / 2) t.2.2.2 * weight u t.1 *
        S.indicator 1 (combine (Layer.splitEquiv.symm t))) ?_]
  · simp only [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun f _ => ?_
    have hc : combine (Layer.splitEquiv.symm (r, a, m, f)) =
        fun i => xor (r i) (xor (a i) (m i && f i)) := by
      funext i
      simp only [combine, Layer.splitEquiv, Equiv.coe_fn_symm_mk]
      exact Bool.xor_comm _ _
    have hi : ({φ : ι → Bool | (fun i => xor (r i) (φ i)) ∈ S}).indicator
        (1 : (ι → Bool) → ℝ) (fun i => xor (a i) (m i && f i)) =
          S.indicator 1 (fun i => xor (r i) (xor (a i) (m i && f i))) :=
      indicator_preimage_one (fun φ : ι → Bool => fun i => xor (r i) (φ i)) S _
    rw [hc, hi]
    ring
  · intro y
    rw [Layer.weight_rates, Equiv.symm_apply_apply, indicator_preimage_one combine S]

end Trials

end GraphLinear
