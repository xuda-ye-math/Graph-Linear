import GraphLinear.Disparity.Up

/-!
# The degrees of Thin at every refinement of the second partition

The consequences of `disparity lem::up`: "the maximum degree of `B` is then at most `8L`; this
bound and the sum bound with degrees replacing `z_x` hold simultaneously for `Thin` applied to
`J` with any refinement of `Q₁`". On the event of `lem::up`, for every colouring `P` finer than
`Q₁`, `Thin(J, P)` has degrees at most `4 z_x ≤ 8L` (`UpEvent.mdegOn_thin_le`); the sum bound
for the degrees follows from the event at a larger coefficient (`UpEvent.sum_f_mdegOn_thin_le`,
`UpEvent.sum_sq_mdegOn_thin_le`). `UpDegrees` collects the event and these consequences;
`up_degrees` is the export in that form.
-/

namespace GraphLinear.Disparity

open Finset Blocks Samples Scales

variable {n : ℕ}

/-- The event of `lem::up` unfolded. -/
theorem upEvent_iff {a j : ℕ} {K : ℝ} {J : Graph n} {act : Finset (Fin n)} {M₁ M₂ : Sample n} :
    UpEvent a j K J act M₁ M₂ ↔
      (∀ x ∈ act, rowDiffOn (adjMat J) act (Q₁ J act M₁ M₂) x ≤ 2 * L j n) ∧
        (∑ x ∈ act, (f a j (rowDiffOn (adjMat J) act (Q₁ J act M₁ M₂) x) : ℝ)) ≤
          K * ((n : ℝ) + Input.edgeCount J) :=
  ⟨fun h => ⟨h.max_le, h.sum_le⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The event of `lem::up` is weaker for a smaller coefficient and a larger constant. -/
theorem UpEvent.mono {a a' j : ℕ} {K K' : ℝ} {J : Graph n} {act : Finset (Fin n)}
    {M₁ M₂ : Sample n} (h : UpEvent a j K J act M₁ M₂) (ha : a' ≤ a) (hK : K ≤ K') :
    UpEvent a' j K' J act M₁ M₂ := by
  refine ⟨h.max_le, ?_⟩
  have h0 : (0 : ℝ) ≤ (n : ℝ) + Input.edgeCount J := by positivity
  calc ∑ x ∈ act, (f a' j (rowGap J act M₁ M₂ x) : ℝ)
      ≤ ∑ x ∈ act, (f a j (rowGap J act M₁ M₂ x) : ℝ) :=
        sum_le_sum fun x _ => by exact_mod_cast f_mono_A j _ ha
    _ ≤ K * ((n : ℝ) + Input.edgeCount J) := h.sum_le
    _ ≤ K' * ((n : ℝ) + Input.edgeCount J) := mul_le_mul_of_nonneg_right hK h0

/-- **`refinement lem::thin` at a refinement of `Q₁`**: for every colouring `P` finer than
`Q₁`, the degree of `Thin(J, P)` at `x` is at most `4 z_x`. -/
theorem mdegOn_thin_le_rowGap (J : Graph n) {act : Finset (Fin n)} (M₁ M₂ : Sample n)
    {P : Fin n → ℕ} (hP : RefinesOn act P (Q₁ J act M₁ M₂)) {x : Fin n} (hx : x ∈ act) :
    mdegOn (thin (adjMat J) act P) act x ≤ 4 * rowGap J act M₁ M₂ x :=
  mdegOn_thin_le_of_refinesOn (adjMat_isSymmOn J act) hP hx

/-- On the event of `lem::up`, `Thin(J, P)` has maximum degree at most `8L` for every `P`
finer than `Q₁`. -/
theorem UpEvent.mdegOn_thin_le {a j : ℕ} {K : ℝ} {J : Graph n} {act : Finset (Fin n)}
    {M₁ M₂ : Sample n} (h : UpEvent a j K J act M₁ M₂) {P : Fin n → ℕ}
    (hP : RefinesOn act P (Q₁ J act M₁ M₂)) {x : Fin n} (hx : x ∈ act) :
    mdegOn (thin (adjMat J) act P) act x ≤ 8 * L j n := by
  have h1 := mdegOn_thin_le_rowGap J M₁ M₂ hP hx
  have h2 := h.max_le x hx
  omega

/-- On the event of `lem::up`, the reference matrix `B` has maximum degree at most `8L`. -/
theorem UpEvent.mdegOn_refMat_le {a j : ℕ} {K : ℝ} {J : Graph n} {act : Finset (Fin n)}
    {M₁ M₂ : Sample n} (h : UpEvent a j K J act M₁ M₂) {x : Fin n} (hx : x ∈ act) :
    mdegOn (refMat J act M₁ M₂) act x ≤ 8 * L j n :=
  h.mdegOn_thin_le (RefinesOn.refl act _) hx

/-- On the event of `lem::up` for the coefficient `3^j a`, the sum bound holds for the degrees
of `Thin(J, P)` with the coefficient `a`, for every `P` finer than `Q₁`
(`f_a(4u) ≤ f_{3^j a}(u)`). -/
theorem UpEvent.sum_f_mdegOn_thin_le {a j : ℕ} {K : ℝ} {J : Graph n} {act : Finset (Fin n)}
    {M₁ M₂ : Sample n} (h : UpEvent (3 ^ j * a) j K J act M₁ M₂) {P : Fin n → ℕ}
    (hP : RefinesOn act P (Q₁ J act M₁ M₂)) :
    (∑ x ∈ act, (f a j (mdegOn (thin (adjMat J) act P) act x) : ℝ)) ≤
      K * ((n : ℝ) + Input.edgeCount J) := by
  refine le_trans (sum_le_sum fun x hx => ?_) h.sum_le
  have h1 : f a j (mdegOn (thin (adjMat J) act P) act x) ≤
      f (3 ^ j * a) j (rowGap J act M₁ M₂ x) :=
    (f_mono a j (mdegOn_thin_le_rowGap J M₁ M₂ hP hx)).trans (Weights.f_four_mul_le a j _)
  exact_mod_cast h1

/-- On the event of `lem::up` for the coefficient two, `∑_x (1 + d(x))² ≤ 16 K (n + |E(J)|)`
for the degrees of `Thin(J, P)`, for every `P` finer than `Q₁` (`components lem::active`). -/
theorem UpEvent.sum_sq_mdegOn_thin_le {j : ℕ} (hj : 1 ≤ j) {K : ℝ} {J : Graph n}
    {act : Finset (Fin n)} {M₁ M₂ : Sample n} (h : UpEvent 2 j K J act M₁ M₂) {P : Fin n → ℕ}
    (hP : RefinesOn act P (Q₁ J act M₁ M₂)) :
    (∑ x ∈ act, ((1 + mdegOn (thin (adjMat J) act P) act x : ℕ) : ℝ) ^ 2) ≤
      16 * (K * ((n : ℝ) + Input.edgeCount J)) := by
  calc ∑ x ∈ act, ((1 + mdegOn (thin (adjMat J) act P) act x : ℕ) : ℝ) ^ 2
      ≤ ∑ x ∈ act, 16 * (f 2 j (rowGap J act M₁ M₂ x) : ℝ) := sum_le_sum fun x hx => by
        have h1 := mdegOn_thin_le_rowGap J M₁ M₂ hP hx
        have h2 : (1 + mdegOn (thin (adjMat J) act P) act x) ^ 2 ≤
            16 * f 2 j (rowGap J act M₁ M₂ x) := by
          calc (1 + mdegOn (thin (adjMat J) act P) act x) ^ 2
              ≤ (4 * (rowGap J act M₁ M₂ x + 2)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ = 16 * (rowGap J act M₁ M₂ x + 2) ^ 2 := by ring
            _ ≤ 16 * f 2 j (rowGap J act M₁ M₂ x) :=
                Nat.mul_le_mul_left 16 (add_two_pow_le_f 2 _ hj)
        exact_mod_cast h2
    _ = 16 * ∑ x ∈ act, (f 2 j (rowGap J act M₁ M₂ x) : ℝ) := by rw [mul_sum]
    _ ≤ 16 * (K * ((n : ℝ) + Input.edgeCount J)) :=
        mul_le_mul_of_nonneg_left h.sum_le (by norm_num)

/-- The reference matrix is symmetric. -/
theorem refMat_isSymmOn (J : Graph n) (act : Finset (Fin n)) (M₁ M₂ : Sample n) :
    IsSymmOn (refMat J act M₁ M₂) act :=
  thin_isSymmOn (adjMat_isSymmOn J act) _

/-- The reference matrix differs from `J` by block changes on `Q₁⁺⁺`. -/
theorem refMat_blockChange (J : Graph n) (act : Finset (Fin n)) (M₁ M₂ : Sample n) :
    BlockChange act (refCol J act M₁ M₂) (adjMat J) (refMat J act M₁ M₂) :=
  thin_blockChange (adjMat_isSymmOn J act) _

/-- **The event of `lem::up` together with its consequences for the degrees**, for the
coefficient `a` and the constant `K`: the event itself, and for every colouring `P` finer than
`Q₁` the maximum degree of `Thin(J, P)` is at most `8L` and `∑_x f_a(d_{Thin(J,P)}(x)) ≤ K (n +
|E(J)|)`. -/
structure UpDegrees (a j : ℕ) (K : ℝ) (J : Graph n) (act : Finset (Fin n)) (M₁ M₂ : Sample n) :
    Prop where
  /-- The event of `lem::up`. -/
  up : UpEvent a j K J act M₁ M₂
  /-- `Thin(J, P)` has maximum degree at most `8L` for every `P` finer than `Q₁`. -/
  deg_le : ∀ P : Fin n → ℕ, RefinesOn act P (Q₁ J act M₁ M₂) → ∀ x ∈ act,
    mdegOn (thin (adjMat J) act P) act x ≤ 8 * L j n
  /-- `∑_x f_a(d_{Thin(J,P)}(x)) ≤ K (n + |E(J)|)` for every `P` finer than `Q₁`. -/
  sum_deg_le : ∀ P : Fin n → ℕ, RefinesOn act P (Q₁ J act M₁ M₂) →
    (∑ x ∈ act, (f a j (mdegOn (thin (adjMat J) act P) act x) : ℝ)) ≤
      K * ((n : ℝ) + Input.edgeCount J)

/-- **`disparity lem::up` with the degrees** (the second export): for every coefficient `a`
there are `c > 0`, `K`, `N₀` such that for `n ≥ N₀`, every graph and every active set, except
with probability `exp (-c L)` over the marks, the event of `lem::up` holds and `Thin(J, P)` has
maximum degree at most `8L` and `∑_x f_a(d(x)) ≤ K (n + |E(J)|)`, simultaneously for all
colourings `P` finer than `Q₁`. -/
theorem up_degrees (a j : ℕ) (hj : 1 ≤ j) : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∀ (J : Graph n) (act : Finset (Fin n)),
      markProb {M : Marks n | ¬ UpDegrees a j K J act (M 0) (M 1)} ≤
        Real.exp (-c * L j n) := by
  obtain ⟨c, hc, K, N₀, h⟩ := up (3 ^ j * a) j hj
  refine ⟨c, hc, K, N₀, fun n hn J act => le_trans (markProb_mono fun M hM => ?_) (h n hn J act)⟩
  intro hU
  exact hM ⟨hU.mono (Nat.le_mul_of_pos_left a (by positivity)) le_rfl,
    fun P hP x hx => hU.mdegOn_thin_le hP hx, fun P hP => hU.sum_f_mdegOn_thin_le hP⟩

/-- On the event of `lem::up` with the degrees, the reference matrix `B` has maximum degree at
most `8L` (`isolation lem::third`). -/
theorem UpDegrees.refMat_deg_le {a j : ℕ} {K : ℝ} {J : Graph n} {act : Finset (Fin n)}
    {M₁ M₂ : Sample n} (h : UpDegrees a j K J act M₁ M₂) {x : Fin n} (hx : x ∈ act) :
    mdegOn (refMat J act M₁ M₂) act x ≤ 8 * L j n :=
  h.deg_le _ (RefinesOn.refl act _) x hx

/-- On the event of `lem::up` with the degrees, `∑_x f_a(d_B(x)) ≤ K (n + |E(J)|)` for the
reference matrix `B` (`isolation lem::third`). -/
theorem UpDegrees.refMat_sum_le {a j : ℕ} {K : ℝ} {J : Graph n} {act : Finset (Fin n)}
    {M₁ M₂ : Sample n} (h : UpDegrees a j K J act M₁ M₂) :
    (∑ x ∈ act, (f a j (mdegOn (refMat J act M₁ M₂) act x) : ℝ)) ≤
      K * ((n : ℝ) + Input.edgeCount J) :=
  h.sum_deg_le _ (RefinesOn.refl act _)

end GraphLinear.Disparity
