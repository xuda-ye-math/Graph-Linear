import GraphLinear.Random.Atom

/-!
# Independent bits

The independent experiment of `seeds lem::occupancy`: bit vectors `σ : B → Bool` on a finite set
`B`, with independent bits that are `true` with probability `θ`. The probability of a set of bit
vectors is the finite sum `bernProd θ A`. Conditioning on one bit (`bernProd_split`) gives the
union bound, the law of the number of `true` bits on a set (binomial), the probability that all
bits of a set are `false`, and the independence of events of the bits of disjoint sets, in the
two forms used by `seeds lem::type` and `seeds lem::distinct`: an equality `f = g` of functions
of disjoint bit sets, and a pair of functions constrained by a third one.
-/

namespace GraphLinear.Seeds

open Finset

/-- The bit vector of a threshold: `x` gets `true` when `t ≤ d x`. -/
def bitsOf {B : Type*} (t : ℕ) (d : B → ℕ) (x : B) : Bool := decide (t ≤ d x)

section Bern

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The probability of a set `A` of bit vectors when the bits are independent with probability
`θ` of being `true`. -/
noncomputable def bernProd (θ : ℝ) (A : Set (B → Bool)) : ℝ :=
  ∑ σ : B → Bool, A.indicator (fun σ => ∏ x, if σ x then θ else 1 - θ) σ

theorem bernProd_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (A : Set (B → Bool)) :
    0 ≤ bernProd θ A := by
  unfold bernProd
  refine sum_nonneg fun σ _ => Set.indicator_nonneg (fun σ _ => prod_nonneg fun x _ => ?_) σ
  split_ifs <;> linarith

theorem bernProd_mono {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {A A' : Set (B → Bool)}
    (h : A ⊆ A') : bernProd θ A ≤ bernProd θ A' := by
  unfold bernProd
  refine sum_le_sum fun σ _ => Set.indicator_le_indicator_of_subset h
    (fun σ => prod_nonneg fun x _ => ?_) σ
  split_ifs <;> linarith

/-- The union bound for independent bits. -/
theorem bernProd_union_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (A A' : Set (B → Bool)) :
    bernProd θ (A ∪ A') ≤ bernProd θ A + bernProd θ A' := by
  unfold bernProd
  rw [← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  have hw : 0 ≤ ∏ x, if σ x then θ else 1 - θ := prod_nonneg fun x _ => by
    split_ifs <;> linarith
  by_cases hA : σ ∈ A <;> by_cases hA' : σ ∈ A' <;>
    simp [Set.indicator, hA, hA', hw]

/-- The union bound over a finite family. -/
theorem bernProd_biUnion_le {ι : Type*} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (s : Finset ι)
    (A : ι → Set (B → Bool)) : bernProd θ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, bernProd θ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bernProd]
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, sum_insert hi]
    exact (bernProd_union_le h0 h1 _ _).trans (add_le_add le_rfl ih)

theorem bernProd_empty (θ : ℝ) : bernProd θ (∅ : Set (B → Bool)) = 0 := by
  simp [bernProd]

/-- The bits form a probability law. -/
theorem bernProd_univ (θ : ℝ) : bernProd θ (Set.univ : Set (B → Bool)) = 1 := by
  unfold bernProd
  simp only [Set.indicator_univ]
  rw [← Fintype.prod_sum (fun (_ : B) (b : Bool) => if b then θ else 1 - θ)]
  simp

theorem bernProd_le_one {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (A : Set (B → Bool)) :
    bernProd θ A ≤ 1 :=
  (bernProd_mono h0 h1 (Set.subset_univ A)).trans (bernProd_univ θ).le

/-! ### Conditioning on one bit -/

/-- The weight of a bit vector with the bit `a` set to `b`. -/
theorem prod_update_eq (θ : ℝ) (σ : B → Bool) (a : B) (b : Bool) :
    (∏ x, if Function.update σ a b x then θ else 1 - θ) =
      (if b then θ else 1 - θ) * ∏ x ∈ univ.erase a, if σ x then θ else 1 - θ := by
  rw [← mul_prod_erase univ _ (mem_univ a), Function.update_self]
  congr 1
  refine prod_congr rfl fun x hx => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hx)]

/-- A sum over bit vectors pairs each vector with bit `a` set with its copy with bit `a`
cleared. -/
theorem sum_eq_sum_filter_update (F : (B → Bool) → ℝ) (a : B) :
    ∑ σ, F σ = ∑ σ ∈ univ.filter (fun σ : B → Bool => σ a = true),
      (F σ + F (Function.update σ a false)) := by
  rw [← sum_filter_add_sum_filter_not univ (fun σ : B → Bool => σ a = true), sum_add_distrib]
  congr 1
  symm
  refine sum_nbij' (fun σ => Function.update σ a false) (fun σ => Function.update σ a true)
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro σ _
    simp
  · intro σ _
    simp
  · intro σ hσ
    have hσ' : σ a = true := (mem_filter.mp hσ).2
    simp only [Function.update_idem]
    rw [← hσ']
    exact Function.update_eq_self a σ
  · intro σ hσ
    have hσ' : σ a = false := by simpa using (mem_filter.mp hσ).2
    simp only [Function.update_idem]
    rw [← hσ']
    exact Function.update_eq_self a σ

/-- Conditioning on the bit `a`: `P(A) = θ P(A | σ a = true) + (1 - θ) P(A | σ a = false)`, where
the conditional probabilities are the probabilities of the sets of vectors whose modification
at `a` lies in `A`. -/
theorem bernProd_split (θ : ℝ) (A : Set (B → Bool)) (a : B) :
    bernProd θ A = θ * bernProd θ {σ | Function.update σ a true ∈ A} +
      (1 - θ) * bernProd θ {σ | Function.update σ a false ∈ A} := by
  classical
  unfold bernProd
  set w : (B → Bool) → ℝ := fun σ => ∏ x, if σ x then θ else 1 - θ with hw
  set r : (B → Bool) → ℝ := fun σ => ∏ x ∈ univ.erase a, if σ x then θ else 1 - θ with hr
  have hself : ∀ σ : B → Bool, σ a = true → Function.update σ a true = σ := fun σ hσ => by
    rw [← hσ]; exact Function.update_eq_self a σ
  have hw1 : ∀ σ : B → Bool, σ a = true → w σ = θ * r σ := fun σ hσ => by
    have := prod_update_eq θ σ a true
    rw [hself σ hσ] at this
    simpa using this
  have hw0 : ∀ σ : B → Bool, w (Function.update σ a false) = (1 - θ) * r σ := fun σ => by
    simpa using prod_update_eq θ σ a false
  have hs := fun E : Set (B → Bool) => sum_eq_sum_filter_update (E.indicator w) a
  rw [hs, hs, hs, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ hσ => ?_
  have hσ' : σ a = true := (mem_filter.mp hσ).2
  have e1 : Function.update (Function.update σ a false) a true = σ := by
    rw [Function.update_idem, hself σ hσ']
  have e0 : Function.update (Function.update σ a false) a false = Function.update σ a false :=
    Function.update_idem _ _ _
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, e1, e0, hself σ hσ', hw1 σ hσ', hw0]
  split_ifs <;> ring

/-! ### Laws of the bits -/

/-- All bits of `T` are `false` with probability `(1 - θ) ^ #T`. -/
theorem bernProd_all_false (θ : ℝ) (T : Finset B) :
    bernProd θ {σ | ∀ x ∈ T, σ x = false} = (1 - θ) ^ #T := by
  induction T using Finset.induction_on with
  | empty => simp [bernProd_univ]
  | insert a T ha ih =>
    rw [bernProd_split θ _ a, card_insert_of_notMem ha, pow_succ]
    have h1 : {σ : B → Bool | Function.update σ a true ∈
        {σ : B → Bool | ∀ x ∈ insert a T, σ x = false}} = ∅ := by
      ext σ
      simp
    have h2 : {σ : B → Bool | Function.update σ a false ∈
        {σ : B → Bool | ∀ x ∈ insert a T, σ x = false}} = {σ | ∀ x ∈ T, σ x = false} := by
      ext σ
      simp only [Set.mem_ofPred_eq, mem_insert, forall_eq_or_imp, Function.update_self, true_and]
      refine forall₂_congr fun x hx => ?_
      rw [Function.update_of_ne (fun h : x = a => ha (h ▸ hx))]
    rw [h1, h2, bernProd_empty, ih]
    ring

/-- Pascal's rule for the binomial weights. -/
theorem binomWeight_succ_succ (m k : ℕ) (θ : ℝ) :
    Atom.binomWeight (m + 1) θ (k + 1) =
      θ * Atom.binomWeight m θ k + (1 - θ) * Atom.binomWeight m θ (k + 1) := by
  unfold Atom.binomWeight
  rw [Nat.choose_succ_succ']
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨d, rfl⟩ : ∃ d, m = k + 1 + d := ⟨m - (k + 1), by omega⟩
    rw [show k + 1 + d + 1 - (k + 1) = d + 1 by omega, show k + 1 + d - k = d + 1 by omega,
      show k + 1 + d - (k + 1) = d by omega]
    push_cast
    ring
  · rw [Nat.choose_succ_self, Nat.sub_self, Nat.sub_self]
    simp only [Nat.cast_zero, add_zero, pow_zero, mul_one, zero_mul, mul_zero]
    ring
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : m < k + 1)]
    simp

/-- The number of `true` bits on `T` is binomial with `#T` trials. -/
theorem bernProd_card_filter_eq (θ : ℝ) (T : Finset B) (k : ℕ) :
    bernProd θ {σ | #(T.filter fun x => σ x = true) = k} = Atom.binomWeight #T θ k := by
  induction T using Finset.induction_on generalizing k with
  | empty =>
    rcases k with _ | k
    · simp [bernProd_univ, Atom.binomWeight]
    · simp [bernProd_empty, Atom.binomWeight]
  | insert a T ha ih =>
    have hc : ∀ (σ : B → Bool) (b : Bool),
        #((insert a T).filter fun x => Function.update σ a b x = true) =
          #(T.filter fun x => σ x = true) + if b then 1 else 0 := by
      intro σ b
      have hT : (T.filter fun x => Function.update σ a b x = true) =
          T.filter fun x => σ x = true :=
        filter_congr fun x hx => by rw [Function.update_of_ne (fun h : x = a => ha (h ▸ hx))]
      rw [filter_insert, Function.update_self]
      cases b
      · simp [hT]
      · simp only [ite_true]
        rw [card_insert_of_notMem (fun h => ha (mem_filter.mp h).1), hT]
    rw [bernProd_split θ _ a, card_insert_of_notMem ha]
    simp only [Set.mem_ofPred_eq, hc, ite_true, Bool.false_eq_true, ite_false, add_zero]
    rcases k with _ | k
    · have h0 : {σ : B → Bool | #(T.filter fun x => σ x = true) + 1 = 0} = ∅ := by
        ext σ
        simp
      rw [h0, bernProd_empty, ih 0]
      unfold Atom.binomWeight
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, pow_succ]
      ring
    · have h1 : {σ : B → Bool | #(T.filter fun x => σ x = true) + 1 = k + 1} =
          {σ | #(T.filter fun x => σ x = true) = k} := by
        ext σ
        simp
      rw [h1, ih k, ih (k + 1), binomWeight_succ_succ]

/-! ### Independence of disjoint bit sets -/

/-- Events of the bits of disjoint sets are independent. -/
theorem bernProd_inter_of_disjoint {S T : Finset B} (hST : Disjoint S T) {E₁ E₂ : Set (B → Bool)}
    (h₁ : ∀ σ σ', (∀ x ∈ S, σ x = σ' x) → σ ∈ E₁ → σ' ∈ E₁)
    (h₂ : ∀ σ σ', (∀ x ∈ T, σ x = σ' x) → σ ∈ E₂ → σ' ∈ E₂) (θ : ℝ) :
    bernProd θ (E₁ ∩ E₂) = bernProd θ E₁ * bernProd θ E₂ := by
  induction T using Finset.induction_on generalizing E₂ with
  | empty =>
    by_cases hE : E₂.Nonempty
    · obtain ⟨σ₀, hσ₀⟩ := hE
      have : E₂ = Set.univ := Set.eq_univ_of_forall fun σ => h₂ σ₀ σ (by simp) hσ₀
      rw [this, Set.inter_univ, bernProd_univ, mul_one]
    · rw [Set.not_nonempty_iff_eq_empty.mp hE, Set.inter_empty, bernProd_empty, mul_zero]
  | insert a T ha ih =>
    have haS : a ∉ S := fun h => disjoint_left.mp hST h (mem_insert_self a T)
    have hST' : Disjoint S T := hST.mono_right (subset_insert a T)
    have hS : ∀ σ : B → Bool, ∀ b, ∀ x ∈ S, Function.update σ a b x = σ x := fun σ b x hx =>
      Function.update_of_ne (fun h : x = a => haS (h ▸ hx)) _ _
    have key : ∀ b, {σ | Function.update σ a b ∈ E₁ ∩ E₂} =
        E₁ ∩ {σ | Function.update σ a b ∈ E₂} := by
      intro b
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      have : Function.update σ a b ∈ E₁ ↔ σ ∈ E₁ :=
        ⟨h₁ _ _ (hS σ b), h₁ _ _ fun x hx => (hS σ b x hx).symm⟩
      rw [this]
    have hE₂ : ∀ b, ∀ σ σ' : B → Bool, (∀ x ∈ T, σ x = σ' x) →
        σ ∈ {σ : B → Bool | Function.update σ a b ∈ E₂} →
          σ' ∈ {σ : B → Bool | Function.update σ a b ∈ E₂} := by
      intro b σ σ' h hσ
      refine h₂ _ _ (fun x hx => ?_) hσ
      by_cases hxa : x = a
      · subst hxa
        simp
      · rw [Function.update_of_ne hxa, Function.update_of_ne hxa]
        exact h x ((mem_insert.mp hx).resolve_left hxa)
    rw [bernProd_split θ (E₁ ∩ E₂) a, key, key, ih hST' (hE₂ true), ih hST' (hE₂ false),
      bernProd_split θ E₂ a]
    ring

/-- The law of total probability over the values of a function `g` of the bits. -/
theorem bernProd_eq_sum_fibre {α : Type*} [DecidableEq α] (θ : ℝ) (A : Set (B → Bool))
    (g : (B → Bool) → α) :
    bernProd θ A = ∑ κ ∈ univ.image g, bernProd θ (A ∩ {σ | g σ = κ}) := by
  unfold bernProd
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single (g σ)]
  · by_cases h : σ ∈ A <;> simp [Set.indicator, h]
  · intro κ _ hκ
    have : σ ∉ A ∩ {σ | g σ = κ} := fun h => hκ h.2.symm
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (mem_image_of_mem g (mem_univ σ)) h

/-- Independence of functions of the bits on disjoint sets: if `f` depends only on the bits of
`S`, `g` only on the bits of `T`, `S` and `T` are disjoint, and every value of `f` has probability
at most `a`, then `f = g` has probability at most `a` (expose the bits of `T`). -/
theorem bernProd_eq_le_of_disjoint {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {α : Type*}
    (f g : (B → Bool) → α) (S T : Finset B) (hST : Disjoint S T)
    (hf : ∀ σ σ', (∀ x ∈ S, σ x = σ' x) → f σ = f σ')
    (hg : ∀ σ σ', (∀ x ∈ T, σ x = σ' x) → g σ = g σ') {a : ℝ}
    (ha : ∀ κ, bernProd θ {σ | f σ = κ} ≤ a) : bernProd θ {σ | f σ = g σ} ≤ a := by
  classical
  have htot := bernProd_eq_sum_fibre θ Set.univ g
  simp only [Set.univ_inter, bernProd_univ] at htot
  rw [bernProd_eq_sum_fibre θ _ g]
  calc ∑ κ ∈ univ.image g, bernProd θ ({σ | f σ = g σ} ∩ {σ | g σ = κ})
      = ∑ κ ∈ univ.image g, bernProd θ {σ | f σ = κ} * bernProd θ {σ | g σ = κ} := by
        refine sum_congr rfl fun κ _ => ?_
        have hs : {σ | f σ = g σ} ∩ {σ | g σ = κ} = {σ | f σ = κ} ∩ {σ | g σ = κ} := by
          ext σ
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1.trans h2, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1.trans h2.symm, h2⟩
        rw [hs, bernProd_inter_of_disjoint hST (fun σ σ' h hσ => (hf σ σ' h).symm.trans hσ)
          (fun σ σ' h hσ => (hg σ σ' h).symm.trans hσ) θ]
    _ ≤ ∑ κ ∈ univ.image g, a * bernProd θ {σ | g σ = κ} :=
        sum_le_sum fun κ _ => mul_le_mul_of_nonneg_right (ha κ) (bernProd_nonneg h0 h1 _)
    _ = a := by rw [← mul_sum, ← htot, mul_one]

/-- The three-block step of `seeds lem::type`: if `f₁`, `f₂` and `g` depend on the bits of
pairwise disjoint sets, every value of `f₁` and of `f₂` has probability at most `a`, and every
value `κ` of `g` allows at most two values of the pair `(f₁, f₂)`, then the pair takes an allowed
value with probability at most `2 a²`. -/
theorem bernProd_pair_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {α γ : Type*}
    (f₁ f₂ : (B → Bool) → α) (g : (B → Bool) → γ) (Φ : γ → Finset (α × α))
    (S₁ S₂ T : Finset B) (h12 : Disjoint S₁ S₂) (h1T : Disjoint S₁ T) (h2T : Disjoint S₂ T)
    (hf₁ : ∀ σ σ', (∀ x ∈ S₁, σ x = σ' x) → f₁ σ = f₁ σ')
    (hf₂ : ∀ σ σ', (∀ x ∈ S₂, σ x = σ' x) → f₂ σ = f₂ σ')
    (hg : ∀ σ σ', (∀ x ∈ T, σ x = σ' x) → g σ = g σ') (hΦ : ∀ κ, #(Φ κ) ≤ 2) {a : ℝ}
    (ha₁ : ∀ κ, bernProd θ {σ | f₁ σ = κ} ≤ a) (ha₂ : ∀ κ, bernProd θ {σ | f₂ σ = κ} ≤ a) :
    bernProd θ {σ | (f₁ σ, f₂ σ) ∈ Φ (g σ)} ≤ 2 * a ^ 2 := by
  classical
  have ha0 : 0 ≤ a := (bernProd_nonneg h0 h1 _).trans (ha₁ (f₁ fun _ => false))
  have htot := bernProd_eq_sum_fibre θ Set.univ g
  simp only [Set.univ_inter, bernProd_univ] at htot
  have hpair : ∀ q : α × α, bernProd θ ({σ | f₁ σ = q.1} ∩ {σ | f₂ σ = q.2}) ≤ a ^ 2 := by
    intro q
    rw [bernProd_inter_of_disjoint h12 (fun σ σ' h hσ => (hf₁ σ σ' h).symm.trans hσ)
      (fun σ σ' h hσ => (hf₂ σ σ' h).symm.trans hσ) θ, sq]
    exact mul_le_mul (ha₁ _) (ha₂ _) (bernProd_nonneg h0 h1 _) ha0
  have hΦle : ∀ κ, bernProd θ {σ | (f₁ σ, f₂ σ) ∈ Φ κ} ≤ 2 * a ^ 2 := by
    intro κ
    have hsub : {σ | (f₁ σ, f₂ σ) ∈ Φ κ} ⊆
        ⋃ q ∈ Φ κ, ({σ | f₁ σ = q.1} ∩ {σ | f₂ σ = q.2}) := by
      intro σ hσ
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨_, hσ, rfl, rfl⟩
    refine (bernProd_mono h0 h1 hsub).trans ((bernProd_biUnion_le h0 h1 _ _).trans ?_)
    refine (sum_le_sum fun q _ => hpair q).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have : ((#(Φ κ) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hΦ κ
    nlinarith [sq_nonneg a]
  have hS : Disjoint (S₁ ∪ S₂) T := disjoint_union_left.mpr ⟨h1T, h2T⟩
  rw [bernProd_eq_sum_fibre θ _ g]
  calc ∑ κ ∈ univ.image g, bernProd θ ({σ | (f₁ σ, f₂ σ) ∈ Φ (g σ)} ∩ {σ | g σ = κ})
      = ∑ κ ∈ univ.image g,
          bernProd θ {σ | (f₁ σ, f₂ σ) ∈ Φ κ} * bernProd θ {σ | g σ = κ} := by
        refine sum_congr rfl fun κ _ => ?_
        have hs : {σ | (f₁ σ, f₂ σ) ∈ Φ (g σ)} ∩ {σ | g σ = κ} =
            {σ | (f₁ σ, f₂ σ) ∈ Φ κ} ∩ {σ | g σ = κ} := by
          ext σ
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h2 ▸ h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h2 ▸ h1, h2⟩
        refine hs ▸ bernProd_inter_of_disjoint hS (fun σ σ' h hσ => ?_)
          (fun σ σ' h hσ => (hg σ σ' h).symm.trans hσ) θ
        have e1 := hf₁ σ σ' fun x hx => h x (mem_union_left _ hx)
        have e2 := hf₂ σ σ' fun x hx => h x (mem_union_right _ hx)
        simp only [Set.mem_ofPred_eq] at hσ ⊢
        rwa [← e1, ← e2]
    _ ≤ ∑ κ ∈ univ.image g, 2 * a ^ 2 * bernProd θ {σ | g σ = κ} :=
        sum_le_sum fun κ _ => mul_le_mul_of_nonneg_right (hΦle κ) (bernProd_nonneg h0 h1 _)
    _ = 2 * a ^ 2 := by rw [← mul_sum, ← htot, mul_one]

end Bern

end GraphLinear.Seeds
