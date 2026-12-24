import GraphLinear.Canon.Action
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Canonical labelling, invariance and equivariance

The notions of model def::canonical for any structure on `Fin N` with a relabelling action.
A labelling rule `c` is canonical when the relabelled structure `c x • x` depends only on the
isomorphism class of `x`; the bijection `c x` itself need not be invariant. Procedures with ties
(coset representatives, equal records, tied children, periodic words) are relations: `R x π` says
that `π` is an admissible output on `x`, and `R` is canonical when all admissible outputs on
isomorphic structures give the same relabelled structure. Invariance of values, colourings,
orders and sets and equivariance of maps are properties of rules, quantified over all
structures and all permutations. Rules computed on presentations of structures use
`IsInvariantColouringOn`, `IsInvariantOn` and `relOfPresentations`.

The combinators transfer canonicity through an invariant test (`ite`), a smaller relation
(`mono`), an injective equivariant map (`comp`) and the complement of a graph (`compl`); the
decode route proves canonicity from an invariant code. A canonical rule exists for every action
(`exists_isCanonical`): the external canonization results bound only its cost.
-/

namespace GraphLinear

variable {N : ℕ} {α β : Type*} [MulAction (Equiv.Perm (Fin N)) α]
  [MulAction (Equiv.Perm (Fin N)) β]

/-! ### Definitions -/

/-- A labelling rule `c` is canonical when the relabelled structure `c x • x` depends only on the
isomorphism class of `x`. The bijection `c x` itself need not be invariant. -/
def IsCanonical (c : α → Equiv.Perm (Fin N)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (x : α), c (σ • x) • σ • x = c x • x

/-- Canonicity on a set of structures (closed under relabelling in all uses). -/
def IsCanonicalOn (S : Set α) (c : α → Equiv.Perm (Fin N)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (x : α), x ∈ S → c (σ • x) • σ • x = c x • x

/-- The relation form: `R x π` says that `π` is an admissible output on `x` (ties, coset
representatives and presentation-dependent choices allowed). `R` is canonical when all admissible
outputs on isomorphic structures give the same relabelled structure. -/
def IsCanonicalRel (R : α → Equiv.Perm (Fin N) → Prop) : Prop :=
  ∀ (σ π π' : Equiv.Perm (Fin N)) (x : α), R x π → R (σ • x) π' → π' • σ • x = π • x

/-- A value is an isomorphism invariant. -/
def IsInvariant (N : ℕ) {α γ : Type*} [MulAction (Equiv.Perm (Fin N)) α] (t : α → γ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (x : α), t (σ • x) = t x

/-- A map between structures commutes with relabelling. -/
def IsEquivariant (N : ℕ) {α β : Type*} [MulAction (Equiv.Perm (Fin N)) α]
    [MulAction (Equiv.Perm (Fin N)) β] (F : α → β) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (x : α), F (σ • x) = σ • F x

/-- An invariant colouring rule (model def::canonical): every isomorphism carries each vertex to
a vertex of the identical colour. For graphs this is equivalent to the `≃g` form
`Refine.IsInvariantColouring` (`isInvariantColouring_iff_refine`). -/
def IsInvariantColouring {γ : Type*} (χ : α → Fin N → γ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (x : α) (v : Fin N), χ (σ • x) (σ v) = χ x v

/-- An invariant rule that orders a subset of the vertices: the order is carried along by every
isomorphism (records prop::residual needs equivariance of the order, not only of the set). -/
def IsInvariantOrder (L : α → List (Fin N)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (x : α), L (σ • x) = (L x).map σ

/-- An invariant rule that selects a set of vertices. -/
def IsInvariantSet (S : α → Finset (Fin N)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (x : α), S (σ • x) = (S x).map σ.toEmbedding

/-- A colouring computed on presentations: `obj p` is the structure presented by `p`. It is
invariant when every isomorphism between presented structures carries colours to colours. -/
def IsInvariantColouringOn {P γ : Type*} (obj : P → α) (χ : P → Fin N → γ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (p q : P) (v : Fin N), σ • obj p = obj q → χ q (σ v) = χ p v

/-- A test computed on presentations is invariant when isomorphic presented structures give
equal values. -/
def IsInvariantOn {P γ : Type*} (obj : P → α) (t : P → γ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (p q : P), σ • obj p = obj q → t p = t q

/-- The admissible outputs of a labelling rule computed on presentations. -/
def relOfPresentations {P : Type*} (obj : P → α) (c : P → Equiv.Perm (Fin N)) :
    α → Equiv.Perm (Fin N) → Prop :=
  fun x π => ∃ p, obj p = x ∧ c p = π

/-- A canonical rule computed on presentations: admissible outputs of presentations of
isomorphic structures give the same relabelled structure. -/
def IsCanonicalOnPresentations {P : Type*} (obj : P → α) (c : P → Equiv.Perm (Fin N)) :
    Prop :=
  IsCanonicalRel (relOfPresentations obj c)

/-! ### Basic facts -/

theorem isCanonical_iff_rel (c : α → Equiv.Perm (Fin N)) :
    IsCanonical c ↔ IsCanonicalRel (fun x π => π = c x) := by
  constructor
  · rintro h σ π π' x rfl rfl
    exact h σ x
  · intro h σ x
    exact h σ (c x) (c (σ • x)) x rfl rfl

theorem IsCanonical.isCanonicalOn {c : α → Equiv.Perm (Fin N)} (hc : IsCanonical c)
    (S : Set α) : IsCanonicalOn S c :=
  fun σ x _ => hc σ x

/-- Canonical copies agree exactly on isomorphic structures. -/
theorem IsCanonical.smul_eq_smul_iff {c : α → Equiv.Perm (Fin N)} (hc : IsCanonical c)
    (x y : α) : c x • x = c y • y ↔ ∃ σ : Equiv.Perm (Fin N), σ • x = y := by
  constructor
  · intro h
    refine ⟨(c y)⁻¹ * c x, ?_⟩
    rw [mul_smul, h, inv_smul_smul]
  · rintro ⟨σ, rfl⟩
    exact (hc σ x).symm

theorem IsCanonicalRel.smul_eq_of_iso {R : α → Equiv.Perm (Fin N) → Prop}
    (hR : IsCanonicalRel R) {σ π π' : Equiv.Perm (Fin N)} {x y : α} (hx : R x π) (hy : R y π')
    (h : σ • x = y) : π' • y = π • x := by
  subst h
  exact hR σ π π' x hx hy

/-- All admissible outputs on one structure give the same relabelled structure. -/
theorem IsCanonicalRel.smul_eq {R : α → Equiv.Perm (Fin N) → Prop} (hR : IsCanonicalRel R)
    {π π' : Equiv.Perm (Fin N)} {x : α} (hx : R x π) (hx' : R x π') : π' • x = π • x :=
  hR.smul_eq_of_iso hx hx' (one_smul _ x)

theorem IsInvariantColouringOn.eq_of_obj_eq {P γ : Type*} {obj : P → α} {χ : P → Fin N → γ}
    (h : IsInvariantColouringOn obj χ) {p q : P} (hpq : obj p = obj q) : χ p = χ q := by
  funext v
  have := h 1 p q v (by rw [one_smul, hpq])
  simpa using this.symm

/-- The decode route to canonicity: the output is a function of an invariant code. -/
theorem isCanonical_of_decode {γ : Type*} (c : α → Equiv.Perm (Fin N)) (code : α → γ)
    (decode : γ → α) (hcode : IsInvariant N code) (hc : ∀ x, c x • x = decode (code x)) :
    IsCanonical c := by
  intro σ x
  rw [hc, hc, hcode]

/-- The decode route, relation form. -/
theorem isCanonicalRel_of_decode {γ : Type*} (R : α → Equiv.Perm (Fin N) → Prop)
    (code : α → γ) (decode : γ → α) (hcode : IsInvariant N code)
    (hR : ∀ x π, R x π → π • x = decode (code x)) : IsCanonicalRel R := by
  intro σ π π' x hx hy
  rw [hR _ _ hy, hR _ _ hx, hcode]

/-! ### Combinators -/

/-- A branch chosen by an invariant test preserves canonicity (model def::canonical as used by
linear def::algorithm). -/
theorem IsCanonical.ite {p : α → Prop} [DecidablePred p]
    (hp : ∀ (σ : Equiv.Perm (Fin N)) (x : α), p (σ • x) ↔ p x)
    {c₁ c₂ : α → Equiv.Perm (Fin N)} (h₁ : IsCanonicalOn {x | p x} c₁)
    (h₂ : IsCanonicalOn {x | ¬ p x} c₂) :
    IsCanonical (fun x => if p x then c₁ x else c₂ x) := by
  intro σ x
  by_cases hx : p x
  · have hσx : p (σ • x) := (hp σ x).2 hx
    simp only [hx, hσx, ↓reduceIte]
    exact h₁ σ x hx
  · have hσx : ¬ p (σ • x) := fun h => hx ((hp σ x).1 h)
    simp only [hx, hσx, ↓reduceIte]
    exact h₂ σ x hx

/-- Canonicity on the image transfers along an injective equivariant map into that set. -/
theorem IsCanonicalOn.comp {F : α → β} (hF : IsEquivariant N F) (hinj : Function.Injective F)
    {S : Set β} (hS : ∀ x, F x ∈ S) {c : β → Equiv.Perm (Fin N)} (hc : IsCanonicalOn S c) :
    IsCanonical (fun x => c (F x)) := by
  have hF' : ∀ (σ : Equiv.Perm (Fin N)) (x : α), F (σ • x) = σ • F x := hF
  intro σ x
  apply hinj
  simp only [hF']
  rw [hc σ (F x) (hS x)]

/-- Canonicity transfers along an injective equivariant map (for instance the complement). -/
theorem IsCanonical.comp {F : α → β} (hF : IsEquivariant N F) (hinj : Function.Injective F)
    {c : β → Equiv.Perm (Fin N)} (hc : IsCanonical c) : IsCanonical (fun x => c (F x)) :=
  IsCanonicalOn.comp hF hinj (S := Set.univ) (fun _ => trivial) (hc.isCanonicalOn _)

/-- The complement branch of linear def::algorithm: canonizing the complement canonizes the
graph. -/
theorem IsCanonical.compl {n : ℕ} {c : Graph n → Equiv.Perm (Fin n)} (hc : IsCanonical c) :
    IsCanonical (fun G : Graph n => c Gᶜ) :=
  IsCanonical.comp (fun σ G => (smul_compl σ G).symm) compl_injective hc

/-- A relation with fewer admissible outputs is canonical when the larger one is. -/
theorem IsCanonicalRel.mono {R R' : α → Equiv.Perm (Fin N) → Prop}
    (h : ∀ x π, R x π → R' x π) (hR' : IsCanonicalRel R') : IsCanonicalRel R :=
  fun σ π π' x hx hy => hR' σ π π' x (h _ _ hx) (h _ _ hy)

/-- A branch chosen by an invariant test preserves canonicity, relation form. -/
theorem IsCanonicalRel.ite {p : α → Prop}
    (hp : ∀ (σ : Equiv.Perm (Fin N)) (x : α), p (σ • x) ↔ p x)
    {R₁ R₂ : α → Equiv.Perm (Fin N) → Prop} (h₁ : IsCanonicalRel fun x π => p x ∧ R₁ x π)
    (h₂ : IsCanonicalRel fun x π => ¬ p x ∧ R₂ x π) :
    IsCanonicalRel fun x π => (p x ∧ R₁ x π) ∨ (¬ p x ∧ R₂ x π) := by
  rintro σ π π' x (hx | hx) (hy | hy)
  · exact h₁ σ π π' x hx hy
  · exact absurd ((hp σ x).2 hx.1) hy.1
  · exact absurd ((hp σ x).1 hy.1) hx.1
  · exact h₂ σ π π' x hx hy

/-- Canonicity transfers along an injective equivariant map, relation form. -/
theorem IsCanonicalRel.comp {F : α → β} (hF : IsEquivariant N F) (hinj : Function.Injective F)
    {R : β → Equiv.Perm (Fin N) → Prop} (hR : IsCanonicalRel R) :
    IsCanonicalRel fun x π => R (F x) π := by
  intro σ π π' x hx hy
  have hF' : ∀ (τ : Equiv.Perm (Fin N)) (y : α), F (τ • y) = τ • F y := hF
  have h := hR σ π π' (F x) hx (by rwa [← hF'])
  apply hinj
  rw [hF', hF', hF', h]

/-- The complement branch, relation form. -/
theorem IsCanonicalRel.compl {n : ℕ} {R : Graph n → Equiv.Perm (Fin n) → Prop}
    (hR : IsCanonicalRel R) : IsCanonicalRel fun G π => R Gᶜ π :=
  IsCanonicalRel.comp (fun σ G => (smul_compl σ G).symm) compl_injective hR

/-! ### Existence -/

/-- A canonical labelling rule exists for every structure with a permutation action: choose a
representative in every orbit. The external canonization results only bound its cost. -/
theorem exists_isCanonical : ∃ c : α → Equiv.Perm (Fin N), IsCanonical c := by
  let rep : α → α := fun x =>
    Quotient.out (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin N)) α) x)
  have hrep : ∀ x, ∃ σ : Equiv.Perm (Fin N), σ • x = rep x := fun x =>
    Quotient.mk_out (s := MulAction.orbitRel (Equiv.Perm (Fin N)) α) x
  have hrep' : ∀ (σ : Equiv.Perm (Fin N)) (x : α), rep (σ • x) = rep x := fun σ x =>
    congrArg Quotient.out (Quotient.sound ⟨σ, rfl⟩)
  refine ⟨fun x => (hrep x).choose, fun σ x => ?_⟩
  rw [(hrep (σ • x)).choose_spec, (hrep x).choose_spec, hrep']

end GraphLinear
