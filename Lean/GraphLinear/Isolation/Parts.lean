import GraphLinear.Blocks.Matrix
import GraphLinear.Components.Comps
import GraphLinear.Samples.Basic
import GraphLinear.Scales

/-!
# Isolation: the parts of the third sample

`isolation def::parts` for a zero-one matrix `B` symmetric on an active set `V`, a colouring `q`
and the third sample `M`: the covered set `T = M ∪ N_B(M)` (`covered`), its complement
`U = V \ T` (`uncovered`), the colourings `Q_*` (`IsStar`, with the concrete `star`), the family
`𝒞` of the cells of `Q_*` inside `T` (`coveredCells`) and the orders `b_x` of the components of
`B[U]` (`bOf`). Only the marks inside `V` count.

The first half of `isolation lem::third` holds for every realization of the sample: every cell
of `𝒞` has at most `1 + Δ` points and `∑_{C ∈ 𝒞} |C| f_a(|C|) ≤ n f_a(1) + ∑_v f_{a+1}(d_B(v))`
(`third_cells`, steps T1 and T2).
-/

namespace GraphLinear

open Finset

namespace Isolation

open Blocks Samples Components Scales

variable {n : ℕ}

/-! ### `isolation def::parts` -/

/-- `isolation def::parts`: the set `T = M₃ ∪ N_B(M₃)` of the active points covered by the
third sample: the marked points and the points with a marked `B`-neighbour. Only the marks
inside `V` count. -/
def covered (B : Mat n) (V : Finset (Fin n)) (M : Sample n) : Finset (Fin n) :=
  V.filter fun x => M x = true ∨ ∃ v ∈ V, M v = true ∧ B x v = true

/-- `isolation def::parts`: `U = V \ T`. -/
def uncovered (B : Mat n) (V : Finset (Fin n)) (M : Sample n) : Finset (Fin n) :=
  V \ covered B V M

/-- `isolation def::parts`: `qs` is a colouring `Q_*` for `(q, M₃)`: two active points have the
same colour iff they have the same colour in `q`, neither is a mark (unless they are equal), and
they have the same `B`-adjacency to every mark. (In `isolation def::parts`, `q = Q₁⁺⁺`.) -/
def IsStar (B : Mat n) (V : Finset (Fin n)) (M : Sample n) (q qs : Fin n → ℕ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, qs x = qs y ↔
    (q x = q y ∧ (M x = true ∨ M y = true → x = y) ∧ ∀ v ∈ V, M v = true → B x v = B y v)

/-- A concrete `Q_*`: the code of `(q x, the mark x itself, the marked neighbours of x)`. -/
def star (B : Mat n) (V : Finset (Fin n)) (M : Sample n) (q : Fin n → ℕ) (x : Fin n) : ℕ :=
  Encodable.encode
    (q x, (if M x = true then some x else none : Option (Fin n)),
      V.filter fun v => M v = true ∧ B x v = true)

/-- `isolation def::parts`: the family `𝒞` of the cells of `qs` inside `T`. -/
def coveredCells (B : Mat n) (V : Finset (Fin n)) (M : Sample n) (qs : Fin n → ℕ) :
    Finset (Finset (Fin n)) :=
  (covered B V M).image (cellOn V qs)

/-- `isolation def::parts`: `b_x`, the order of the component of `x` in `B[U]` for `x ∈ U`, and
`0` for the other points. (Components ignore loops: `Blocks.offDiag`.) -/
noncomputable def bOf (B : Mat n) (V : Finset (Fin n)) (M : Sample n) (x : Fin n) : ℕ :=
  if x ∈ uncovered B V M then #(compAt (offDiag B) (uncovered B V M) x) else 0

/-! ### The cells inside `T` -/

section Parts

variable {B : Mat n} {V : Finset (Fin n)} {M : Sample n} {q qs : Fin n → ℕ}

/-- A point is covered iff it is active and a mark or has a marked neighbour. -/
theorem mem_covered {x : Fin n} :
    x ∈ covered B V M ↔ x ∈ V ∧ (M x = true ∨ ∃ v ∈ V, M v = true ∧ B x v = true) :=
  mem_filter

/-- `T ⊆ V`. -/
theorem covered_subset (B : Mat n) (V : Finset (Fin n)) (M : Sample n) : covered B V M ⊆ V :=
  filter_subset _ _

/-- `U ⊆ V`. -/
theorem uncovered_subset (B : Mat n) (V : Finset (Fin n)) (M : Sample n) :
    uncovered B V M ⊆ V :=
  sdiff_subset

/-- A point is uncovered iff it is no mark and has no marked neighbour. -/
theorem mem_uncovered {x : Fin n} :
    x ∈ uncovered B V M ↔ x ∈ V ∧ M x = false ∧ ∀ v ∈ V, M v = true → B x v = false := by
  rw [uncovered, mem_sdiff, mem_covered]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_, fun v hv hM => ?_⟩
    · cases hMx : M x
      · rfl
      · exact absurd ⟨hx, Or.inl hMx⟩ h
    · cases hB : B x v
      · rfl
      · exact absurd ⟨hx, Or.inr ⟨v, hv, hM, hB⟩⟩ h
  · rintro ⟨hx, hM, h⟩
    refine ⟨hx, ?_⟩
    rintro ⟨-, h' | ⟨v, hv, hMv, hB⟩⟩
    · rw [hM] at h'
      exact Bool.false_ne_true h'
    · rw [h v hv hMv] at hB
      exact Bool.false_ne_true hB

/-- `isolation def::parts`: the concrete colouring `star` is a `Q_*`. -/
theorem isStar_star (B : Mat n) (V : Finset (Fin n)) (M : Sample n) (q : Fin n → ℕ) :
    IsStar B V M q (star B V M q) := by
  intro x hx y hy
  unfold star
  rw [Encodable.encode_inj, Prod.mk.injEq, Prod.mk.injEq]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · by_cases hMx : M x = true <;> by_cases hMy : M y = true <;> simp [hMx, hMy]
    · rintro rfl
      exact hMy hMx
    · rintro rfl
      exact hMx hMy
  · rw [Finset.ext_iff]
    constructor
    · intro h v hv hMv
      have := h v
      simp only [mem_filter, hv, hMv, true_and] at this
      cases hBx : B x v <;> cases hBy : B y v <;> simp_all
    · intro h v
      simp only [mem_filter]
      constructor
      · rintro ⟨hv, hMv, hB⟩
        exact ⟨hv, hMv, by rw [← h v hv hMv]; exact hB⟩
      · rintro ⟨hv, hMv, hB⟩
        exact ⟨hv, hMv, by rw [h v hv hMv]; exact hB⟩

/-- `isolation def::parts`: `T` is a union of cells of `Q_*`. -/
theorem covered_isUnionOn (hs : IsStar B V M q qs) : IsUnionOn V qs (covered B V M) := by
  refine ⟨covered_subset B V M, fun x hx y hy hxy hxT => ?_⟩
  obtain ⟨-, hMx, hadj⟩ := (hs x hx y hy).1 hxy
  rw [mem_covered] at hxT ⊢
  refine ⟨hy, ?_⟩
  rcases hxT.2 with h | ⟨v, hv, hMv, hB⟩
  · rw [← hMx (Or.inl h)]
    exact Or.inl h
  · exact Or.inr ⟨v, hv, hMv, by rw [← hadj v hv hMv]; exact hB⟩

/-- `isolation def::parts`: `U` is a union of cells of `Q_*`. -/
theorem uncovered_isUnionOn (hs : IsStar B V M q qs) : IsUnionOn V qs (uncovered B V M) :=
  (covered_isUnionOn hs).sdiff

/-- The members of `𝒞` are the cells of the covered points. -/
theorem mem_coveredCells {C : Finset (Fin n)} :
    C ∈ coveredCells B V M qs ↔ ∃ x ∈ covered B V M, cellOn V qs x = C :=
  mem_image

/-- The members of `𝒞` are cells of `qs` (the form that `fourth` asks for). -/
theorem coveredCells_cell {C : Finset (Fin n)} (hC : C ∈ coveredCells B V M qs) :
    ∃ x ∈ V, C = cellOn V qs x := by
  obtain ⟨x, hx, rfl⟩ := mem_coveredCells.1 hC
  exact ⟨x, covered_subset B V M hx, rfl⟩

/-- The members of `𝒞` lie inside `T`. -/
theorem coveredCells_subset (hs : IsStar B V M q qs) {C : Finset (Fin n)}
    (hC : C ∈ coveredCells B V M qs) : C ⊆ covered B V M := by
  obtain ⟨x, hx, rfl⟩ := mem_coveredCells.1 hC
  exact (covered_isUnionOn hs).cellOn_subset hx

/-- `lem::third`, step T1 (marks): the cell of a mark is a singleton. -/
theorem cellOn_of_mark (hs : IsStar B V M q qs) {x : Fin n} (hx : x ∈ V) (hM : M x = true) :
    cellOn V qs x = {x} := by
  ext z
  rw [mem_cellOn, mem_singleton]
  constructor
  · rintro ⟨hz, hzx⟩
    exact ((hs z hz x hx).1 hzx).2.1 (Or.inr hM)
  · rintro rfl
    exact ⟨hx, rfl⟩

/-- `lem::third`, step T1: the cell of a point with a marked neighbour `v` lies in the
neighbourhood of `v` ("each nonsingleton in `𝒞` lies in the neighbourhood of some one mark"). -/
theorem cellOn_subset_colOn (hs : IsStar B V M q qs) {x v : Fin n} (hx : x ∈ V) (hv : v ∈ V)
    (hM : M v = true) (hB : B x v = true) : cellOn V qs x ⊆ colOn B V v := by
  intro z hz
  rw [mem_cellOn] at hz
  rw [mem_colOn]
  exact ⟨hz.1, by rw [((hs z hz.1 x hx).1 hz.2).2.2 v hv hM]; exact hB⟩

/-- `lem::third`, step T1: a cell inside `T` has at most `max 1 Δ(B)` points. -/
theorem card_cellOn_le (hB : IsSymmOn B V) (hs : IsStar B V M q qs) {Δ : ℕ}
    (hΔ : ∀ x ∈ V, mdegOn B V x ≤ Δ) {x : Fin n} (hx : x ∈ covered B V M) :
    #(cellOn V qs x) ≤ 1 + Δ := by
  obtain ⟨hxV, h | ⟨v, hv, hMv, hBv⟩⟩ := mem_covered.1 hx
  · rw [cellOn_of_mark hs hxV h, card_singleton]
    exact Nat.le_add_right 1 Δ
  · refine (card_le_card (cellOn_subset_colOn hs hxV hv hMv hBv)).trans ?_
    rw [colOn_eq_rowOn hB hv]
    exact (hΔ v hv).trans (Nat.le_add_left Δ 1)

/-- The cost of the cells of `𝒞`, counted point by point (`T` is the disjoint union of the
cells of `𝒞`). -/
theorem sum_coveredCells_eq (hs : IsStar B V M q qs) (F : ℕ → ℕ) :
    ∑ C ∈ coveredCells B V M qs, #C * F #C = ∑ x ∈ covered B V M, F #(cellOn V qs x) := by
  rw [coveredCells, ← sum_fiberwise_of_maps_to (g := cellOn V qs)
    (fun x hx => mem_image_of_mem _ hx)]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hC
  have hfil : (covered B V M).filter (fun x => cellOn V qs x = cellOn V qs x₀) =
      cellOn V qs x₀ := by
    ext z
    rw [mem_filter]
    constructor
    · rintro ⟨hz, h⟩
      rw [← h]
      exact self_mem_cellOn qs (covered_subset B V M hz)
    · intro hz
      exact ⟨(covered_isUnionOn hs).cellOn_subset hx₀ hz, cellOn_congr (mem_cellOn.1 hz).2⟩
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2] :
      ∀ x ∈ (covered B V M).filter (fun x => cellOn V qs x = cellOn V qs x₀),
        F #(cellOn V qs x) = F #(cellOn V qs x₀)),
    sum_const, hfil, smul_eq_mul]

/-- `lem::third`, step T2: the cells of `𝒞` cost at most `|V| f_a(1)` (the singletons of the
marks) plus `d_B(v) f_a(d_B(v))` for every vertex `v` (the disjoint cells assigned to the mark
`v` lie in its neighbourhood). -/
theorem sum_coveredCells_le (a j : ℕ) (hB : IsSymmOn B V) (hs : IsStar B V M q qs) :
    ∑ C ∈ coveredCells B V M qs, #C * f a j #C ≤
      #V * f a j 1 + ∑ v ∈ V, mdegOn B V v * f a j (mdegOn B V v) := by
  classical
  rw [sum_coveredCells_eq hs]
  -- the mark that a covered point without a mark is assigned to
  let vOf : Fin n → Fin n := fun x =>
    if h : ∃ v ∈ V, M v = true ∧ B x v = true then h.choose else x
  have hvOf : ∀ x, (∃ v ∈ V, M v = true ∧ B x v = true) →
      vOf x ∈ V ∧ M (vOf x) = true ∧ B x (vOf x) = true := by
    intro x h
    have := h.choose_spec
    have e : vOf x = h.choose := dite_eq_left h
    rw [e]
    exact this
  have hterm : ∀ x ∈ covered B V M, f a j #(cellOn V qs x) ≤
      (if M x = true then f a j 1 else 0) +
        (if M x = true then 0 else f a j (mdegOn B V (vOf x))) := by
    intro x hx
    obtain ⟨hxV, h⟩ := mem_covered.1 hx
    by_cases hMx : M x = true
    · rw [ite_eq_left hMx, ite_eq_left hMx, add_zero, cellOn_of_mark hs hxV hMx,
        card_singleton]
    · rw [ite_eq_right hMx, ite_eq_right hMx, zero_add]
      have h' : ∃ v ∈ V, M v = true ∧ B x v = true := h.resolve_left hMx
      obtain ⟨hv, hMv, hBv⟩ := hvOf x h'
      refine f_mono a j ((card_le_card (cellOn_subset_colOn hs hxV hv hMv hBv)).trans ?_)
      rw [colOn_eq_rowOn hB hv]
      exact le_rfl
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · calc ∑ x ∈ covered B V M, (if M x = true then f a j 1 else 0)
        ≤ ∑ _x ∈ covered B V M, f a j 1 := sum_le_sum fun x _ => by split_ifs <;> simp
      _ = #(covered B V M) * f a j 1 := by rw [sum_const, smul_eq_mul]
      _ ≤ #V * f a j 1 := Nat.mul_le_mul_right _ (card_le_card (covered_subset B V M))
  · -- group the unmarked covered points by their mark
    set T' := (covered B V M).filter fun x => ¬ M x = true with hT'
    have h1 : ∑ x ∈ covered B V M, (if M x = true then 0 else f a j (mdegOn B V (vOf x))) =
        ∑ x ∈ T', f a j (mdegOn B V (vOf x)) := by
      rw [hT', sum_filter]
      exact sum_congr rfl fun x _ => by by_cases h : M x = true <;> simp [h]
    have hmaps : ∀ x ∈ T', vOf x ∈ V := by
      intro x hx
      obtain ⟨hxT, hMx⟩ := mem_filter.1 hx
      exact (hvOf x ((mem_covered.1 hxT).2.resolve_left hMx)).1
    rw [h1, ← sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun v hv => ?_
    have hsub : T'.filter (fun x => vOf x = v) ⊆ colOn B V v := by
      intro x hx
      obtain ⟨hxT', hxv⟩ := mem_filter.1 hx
      obtain ⟨hxT, hMx⟩ := mem_filter.1 hxT'
      have := (hvOf x ((mem_covered.1 hxT).2.resolve_left hMx)).2.2
      rw [hxv] at this
      exact mem_colOn.2 ⟨covered_subset B V M hxT, this⟩
    calc ∑ x ∈ T'.filter (fun x => vOf x = v), f a j (mdegOn B V (vOf x))
        = ∑ _x ∈ T'.filter (fun x => vOf x = v), f a j (mdegOn B V v) :=
          sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
      _ = #(T'.filter (fun x => vOf x = v)) * f a j (mdegOn B V v) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ mdegOn B V v * f a j (mdegOn B V v) := by
          refine Nat.mul_le_mul_right _ ((card_le_card hsub).trans ?_)
          rw [colOn_eq_rowOn hB hv]
          exact le_rfl

/-- `u f_a(u) ≤ f_{a+1}(u)`: a linear factor is absorbed by the coefficient. -/
theorem mul_f_le (a : ℕ) {j : ℕ} (hj : 1 ≤ j) (u : ℕ) : u * f a j u ≤ f (a + 1) j u := by
  have h := add_two_pow_mul_f_le a 1 u hj
  rw [pow_one] at h
  exact (Nat.mul_le_mul_right _ (Nat.le_add_right u 2)).trans h

/-- **`isolation lem::third`, the cells** (every realization of the third sample): for a matrix
`B` symmetric on `V` with all degrees at most `Δ` (the paper takes `Δ = 8 L`), every cell of
`Q_*` inside `T` has at most `1 + Δ` points, and
`∑_{C ∈ 𝒞} |C| f_a(|C|) ≤ n f_a(1) + ∑_v f_{a+1}(d_B(v))`. With `disparity lem::up` for the
coefficient `a + 1` (the degree form) the right side is `O_a(w)`. -/
theorem third_cells (a j : ℕ) (hj : 1 ≤ j) (B : Mat n) (V : Finset (Fin n))
    (hB : IsSymmOn B V) (M : Sample n) (q qs : Fin n → ℕ) (hs : IsStar B V M q qs) (Δ : ℕ)
    (hΔ : ∀ x ∈ V, mdegOn B V x ≤ Δ) :
    (∀ C ∈ coveredCells B V M qs, #C ≤ 1 + Δ) ∧
      ∑ C ∈ coveredCells B V M qs, #C * f a j #C ≤
        n * f a j 1 + ∑ v ∈ V, f (a + 1) j (mdegOn B V v) := by
  refine ⟨fun C hC => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_coveredCells.1 hC
    exact card_cellOn_le hB hs hΔ hx
  · refine (sum_coveredCells_le a j hB hs).trans (add_le_add ?_ ?_)
    · exact Nat.mul_le_mul_right _ (by simpa using card_le_univ V)
    · exact sum_le_sum fun v _ => mul_f_le a hj _

/-- The cells of `𝒞` are at most `|V| ≤ n`. -/
theorem card_coveredCells_le (B : Mat n) (V : Finset (Fin n)) (M : Sample n) (qs : Fin n → ℕ) :
    #(coveredCells B V M qs) ≤ n :=
  card_image_le.trans ((card_le_card (covered_subset B V M)).trans
    (by simpa using card_le_univ V))

end Parts

end Isolation

end GraphLinear
