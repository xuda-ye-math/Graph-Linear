import GraphLinear.Blocks.BlockChange
import GraphLinear.Components.Comps

/-!
# Components of a matrix and the walk operator of refinement lem::small

The components of a matrix inside `U` are those of its off-diagonal graph. The operator
`P = I + B[U]` of the proof of refinement lem::small maps functions constant on the cells of a
colouring to functions constant on the cells after a round on a matrix that differs from `B` by
block changes; it is symmetric on every component of `B[U]`, and the support of `Pᵏ 1_D` in a
connected component grows by a point at every step.
-/

namespace GraphLinear.Blocks

open Finset Components

variable {n : ℕ}

/-! ### Components of a matrix -/

/-- An entry one of `B` from a point of a component of `B[U]` to a point of `U` stays in the
component (the two points are equal, at a loop, or adjacent). -/
theorem mem_of_entry_of_mem_comps {B : Mat n} {U T : Finset (Fin n)}
    (hT : T ∈ comps (offDiag B) U) {x z : Fin n} (hx : x ∈ T) (hz : z ∈ U) (h : B x z = true) :
    z ∈ T := by
  by_cases hxz : x = z
  · exact hxz ▸ hx
  · exact mem_of_adj_of_mem_comps hT hx hz ((offDiag_adj B x z).2 ⟨hxz, Or.inl h⟩)

/-- The row of a point of a component of `B[U]` inside `U` lies in the component. -/
theorem rowOn_eq_of_mem_comps {B : Mat n} {U Z : Finset (Fin n)} (hZ : Z ∈ comps (offDiag B) U)
    {z : Fin n} (hz : z ∈ Z) : rowOn B U z = rowOn B Z z := by
  ext y
  rw [mem_rowOn, mem_rowOn]
  exact ⟨fun h => ⟨mem_of_entry_of_mem_comps hZ hz h.1 h.2, h.2⟩,
    fun h => ⟨subset_of_mem_comps hZ h.1, h.2⟩⟩

/-- A set that is closed under the adjacency of `G` inside `U` contains the component in `G[U]`
of each of its points. -/
theorem compAt_subset_of_closed {G : Graph n} {U W : Finset (Fin n)}
    (h : ∀ a ∈ W, ∀ b ∈ U, G.Adj a b → b ∈ W) {x : Fin n} (hx : x ∈ W) : compAt G U x ⊆ W := by
  intro y hy
  obtain ⟨p⟩ := mem_compAt_iff.1 hy
  have key : ∀ {a b : Fin n} (_ : (inducedOn G U).Walk a b), a ∈ W → b ∈ W := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj _ ih =>
      exact fun ha => ih (h _ ha _ ((inducedOn_adj G U _ _).1 hadj).2.2
        ((inducedOn_adj G U _ _).1 hadj).1)
  exact key p hx


namespace SmallProof

/-! ### The operator `P = I + B[U]` -/

/-- `f` is constant on the cells of `p` inside `U`. -/
def ConstOn (U : Finset (Fin n)) (p : Fin n → ℕ) (f : Fin n → ℚ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, p x = p y → f x = f y

theorem ConstOn.mono {U : Finset (Fin n)} {p q : Fin n → ℕ} {f : Fin n → ℚ} (h : ConstOn U q f)
    (hpq : RefinesOn U p q) : ConstOn U p f :=
  fun x hx y hy hxy => h x hx y hy (hpq x hx y hy hxy)

/-- The operator `P = I + B[U]` of the proof of lem::small, on functions on the points ("the
identity in `P` lets a walk wait"). -/
def stepB (B : Mat n) (U : Finset (Fin n)) (f : Fin n → ℚ) : Fin n → ℚ :=
  fun x => f x + ∑ z ∈ rowOn B U x, f z

/-- `Pᵏ f`. -/
def walkB (B : Mat n) (U : Finset (Fin n)) (f : Fin n → ℚ) : ℕ → Fin n → ℚ
  | 0 => f
  | k + 1 => stepB B U (walkB B U f k)

/-- The indicator vector `1_C`. -/
def ind (C : Finset (Fin n)) : Fin n → ℚ := fun z => if z ∈ C then 1 else 0

/-- The vector `q` of the proof: `q_z = 1 / w_z` if `w_z > 0`, and `0` otherwise. -/
def invOn (w : Fin n → ℚ) : Fin n → ℚ := fun z => if 0 < w z then (w z)⁻¹ else 0

/-- The first step of refinement lem::small, weighted form: for a union `D` of cells of `p` and a
function constant on the cells of `p` inside `D`, the sum over the ones of the row inside `D` is the
same for two points with equal colours after a round on `A` from `p`. -/
theorem sum_rowOn_eq_of_round_eq {A B : Mat n} {S D : Finset (Fin n)} {q p : Fin n → ℕ}
    (hAB : BlockChange S q A B) (hp : RefinesOn S p q) (hD : IsUnionOn S p D) {f : Fin n → ℚ}
    (hf : ConstOn D p f) {x x' : Fin n} (hx : x ∈ S) (hx' : x' ∈ S)
    (h : round A S p x = round A S p x') :
    ∑ z ∈ rowOn B D x, f z = ∑ z ∈ rowOn B D x', f z := by
  have key : ∀ w : Fin n, ∑ z ∈ rowOn B D w, f z =
      ∑ a ∈ D.image p, ∑ z ∈ (rowOn B D w).filter (fun z => p z = a), f z := fun w =>
    (sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem p (rowOn_subset B D w hz)) f).symm
  rw [key x, key x']
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨z₀, hz₀, rfl⟩ := mem_image.1 ha
  have hrow : ∀ w : Fin n, (rowOn B D w).filter (fun z => p z = p z₀) =
      (rowOn B S w).filter (fun z => p z = p z₀) := by
    intro w
    ext z
    simp only [mem_filter, mem_rowOn]
    constructor
    · rintro ⟨⟨hz, hb⟩, hpz⟩
      exact ⟨⟨hD.1 hz, hb⟩, hpz⟩
    · rintro ⟨⟨hz, hb⟩, hpz⟩
      exact ⟨⟨hD.2 z₀ (hD.1 hz₀) z hz hpz.symm hz₀, hb⟩, hpz⟩
  have hconst : ∀ w : Fin n, ∑ z ∈ (rowOn B D w).filter (fun z => p z = p z₀), f z =
      #((rowOn B D w).filter (fun z => p z = p z₀)) • f z₀ := fun w =>
    (sum_congr rfl fun z hz => by
      rw [mem_filter, mem_rowOn] at hz
      exact hf z hz.1.1 z₀ hz₀ hz.2).trans (sum_const _)
  rw [hconst x, hconst x', hrow x, hrow x',
    card_rowOn_cell_eq_of_blockChange hAB hp hx hx' h (p z₀)]

/-- **refinement lem::small, the operator**: "a function constant on these cells is taken by
`P = I + B[U]` to one constant on the next cells". -/
theorem stepB_constOn {A B : Mat n} {S U : Finset (Fin n)} {q p : Fin n → ℕ}
    (hAB : BlockChange S q A B) (hp : RefinesOn S p q) (hU : IsUnionOn S p U) {f : Fin n → ℚ}
    (hf : ConstOn U p f) : ConstOn U (round A S p) (stepB B U f) := by
  intro x hx y hy hxy
  show f x + ∑ z ∈ rowOn B U x, f z = f y + ∑ z ∈ rowOn B U y, f z
  rw [hf x hx y hy (round_refinesOn A S p x (hU.1 hx) y (hU.1 hy) hxy),
    sum_rowOn_eq_of_round_eq hAB hp hU hf (hU.1 hx) (hU.1 hy) hxy]

/-- The operator iterated: `Pᵏ` takes functions constant on the cells of `Q_i` inside `U` to
functions constant on the cells of `Q_{i+k}`. -/
theorem walkB_constOn {A B : Mat n} {S U : Finset (Fin n)} {c : Fin n → ℕ}
    (hAB : BlockChange S c A B) (hU : IsUnionOn S c U) {f : Fin n → ℚ} {i : ℕ}
    (hf : ConstOn U (roundsOn A S c i) f) (k : ℕ) :
    ConstOn U (roundsOn A S c (i + k)) (walkB B U f k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    exact stepB_constOn hAB (roundsOn_refinesOn A S c (Nat.zero_le _)) (hU.roundsOn A _) ih

/-- The indicator of a cell is constant on the cells. -/
theorem ind_cellOn_constOn {S U : Finset (Fin n)} (hU : U ⊆ S) (p : Fin n → ℕ) (v : Fin n) :
    ConstOn U p (ind (cellOn S p v)) := by
  intro x hx y hy hxy
  have hiff : x ∈ cellOn S p v ↔ y ∈ cellOn S p v := by
    rw [mem_cellOn, mem_cellOn, hxy]
    exact ⟨fun h => ⟨hU hy, h.2⟩, fun h => ⟨hU hx, h.2⟩⟩
  simp only [ind, hiff]

theorem constOn_invOn {U : Finset (Fin n)} {p : Fin n → ℕ} {w : Fin n → ℚ} (h : ConstOn U p w) :
    ConstOn U p (invOn w) := fun x hx y hy hxy => by
  simp only [invOn, h x hx y hy hxy]


/-! ### Symmetry of `P` on a component -/

/-- `P = I + B[U]` is symmetric and preserves every component of `B[U]`. -/
theorem sum_mul_stepB {B : Mat n} {U Z : Finset (Fin n)} (hB : IsSymmOn B U)
    (hZ : Z ∈ comps (offDiag B) U) (f g : Fin n → ℚ) :
    ∑ z ∈ Z, f z * stepB B U g z = ∑ z ∈ Z, stepB B U f z * g z := by
  have hZU := subset_of_mem_comps hZ
  have e1 : ∀ z ∈ Z, f z * stepB B U g z =
      f z * g z + ∑ y ∈ Z, if B z y = true then f z * g y else 0 := by
    intro z hz
    show f z * (g z + ∑ y ∈ rowOn B U z, g y) = _
    rw [mul_add, rowOn_eq_of_mem_comps hZ hz, rowOn, sum_filter, mul_sum]
    simp only [mul_ite, mul_zero]
  have e2 : ∀ z ∈ Z, stepB B U f z * g z =
      f z * g z + ∑ y ∈ Z, if B z y = true then f y * g z else 0 := by
    intro z hz
    show (f z + ∑ y ∈ rowOn B U z, f y) * g z = _
    rw [add_mul, rowOn_eq_of_mem_comps hZ hz, rowOn, sum_filter, sum_mul]
    simp only [ite_mul, zero_mul]
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_add_distrib, sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  rw [hB z (hZU hz) y (hZU hy)]

theorem walkB_stepB (B : Mat n) (U : Finset (Fin n)) (f : Fin n → ℚ) (k : ℕ) :
    walkB B U (stepB B U f) k = stepB B U (walkB B U f k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show stepB B U (walkB B U (stepB B U f) k) = stepB B U (stepB B U (walkB B U f k))
    rw [ih]

/-- `Pᵏ` is symmetric on every component of `B[U]`. -/
theorem sum_mul_walkB {B : Mat n} {U Z : Finset (Fin n)} (hB : IsSymmOn B U)
    (hZ : Z ∈ comps (offDiag B) U) (k : ℕ) (f g : Fin n → ℚ) :
    ∑ z ∈ Z, f z * walkB B U g k z = ∑ z ∈ Z, walkB B U f k z * g z := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    show ∑ z ∈ Z, f z * stepB B U (walkB B U g k) z =
      ∑ z ∈ Z, stepB B U (walkB B U f k) z * g z
    rw [sum_mul_stepB hB hZ f (walkB B U g k), ← walkB_stepB]
    exact ih (stepB B U f)

/-- **refinement lem::small, the count of a component**: with `w = Pᵗ 1_C`, `q = 1 / w` on the
support of `w` and `φ = Pᵗ q`, for every component `Z` of `B[U]`: `∑_{z ∈ C ∩ Z} φ_z = ∑_{z ∈ Z} w_z
q_z = #{z ∈ Z : w_z > 0}`. -/
theorem sum_inter_walkB_invOn {B : Mat n} {U Z : Finset (Fin n)} (hB : IsSymmOn B U)
    (hZ : Z ∈ comps (offDiag B) U) (C : Finset (Fin n)) (t : ℕ) :
    ∑ z ∈ C ∩ Z, walkB B U (invOn (walkB B U (ind C) t)) t z =
      (#(Z.filter fun z => 0 < walkB B U (ind C) t z) : ℚ) := by
  have h1 : ∑ z ∈ C ∩ Z, walkB B U (invOn (walkB B U (ind C) t)) t z =
      ∑ z ∈ Z, ind C z * walkB B U (invOn (walkB B U (ind C) t)) t z := by
    rw [inter_comm, ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    simp only [ind]
    split_ifs <;> simp
  rw [h1, sum_mul_walkB hB hZ t (ind C) _, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [invOn]
  split_ifs with h
  · rw [mul_inv_cancel₀ h.ne']
    simp
  · simp

/-! ### Growth -/

theorem ind_nonneg (C : Finset (Fin n)) (z : Fin n) : 0 ≤ ind C z := by
  unfold ind
  split_ifs <;> norm_num

theorem stepB_nonneg {B : Mat n} {U : Finset (Fin n)} {f : Fin n → ℚ} (hf : ∀ z, 0 ≤ f z)
    (z : Fin n) : 0 ≤ stepB B U f z :=
  add_nonneg (hf z) (sum_nonneg fun y _ => hf y)

theorem walkB_nonneg {B : Mat n} {U : Finset (Fin n)} {f : Fin n → ℚ} (hf : ∀ z, 0 ≤ f z)
    (k : ℕ) : ∀ z, 0 ≤ walkB B U f k z := by
  induction k with
  | zero => exact hf
  | succ k ih => exact stepB_nonneg ih

/-- "The identity in `P` lets a walk wait." -/
theorem stepB_pos_of_pos {B : Mat n} {U : Finset (Fin n)} {f : Fin n → ℚ} (hf : ∀ z, 0 ≤ f z)
    {z : Fin n} (h : 0 < f z) : 0 < stepB B U f z :=
  add_pos_of_pos_of_nonneg h (sum_nonneg fun y _ => hf y)

theorem stepB_pos_of_entry {B : Mat n} {U : Finset (Fin n)} {f : Fin n → ℚ} (hf : ∀ z, 0 ≤ f z)
    {x z : Fin n} (hz : z ∈ U) (hxz : B x z = true) (h : 0 < f z) : 0 < stepB B U f x :=
  add_pos_of_nonneg_of_pos (hf x)
    (sum_pos' (fun y _ => hf y) ⟨z, mem_rowOn.2 ⟨hz, hxz⟩, h⟩)

/-- `Pᵏ f` vanishes on every component of `B[U]` on which `f` vanishes (`P` is block diagonal). -/
theorem walkB_eq_zero {B : Mat n} {U Z : Finset (Fin n)} (hZ : Z ∈ comps (offDiag B) U)
    {f : Fin n → ℚ} (hf : ∀ z ∈ Z, f z = 0) (k : ℕ) : ∀ z ∈ Z, walkB B U f k z = 0 := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro z hz
    show walkB B U f k z + ∑ y ∈ rowOn B U z, walkB B U f k y = 0
    rw [ih z hz, zero_add]
    exact sum_eq_zero fun y hy =>
      ih y (mem_of_entry_of_mem_comps hZ hz (mem_rowOn.1 hy).1 (mem_rowOn.1 hy).2)

/-- **refinement lem::small, the growth lemma**: in a component `Z` of `B[U]` that meets
`D`, the vector `Pᵏ 1_D` is positive at at least `min(|Z|, k + 1)` points ("in `Y` it is at least
`min(|Y|, t + 1)`, as the starting half is nonempty"): the support contains `D ∩ Z`, never
shrinks, and grows by a point at every step until it is all of `Z`, because `Z` is connected. -/
theorem card_pos_walkB_ge {B : Mat n} {U Z : Finset (Fin n)} (hB : IsSymmOn B U)
    (hZ : Z ∈ comps (offDiag B) U) {D : Finset (Fin n)} (hD : (D ∩ Z).Nonempty) (k : ℕ) :
    min #Z (k + 1) ≤ #(Z.filter fun z => 0 < walkB B U (ind D) k z) := by
  have hZU := subset_of_mem_comps hZ
  obtain ⟨z₀, hz₀⟩ := hD
  have hZpos : 0 < #Z := card_pos.2 ⟨z₀, (mem_inter.1 hz₀).2⟩
  induction k with
  | zero =>
    have h0 : 0 < #(Z.filter fun z => 0 < walkB B U (ind D) 0 z) :=
      card_pos.2 ⟨z₀, mem_filter.2 ⟨(mem_inter.1 hz₀).2, by
        show 0 < ind D z₀
        unfold ind
        rw [ite_eq_left (mem_inter.1 hz₀).1]
        exact one_pos⟩⟩
    omega
  | succ k ih =>
    have hnn := walkB_nonneg (B := B) (U := U) (ind_nonneg D) k
    have hsub : (Z.filter fun z => 0 < walkB B U (ind D) k z) ⊆
        Z.filter fun z => 0 < walkB B U (ind D) (k + 1) z := fun z hz => by
      rw [mem_filter] at hz ⊢
      exact ⟨hz.1, stepB_pos_of_pos hnn hz.2⟩
    by_cases hall : (Z.filter fun z => 0 < walkB B U (ind D) k z) = Z
    · have h1 := card_le_card hsub
      rw [hall] at h1
      omega
    · have hne : (Z.filter fun z => 0 < walkB B U (ind D) k z).Nonempty :=
        card_pos.1 (by omega)
      obtain ⟨a, ha⟩ := hne
      rw [filter_eq_self] at hall
      push Not at hall
      obtain ⟨b, hbZ, hb⟩ := hall
      rw [mem_filter] at ha
      obtain ⟨p⟩ := (connectedOn_of_mem_comps hZ).2 a ha.1 b hbZ
      obtain ⟨d, -, hd1, hd2⟩ :=
        p.exists_boundary_dart {z | 0 < walkB B U (ind D) k z} ha.2 (not_lt.2 hb)
      have hadj := (inducedOn_adj (offDiag B) Z d.fst d.snd).1 d.adj
      have hentry : B d.snd d.fst = true := by
        rcases ((offDiag_adj B d.fst d.snd).1 hadj.1).2 with h | h
        · rw [hB d.snd (hZU hadj.2.2) d.fst (hZU hadj.2.1)]
          exact h
        · exact h
      have hnew : d.snd ∈ Z.filter fun z => 0 < walkB B U (ind D) (k + 1) z :=
        mem_filter.2 ⟨hadj.2.2, stepB_pos_of_entry hnn (hZU hadj.2.1) hentry hd1⟩
      have hlt : #(Z.filter fun z => 0 < walkB B U (ind D) k z) <
          #(Z.filter fun z => 0 < walkB B U (ind D) (k + 1) z) :=
        card_lt_card ((ssubset_iff_of_subset hsub).2
          ⟨d.snd, hnew, fun h => hd2 (mem_filter.1 h).2⟩)
      omega

end SmallProof

end GraphLinear.Blocks
