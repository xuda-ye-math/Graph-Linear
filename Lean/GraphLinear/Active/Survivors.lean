import GraphLinear.Phases.Simulate
import GraphLinear.Blocks.Small
import GraphLinear.Components.CompSum

/-!
# Who can survive a phase

The deterministic facts of `components lem::active` inside one phase, for a matrix `A`, a first
state `s₀` of the phases and a reference matrix `B` a block change away from `A`: the snapshot of
the phase with parameter `t` refines `k ≤ t` rounds on the whole `A` (`snapshot_refinesOn`); a set
that is closed after `k ≤ t` rounds (`Closed`: a union of cells whose boundary blocks are
constant in `B`) and has at most `2 t` points leaves in the phase (`inter_subset_removedAt`); the
component of a point of a union of first cells whose component in `B` is small has at most `2 t`
points (`card_compAt_cutAt_le`, refinement lem::small); and the small survivors are counted by
the crossing ones of the cut matrix (`crossing_cutAt_le`, `card_small_survivors_le`).
-/

namespace GraphLinear

open Finset

namespace Active

open Blocks Components Phases
open scoped Classical

variable {n : ℕ}

/-! ## Components and unions of cells -/

/-- `components lem::active`, "restriction can only shrink its component": the component of a
point in the graph induced on a smaller set lies in its component on a larger set. -/
theorem compAt_mono (G : Graph n) {U U' : Finset (Fin n)} (h : U' ⊆ U) (x : Fin n) :
    compAt G U' x ⊆ compAt G U x := fun _ hy =>
  mem_compAt_iff.2 ((mem_compAt_iff.1 hy).mono (CompSum.inducedOn_mono G h))

/-- If the component of `x` in `G[U']` is smaller than its component in `G[S]`, `U' ⊆ S`, then
an edge of `G` leaves it inside `S` ("for any of its vertices to survive, this entire induced
component must have an edge to `T_t`"). -/
theorem exists_adj_of_card_compAt_lt {G : Graph n} {S U' : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ U') (h : #(compAt G U' x) < #(compAt G S x)) :
    ∃ z ∈ compAt G U' x, ∃ y ∈ S \ U', G.Adj z y := by
  by_contra hne
  have hZ := compAt_mem_comps G hx
  have hsub : compAt G S x ⊆ compAt G U' x := by
    refine compAt_subset_of_closed (fun a ha b hb hab => ?_) (mem_compAt_self G U' x)
    by_cases hbU : b ∈ U'
    · exact mem_of_adj_of_mem_comps hZ ha hbU hab
    · exact absurd ⟨a, ha, b, mem_sdiff.2 ⟨hb, hbU⟩, hab⟩ hne
  exact absurd (card_le_card hsub) (not_le.2 h)

/-- The restriction of a union of cells to a subset with a finer colouring is a union of
cells ("both `T_t` and `U` restrict to unions of active cells"). -/
theorem isUnionOn_inter {V S U : Finset (Fin n)} {c c' : Fin n → ℕ} (hU : IsUnionOn V c U)
    (hS : S ⊆ V) (h : RefinesOn S c' c) : IsUnionOn S c' (U ∩ S) :=
  ⟨inter_subset_right, fun x hx y hy hxy hxU =>
    mem_inter.2 ⟨hU.2 x (hS hx) y (hS hy) (h x hx y hy hxy) (mem_inter.1 hxU).1, hy⟩⟩

/-- A union of unions of cells is a union of cells. -/
theorem isUnionOn_biUnion {V : Finset (Fin n)} {c : Fin n → ℕ} {𝒟 : Finset (Finset (Fin n))}
    (h : ∀ C ∈ 𝒟, IsUnionOn V c C) : IsUnionOn V c (𝒟.biUnion id) := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy hxU => ?_⟩
  · obtain ⟨C, hC, hxC⟩ := mem_biUnion.1 hx
    exact (h C hC).1 hxC
  · obtain ⟨C, hC, hxC⟩ := mem_biUnion.1 hxU
    exact mem_biUnion.2 ⟨C, hC, (h C hC).2 x hx y hy hxy hxC⟩

/-! ## Closed sets and the phases -/

/-- The conclusion of `isolation lem::boundary` after `k` rounds on the whole matrix `A` from
the first colours `c`, read for the reference matrix `B`: the set `W` is a union of cells of the
colouring `F_k` after `k` rounds, and `B` is constant on every block between a cell of `F_k`
inside `W` and a cell outside it ("a homogeneous boundary"). -/
def Closed (A B : Mat n) (V : Finset (Fin n)) (c : Fin n → ℕ) (W : Finset (Fin n)) (k : ℕ) :
    Prop :=
  IsUnionOn V (roundsOn A V c k) W ∧
    ∀ x ∈ W, ∀ x' ∈ W, ∀ y ∈ V \ W, ∀ y' ∈ V \ W,
      roundsOn A V c k x = roundsOn A V c k x' → roundsOn A V c k y = roundsOn A V c k y' →
        B x y = B x' y'


section Phases

variable {A B : Mat n} {s₀ : State n}

/-- The colours of every phase refine the first colours (lem::simulate with no round). -/
theorem colAt_refinesOn_start (hA : IsSymmOn A s₀.act) (i : ℕ) :
    RefinesOn (actAt A s₀ i) (colAt A s₀ i) s₀.col :=
  simulate_le hA i 0 (Nat.zero_le _)

/-- **Step AC5, the simulation** (`components lem::simulate` with refinement lem::monotone):
the first snapshot of `Cut` in the phase with parameter `t = 2 ^ i` refines the restriction of
`k` rounds on the whole `A` from the first colours, for every `k ≤ t`. -/
theorem snapshot_refinesOn (hA : IsSymmOn A s₀.act) (i : ℕ) {k : ℕ} (hk : k ≤ 2 ^ i) :
    RefinesOn (actAt A s₀ i) (roundsAt A (stateAt A s₀ i) (2 ^ i))
      (roundsOn A s₀.act s₀.col k) :=
  simulate_le hA i (2 ^ i) (hk.trans (Nat.le_add_left _ _))

/-- Step AC2 inside a phase: `A` and `B` differ by block changes on the colours of every
phase. -/
theorem blockChange_actAt (hA : IsSymmOn A s₀.act) (hAB : BlockChange s₀.act s₀.col A B)
    (i : ℕ) : BlockChange (actAt A s₀ i) (colAt A s₀ i) A B :=
  (hAB.subset (actAt_subset A s₀ i)).mono (colAt_refinesOn_start hA i)

/-- **Step AC5, the crossing blocks vanish** ("at the first snapshot the active part of `W_C`
has a homogeneous boundary in `A` on current cells. All those crossing blocks are zero in `E` by
cut"): if `W` is closed after `k ≤ t` rounds, the cut matrix of the phase with parameter
`t = 2 ^ i` is zero between the active part of `W` and the other active points. -/
theorem cutAt_eq_false_of_closed (hA : IsSymmOn A s₀.act) (hAB : BlockChange s₀.act s₀.col A B)
    {W : Finset (Fin n)} {k i : ℕ} (hW : Closed A B s₀.act s₀.col W k) (hk : k ≤ 2 ^ i)
    {x y : Fin n} (hx : x ∈ actAt A s₀ i) (hxW : x ∈ W) (hy : y ∈ actAt A s₀ i) (hyW : y ∉ W) :
    cutAt A s₀ i x y = false ∧ cutAt A s₀ i y x = false := by
  have hS := actAt_subset A s₀ i
  have hsnap := snapshot_refinesOn hA i hk
  have hF0 : RefinesOn s₀.act (roundsOn A s₀.act s₀.col k) s₀.col :=
    roundsOn_refinesOn A s₀.act s₀.col (Nat.zero_le k)
  have hcut : cutAt A s₀ i x y = false := by
    refine cut_eq_false_of_const (hA.mono hS) _ _ hx hy (β := A x y) fun x' hx' y' hy' => ?_
    rw [mem_cellOn] at hx' hy'
    have hxF := hsnap x' hx'.1 x hx hx'.2
    have hyF := hsnap y' hy'.1 y hy hy'.2
    have hx'W : x' ∈ W := hW.1.2 x (hS hx) x' (hS hx'.1) hxF.symm hxW
    have hy'W : y' ∉ W := fun h => hyW (hW.1.2 y' (hS hy'.1) y (hS hy) hyF h)
    have hB : B x' y' = B x y :=
      hW.2 x' hx'W x hxW y' (mem_sdiff.2 ⟨hS hy'.1, hy'W⟩) y (mem_sdiff.2 ⟨hS hy, hyW⟩) hxF hyF
    have hc := hAB x' (hS hx'.1) x (hS hx) y' (hS hy'.1) y (hS hy)
      (hF0 x' (hS hx'.1) x (hS hx) hxF) (hF0 y' (hS hy'.1) y (hS hy) hyF)
    rw [hB] at hc
    revert hc
    cases A x' y' <;> cases A x y <;> cases B x y <;> simp
  exact ⟨hcut, by rw [← cutAt_isSymmOn hA i x hx y hy]; exact hcut⟩

/-- **Step AC5, the closed sets leave** ("its size is at most `t`, so all its remaining points
leave in this phase"): if `W` is closed after `k ≤ t` rounds and has at most `2 t` points, its
active part is removed in the phase with parameter `t = 2 ^ i`. -/
theorem inter_subset_removedAt (hA : IsSymmOn A s₀.act) (hAB : BlockChange s₀.act s₀.col A B)
    {W : Finset (Fin n)} {k i : ℕ} (hW : Closed A B s₀.act s₀.col W k) (hk : k ≤ 2 ^ i)
    (hcard : #W ≤ 2 * 2 ^ i) : W ∩ actAt A s₀ i ⊆ removedAt A s₀ i := by
  intro x hx
  obtain ⟨hxW, hxS⟩ := mem_inter.1 hx
  rw [removedAt_eq, Pieces.small, mem_filter]
  refine ⟨hxS, ?_⟩
  have hsub : compAt (offDiag (cutAt A s₀ i)) (actAt A s₀ i) x ⊆ W ∩ actAt A s₀ i := by
    refine compAt_subset_of_closed (fun a ha b hb hab => ?_) hx
    obtain ⟨haW, haS⟩ := mem_inter.1 ha
    by_contra hbW
    have hbW' : b ∉ W := fun h => hbW (mem_inter.2 ⟨h, hb⟩)
    obtain ⟨h1, h2⟩ := cutAt_eq_false_of_closed hA hAB hW hk haS haW hb hbW'
    rcases ((offDiag_adj _ a b).1 hab).2 with h | h
    · rw [h1] at h
      exact Bool.false_ne_true h
    · rw [h2] at h
      exact Bool.false_ne_true h
  exact (card_le_card hsub).trans ((card_le_card inter_subset_left).trans hcard)

/-- A survivor of phase `i` is active in phase `i` and its component in the cut matrix has more
than `2 t` points. -/
theorem mem_actAt_succ_iff {i : ℕ} {x : Fin n} :
    x ∈ actAt A s₀ (i + 1) ↔ x ∈ actAt A s₀ i ∧
      2 * 2 ^ i < #(compAt (offDiag (cutAt A s₀ i)) (actAt A s₀ i) x) := by
  rw [actAt_succ, mem_sdiff, removedAt_eq, Pieces.small, mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, not_le.1 fun hle => h ⟨hx, hle⟩⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun h' => absurd h'.2 (not_le.2 h)⟩

/-- A component of the cut matrix survives or leaves as a whole. -/
theorem mem_actAt_succ_of_mem_compAt {i : ℕ} {x y : Fin n} (hx : x ∈ actAt A s₀ (i + 1))
    (hy : y ∈ compAt (offDiag (cutAt A s₀ i)) (actAt A s₀ i) x) : y ∈ actAt A s₀ (i + 1) := by
  rw [mem_actAt_succ_iff] at hx ⊢
  refine ⟨subset_of_mem_comps (compAt_mem_comps _ hx.1) hy, ?_⟩
  rw [Pieces.compAt_eq_of_mem hy]
  exact hx.2

/-- **Step AC6, refinement lem::small in a phase** ("for an active point of `U` with `b_x ≤ t`,
restriction can only shrink its component of `B[U]`. By small its component of `E` induced on
active points of `U` has order at most `2t`"). -/
theorem card_compAt_cutAt_le (hA : IsSymmOn A s₀.act) (hB : IsSymmOn B s₀.act)
    (hAB : BlockChange s₀.act s₀.col A B) {U : Finset (Fin n)}
    (hU : IsUnionOn s₀.act s₀.col U) (i : ℕ) {x : Fin n} (hx : x ∈ U ∩ actAt A s₀ i)
    (hb : #(compAt (offDiag B) U x) ≤ 2 ^ i) :
    #(compAt (offDiag (cutAt A s₀ i)) (U ∩ actAt A s₀ i) x) ≤ 2 * 2 ^ i := by
  have hS := actAt_subset A s₀ i
  have hU' : IsUnionOn (actAt A s₀ i) (colAt A s₀ i) (U ∩ actAt A s₀ i) :=
    isUnionOn_inter hU hS (colAt_refinesOn_start hA i)
  have hX := compAt_mem_comps (offDiag B) hx
  have hXt : #(compAt (offDiag B) (U ∩ actAt A s₀ i) x) ≤ 2 ^ i :=
    (card_le_card (compAt_mono _ inter_subset_left x)).trans hb
  have h := card_compAt_cut_le (hB.mono (inter_subset_left.trans hU.1))
    (blockChange_actAt hA hAB i) hU' Nat.one_le_two_pow hX hXt (mem_compAt_self _ _ x)
  exact h.trans (Nat.mul_le_mul_left 2 hXt)

/-- **Step AC7, the crossing bound of refinement lem::cut in a phase** ("use the crossing bound
of cut at the union `T_t` of starting cells, intersected with the active domain"): for a union
`Y` of first cells, the cut matrix of phase `i` has at most `2 ∑_{y ∈ Y} d_A(y)` ones from the
active part of `Y` to the other active points. -/
theorem crossing_cutAt_le (hA : IsSymmOn A s₀.act) {Y : Finset (Fin n)}
    (hY : IsUnionOn s₀.act s₀.col Y) (i : ℕ) :
    crossing (cutAt A s₀ i) (actAt A s₀ i) (Y ∩ actAt A s₀ i) ≤
      2 * ∑ y ∈ Y, mdegOn A s₀.act y := by
  have hS := actAt_subset A s₀ i
  have h1 := crossing_cut_le (hA.mono hS)
    (isUnionOn_inter hY hS (colAt_refinesOn_start hA i)) (2 ^ i)
  have h2 := crossing_le_sum_mdegOn A (actAt A s₀ i) (Y ∩ actAt A s₀ i)
  have h3 : ∑ x ∈ Y ∩ actAt A s₀ i, mdegOn A (actAt A s₀ i) x ≤ ∑ y ∈ Y, mdegOn A s₀.act y :=
    (sum_le_sum fun x _ => card_le_card (rowOn_mono A hS x)).trans
      (sum_le_sum_of_subset inter_subset_left)
  exact h1.trans (Nat.mul_le_mul_left 2 (h2.trans h3))

/-- **Steps AC6 and AC7, the count** ("for any of its vertices to survive, this entire induced
component must have an edge to `T_t` in `E`" and "distinct components use distinct edges"): let
`Y` be disjoint from `U` and contain every survivor of phase `i` outside `U`. Then the survivors
in `U` whose component in `E[U ∩ S_i]` has at most `2 t` points number at most `2 t` times the
ones of `E` from the active part of `Y` to the other active points. -/
theorem card_small_survivors_le (hA : IsSymmOn A s₀.act) {U Y : Finset (Fin n)}
    (hYU : Disjoint Y U) (i : ℕ) (hrest : ∀ y ∈ actAt A s₀ (i + 1), y ∉ U → y ∈ Y) :
    #((U ∩ actAt A s₀ (i + 1)).filter fun x =>
        #(compAt (offDiag (cutAt A s₀ i)) (U ∩ actAt A s₀ i) x) ≤ 2 * 2 ^ i) ≤
      2 * 2 ^ i * crossing (cutAt A s₀ i) (actAt A s₀ i) (Y ∩ actAt A s₀ i) := by
  set E := cutAt A s₀ i with hE
  set S := actAt A s₀ i with hS
  set X₀ := (U ∩ actAt A s₀ (i + 1)).filter fun x =>
    #(compAt (offDiag E) (U ∩ S) x) ≤ 2 * 2 ^ i with hX₀
  set P := ((Y ∩ S) ×ˢ (S \ (Y ∩ S))).filter fun e => E e.1 e.2 = true with hP
  have hcross : crossing E S (Y ∩ S) = #P := rfl
  have key : ∀ x ∈ X₀, ∃ e ∈ P, e.2 ∈ compAt (offDiag E) (U ∩ S) x := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨hxU, hxS'⟩ := mem_inter.1 hx1
    have hxS : x ∈ S := actAt_succ_subset A s₀ i hxS'
    have hbig := (mem_actAt_succ_iff.1 hxS').2
    obtain ⟨z, hz, y, hy, hadj⟩ := exists_adj_of_card_compAt_lt (S := S)
      (mem_inter.2 ⟨hxU, hxS⟩) (lt_of_le_of_lt hx2 hbig)
    have hzUS : z ∈ U ∩ S := subset_of_mem_comps (compAt_mem_comps _ (mem_inter.2 ⟨hxU, hxS⟩)) hz
    obtain ⟨hzU, hzS⟩ := mem_inter.1 hzUS
    obtain ⟨hyS, hyUS⟩ := mem_sdiff.1 hy
    have hyU : y ∉ U := fun h => hyUS (mem_inter.2 ⟨h, hyS⟩)
    have hzc : z ∈ compAt (offDiag E) S x := compAt_mono _ inter_subset_right x hz
    have hyc : y ∈ compAt (offDiag E) S x :=
      mem_of_adj_of_mem_comps (compAt_mem_comps _ hxS) hzc hyS hadj
    have hyY : y ∈ Y := hrest y (mem_actAt_succ_of_mem_compAt hxS' hyc) hyU
    have hzY : z ∉ Y := fun h => (disjoint_left.1 hYU h) hzU
    have hEyz : E y z = true := by
      have hsym : E z y = E y z := cutAt_isSymmOn hA i z hzS y hyS
      rcases ((offDiag_adj _ z y).1 hadj).2 with h | h
      · rw [← hsym]
        exact h
      · exact h
    refine ⟨(y, z), mem_filter.2 ⟨mem_product.2 ⟨mem_inter.2 ⟨hyY, hyS⟩,
      mem_sdiff.2 ⟨hzS, fun h => hzY (mem_inter.1 h).1⟩⟩, hEyz⟩, hz⟩
  choose! φ hφP hφc using key
  rw [hcross]
  refine card_le_mul_card_image_of_maps_to hφP (2 * 2 ^ i) fun e _ => ?_
  rcases (X₀.filter fun x => φ x = e).eq_empty_or_nonempty with h0 | ⟨x₁, hx₁⟩
  · rw [h0, card_empty]
    exact Nat.zero_le _
  · obtain ⟨hx₁X, hx₁e⟩ := mem_filter.1 hx₁
    have hsub : (X₀.filter fun x => φ x = e) ⊆ compAt (offDiag E) (U ∩ S) x₁ := by
      intro x hx
      obtain ⟨hxX, hxe⟩ := mem_filter.1 hx
      have h1 := hφc x hxX
      have h2 := hφc x₁ hx₁X
      rw [hxe] at h1
      rw [hx₁e] at h2
      rw [← Pieces.compAt_eq_of_mem h2, Pieces.compAt_eq_of_mem h1]
      exact mem_compAt_self _ _ x
    exact (card_le_card hsub).trans (mem_filter.1 hx₁X).2

end Phases

end Active

end GraphLinear
