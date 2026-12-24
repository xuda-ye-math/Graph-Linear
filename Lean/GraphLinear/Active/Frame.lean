import GraphLinear.Active.Survivors

/-!
# The data of the deterministic core and the survivors of a phase

The deterministic core of `components lem::active` on abstract data (`Frame`): a matrix `A`
symmetric on the first active set, a reference matrix `B` a block change away from it, a union
`U` of first cells, a family `𝒞` of unions of first cells that covers the rest, and for every
`C ∈ 𝒞` a number `lam C` such that after any `k ≥ lam C` rounds on the whole `A` the set `C` lies
in a closed set of at most `lam C` points. With `T_t = ⋃ {C ∈ 𝒞 : lam C > t}` (`large`) the
survivors of the phase with parameter `t` number at most
`|{x ∈ U : b_x > t}| + |T_t| + 4 t ∑_{x ∈ T_t} d_A(x)` (`Frame.card_actAt_succ_le`).
-/

namespace GraphLinear

open Finset

namespace Active

open Blocks Components Phases
open scoped Classical

variable {n : ℕ}

/-- **The data of the deterministic core of `components lem::active`.** `A` and `B` are
symmetric on the first active set `V = s₀.act` and differ by block changes on the first colours
`c = s₀.col` (step AC2); `U` is a union of first cells; the sets of `𝒞` are unions of first
cells, disjoint from `U`, and cover `V \ U` (step AC1); and for every `C ∈ 𝒞` and every
`k ≥ lam C` the set `C` lies in a set `W` of at most `lam C` points that is closed after `k`
rounds on the whole `A` (steps AC4 and `isolation lem::boundary`). -/
structure Frame (A B : Mat n) (s₀ : State n) (U : Finset (Fin n))
    (𝒞 : Finset (Finset (Fin n))) (lam : Finset (Fin n) → ℕ) : Prop where
  /-- `A` is symmetric on the first active set. -/
  symmA : IsSymmOn A s₀.act
  /-- `B` is symmetric on the first active set. -/
  symmB : IsSymmOn B s₀.act
  /-- `A` and `B` differ by block changes on the first colours. -/
  change : BlockChange s₀.act s₀.col A B
  /-- `U` is a union of first cells. -/
  unionU : IsUnionOn s₀.act s₀.col U
  /-- The sets of `𝒞` cover the complement of `U`. -/
  cover : ∀ x ∈ s₀.act, x ∉ U → ∃ C ∈ 𝒞, x ∈ C
  /-- The sets of `𝒞` are unions of first cells. -/
  cells : ∀ C ∈ 𝒞, IsUnionOn s₀.act s₀.col C
  /-- The sets of `𝒞` are disjoint from `U`. -/
  disj : ∀ C ∈ 𝒞, Disjoint C U
  /-- `isolation lem::boundary` after any `k ≥ lam C` rounds on the whole `A`. -/
  closed : ∀ C ∈ 𝒞, ∀ k, lam C ≤ k →
    ∃ W, C ⊆ W ∧ #W ≤ lam C ∧ Closed A B s₀.act s₀.col W k

/-- `T_t = ⋃ {C ∈ 𝒞 : λ_C > t}` (`components lem::active`, step 2). -/
def large (𝒞 : Finset (Finset (Fin n))) (lam : Finset (Fin n) → ℕ) (t : ℕ) : Finset (Fin n) :=
  (𝒞.filter fun C => t < lam C).biUnion id

namespace Frame

variable {A B : Mat n} {s₀ : State n} {U : Finset (Fin n)} {𝒞 : Finset (Finset (Fin n))}
  {lam : Finset (Fin n) → ℕ}

/-- `|C| ≤ λ_C` ("since `|C| ≤ λ_C`"). -/
theorem card_le_lam (F : Frame A B s₀ U 𝒞 lam) {C : Finset (Fin n)} (hC : C ∈ 𝒞) :
    #C ≤ lam C := by
  obtain ⟨W, hCW, hW, -⟩ := F.closed C hC (lam C) le_rfl
  exact (card_le_card hCW).trans hW

/-- **Step AC5** ("for `C ∈ 𝒞` with `λ_C ≤ t` ... all its remaining points leave in this
phase"): a point of `C ∈ 𝒞` that survives the phase with parameter `t = 2 ^ i` has
`λ_C > t`. -/
theorem lt_lam_of_mem_actAt_succ (F : Frame A B s₀ U 𝒞 lam) {C : Finset (Fin n)} (hC : C ∈ 𝒞)
    {x : Fin n} (hxC : x ∈ C) {i : ℕ} (hx : x ∈ actAt A s₀ (i + 1)) : 2 ^ i < lam C := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨W, hCW, hW, hcl⟩ := F.closed C hC (lam C) le_rfl
  have hrem := inter_subset_removedAt F.symmA F.change hcl hle (by omega)
    (mem_inter.2 ⟨hCW hxC, actAt_succ_subset A s₀ i hx⟩)
  rw [actAt_succ, mem_sdiff] at hx
  exact hx.2 hrem

/-- `T_t ⊆ V`. -/
theorem large_subset (F : Frame A B s₀ U 𝒞 lam) (t : ℕ) : large 𝒞 lam t ⊆ s₀.act :=
  (isUnionOn_biUnion fun C hC => F.cells C (mem_filter.1 hC).1).1

/-- `T_t` is a union of first cells. -/
theorem large_isUnionOn (F : Frame A B s₀ U 𝒞 lam) (t : ℕ) :
    IsUnionOn s₀.act s₀.col (large 𝒞 lam t) :=
  isUnionOn_biUnion fun C hC => F.cells C (mem_filter.1 hC).1

/-- `T_t` is disjoint from `U`. -/
theorem large_disjoint (F : Frame A B s₀ U 𝒞 lam) (t : ℕ) : Disjoint (large 𝒞 lam t) U := by
  rw [large, disjoint_biUnion_left]
  exact fun C hC => F.disj C (mem_filter.1 hC).1

/-- Step AC5: the survivors of the phase with parameter `t = 2 ^ i` outside `U` lie in `T_t`
("hence `S_{i+1} ∩ T ⊆ T_t`"). -/
theorem mem_large_of_mem_actAt_succ (F : Frame A B s₀ U 𝒞 lam) {i : ℕ} {x : Fin n}
    (hx : x ∈ actAt A s₀ (i + 1)) (hxU : x ∉ U) : x ∈ large 𝒞 lam (2 ^ i) := by
  obtain ⟨C, hC, hxC⟩ := F.cover x (actAt_subset A s₀ (i + 1) hx) hxU
  exact mem_biUnion.2 ⟨C, mem_filter.2 ⟨hC, F.lt_lam_of_mem_actAt_succ hC hxC hx⟩, hxC⟩

/-- **The survivors of a phase** (`components lem::active`, step 3, the display
`|V_t| ≤ |{x : b_x > t}| + |T_t| + 4 t ∑_{x ∈ T_t} d_A(x)`), for the phase with parameter
`t = 2 ^ i`; `b_x` is the order of the component of `x` in `B[U]`. -/
theorem card_actAt_succ_le (F : Frame A B s₀ U 𝒞 lam) (i : ℕ) :
    #(actAt A s₀ (i + 1)) ≤ #(U.filter fun x => 2 ^ i < #(compAt (offDiag B) U x)) +
      #(large 𝒞 lam (2 ^ i)) + 4 * 2 ^ i * ∑ y ∈ large 𝒞 lam (2 ^ i), mdegOn A s₀.act y := by
  have hsub : actAt A s₀ (i + 1) ⊆ (U.filter fun x => 2 ^ i < #(compAt (offDiag B) U x)) ∪
      large 𝒞 lam (2 ^ i) ∪ (U ∩ actAt A s₀ (i + 1)).filter fun x =>
        #(compAt (offDiag (cutAt A s₀ i)) (U ∩ actAt A s₀ i) x) ≤ 2 * 2 ^ i := by
    intro x hx
    by_cases hxU : x ∈ U
    · by_cases hb : 2 ^ i < #(compAt (offDiag B) U x)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hxU, hb⟩))
      · refine mem_union_right _ (mem_filter.2 ⟨mem_inter.2 ⟨hxU, hx⟩, ?_⟩)
        exact card_compAt_cutAt_le F.symmA F.symmB F.change F.unionU i
          (mem_inter.2 ⟨hxU, actAt_succ_subset A s₀ i hx⟩) (not_lt.1 hb)
    · exact mem_union_left _ (mem_union_right _ (F.mem_large_of_mem_actAt_succ hx hxU))
  have h1 := card_small_survivors_le F.symmA (F.large_disjoint (2 ^ i)) i
    (fun y hy hyU => F.mem_large_of_mem_actAt_succ hy hyU)
  have h2 := crossing_cutAt_le F.symmA (F.large_isUnionOn (2 ^ i)) i
  have h3 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h4 : 2 * 2 ^ i * crossing (cutAt A s₀ i) (actAt A s₀ i)
      (large 𝒞 lam (2 ^ i) ∩ actAt A s₀ i) ≤
      4 * 2 ^ i * ∑ y ∈ large 𝒞 lam (2 ^ i), mdegOn A s₀.act y := by
    calc 2 * 2 ^ i * crossing (cutAt A s₀ i) (actAt A s₀ i) (large 𝒞 lam (2 ^ i) ∩ actAt A s₀ i)
        ≤ 2 * 2 ^ i * (2 * ∑ y ∈ large 𝒞 lam (2 ^ i), mdegOn A s₀.act y) :=
          Nat.mul_le_mul_left _ h2
      _ = 4 * 2 ^ i * ∑ y ∈ large 𝒞 lam (2 ^ i), mdegOn A s₀.act y := by ring
  omega

end Frame

end Active

end GraphLinear
