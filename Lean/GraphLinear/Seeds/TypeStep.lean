import GraphLinear.Seeds.Bits
import GraphLinear.Seeds.RegionWalks

/-!
# The recursion step of `seeds lem::type`

A code of depth `d + 1` consists of the mark of a centre and the multiset of the codes of depth
`d` below the arcs that leave it. When the subtrees below the arcs are pairwise disjoint and avoid
the centre, exposing the mark of the centre and the codes below all arcs but two leaves at most
two values for the pair of the remaining codes, and these two codes are independent; so the code
has mass at most `2 a²` when every code of depth `d` has mass at most `a`. Below an arc of a tree
region (`arcType_step`) and at the centre of a tree ball (`rootType_step`) this is the recursion
`a_(d+1) ≤ 2 a_d²` of `seeds lem::type`.
-/

namespace GraphLinear.Seeds

open Finset HEGraph

/-- Two pairs that complete the same multiset are equal up to order. -/
theorem eq_or_eq_swap_of_cons_cons_eq {α : Type*} {q q' : α × α} {m : Multiset α}
    (h : q'.1 ::ₘ q'.2 ::ₘ m = q.1 ::ₘ q.2 ::ₘ m) : q' = q ∨ q' = q.swap := by
  have h2 : q'.1 ::ₘ q'.2 ::ₘ (0 : Multiset α) = q.1 ::ₘ q.2 ::ₘ 0 := by
    have : (q'.1 ::ₘ q'.2 ::ₘ 0) + m = (q.1 ::ₘ q.2 ::ₘ 0) + m := by
      simpa only [Multiset.cons_add, zero_add] using h
    exact add_right_cancel this
  rcases Multiset.cons_eq_cons.mp h2 with ⟨h3, h4⟩ | ⟨-, cs, h3, h4⟩
  · left
    rw [Multiset.cons_zero, Multiset.cons_zero, Multiset.singleton_inj] at h4
    exact Prod.ext h3 h4
  · right
    rw [Multiset.cons_zero, Multiset.singleton_eq_cons_iff] at h3 h4
    exact Prod.ext h4.1.symm h3.1

section Step

variable {B : Type*} [Fintype B] [DecidableEq B] {ι α : Type*} [DecidableEq ι]

/-- The recursion step of `seeds lem::type` for independent bits. Let `F σ k` depend only on the
bits of `sub k` for `k ∈ A`, the sets `sub k` (`k ∈ A`) be pairwise disjoint and avoid `c`, and
`k₁ ≠ k₂` lie in `A`. If every value of `F σ k₁` and of `F σ k₂` has probability at most `a`, then
the bit at `c` and the multiset of the values `F σ k` (`k ∈ A`) take any given value with
probability at most `2 a²`. -/
theorem bernProd_cons_codes_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (c : B) (A : Finset ι)
    (sub : ι → Finset B) (F : (B → Bool) → ι → α)
    (hF : ∀ k ∈ A, ∀ σ σ' : B → Bool, (∀ x ∈ sub k, σ x = σ' x) → F σ k = F σ' k)
    (hdisj : ∀ k ∈ A, ∀ k' ∈ A, k ≠ k' → Disjoint (sub k) (sub k'))
    (hc : ∀ k ∈ A, c ∉ sub k) {k₁ k₂ : ι} (hk₁ : k₁ ∈ A) (hk₂ : k₂ ∈ A) (hne : k₁ ≠ k₂)
    {a : ℝ} (ha₁ : ∀ κ, bernProd θ {σ | F σ k₁ = κ} ≤ a)
    (ha₂ : ∀ κ, bernProd θ {σ | F σ k₂ = κ} ≤ a) (b₀ : Bool) (M₀ : Multiset α) :
    bernProd θ {σ | σ c = b₀ ∧ A.val.map (F σ) = M₀} ≤ 2 * a ^ 2 := by
  classical
  set R := (A.erase k₁).erase k₂ with hR
  have hk₂' : k₂ ∈ A.val.erase k₁ := by
    rw [← Finset.erase_val, Finset.mem_val, mem_erase]
    exact ⟨hne.symm, hk₂⟩
  have hA : A.val = k₁ ::ₘ k₂ ::ₘ R.val := by
    rw [hR, Finset.erase_val, Finset.erase_val, Multiset.cons_erase hk₂',
      Multiset.cons_erase (Finset.mem_val.mpr hk₁)]
  set T : Finset B := univ \ (sub k₁ ∪ sub k₂) with hT
  have hmemT : ∀ x, x ∉ sub k₁ → x ∉ sub k₂ → x ∈ T := fun x hx₁ hx₂ => by
    simp [hT, hx₁, hx₂]
  let g : (B → Bool) → Bool × Multiset α := fun σ => (σ c, R.val.map (F σ))
  let Φ : Bool × Multiset α → Finset (α × α) := fun m =>
    (M₀.toFinset ×ˢ M₀.toFinset).filter fun q => m.1 = b₀ ∧ q.1 ::ₘ q.2 ::ₘ m.2 = M₀
  have hΦ : ∀ m, #(Φ m) ≤ 2 := by
    intro m
    rcases (Φ m).eq_empty_or_nonempty with he | ⟨q, hq⟩
    · simp [he]
    · have hsub : Φ m ⊆ {q, q.swap} := by
        intro q' hq'
        simp only [Φ, mem_filter] at hq hq'
        rcases eq_or_eq_swap_of_cons_cons_eq (hq'.2.2.trans hq.2.2.symm) with h | h <;>
          simp [h]
      exact (card_le_card hsub).trans card_le_two
  have hsub : {σ : B → Bool | σ c = b₀ ∧ A.val.map (F σ) = M₀} ⊆
      {σ | (F σ k₁, F σ k₂) ∈ Φ (g σ)} := by
    rintro σ ⟨hσc, hσM⟩
    rw [hA, Multiset.map_cons, Multiset.map_cons] at hσM
    simp only [Set.mem_ofPred_eq, Φ, g, mem_filter, mem_product, Multiset.mem_toFinset]
    refine ⟨⟨?_, ?_⟩, hσc, hσM⟩
    · rw [← hσM]
      exact Multiset.mem_cons_self _ _
    · rw [← hσM]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  refine (bernProd_mono h0 h1 hsub).trans ?_
  refine bernProd_pair_le h0 h1 (fun σ => F σ k₁) (fun σ => F σ k₂) g Φ (sub k₁) (sub k₂) T
    (hdisj k₁ hk₁ k₂ hk₂ hne) (disjoint_sdiff.mono_left subset_union_left)
    (disjoint_sdiff.mono_left subset_union_right) (hF k₁ hk₁) (hF k₂ hk₂) ?_ hΦ ha₁ ha₂
  intro σ σ' hσ
  simp only [g, Prod.mk.injEq]
  refine ⟨hσ c (hmemT c (hc k₁ hk₁) (hc k₂ hk₂)), Multiset.map_congr rfl fun k hk => ?_⟩
  rw [Finset.mem_val, hR, mem_erase, mem_erase] at hk
  obtain ⟨hk2, hk1, hkA⟩ := hk
  refine hF k hkA σ σ' fun x hx => hσ x (hmemT x ?_ ?_)
  · exact disjoint_left.mp (hdisj k hkA k₁ hk₁ hk1) hx
  · exact disjoint_left.mp (hdisj k hkA k₂ hk₂ hk2) hx

end Step

section Codes

variable {V H : Type*} [DecidableEq V] [Fintype H] [DecidableEq H] (X : HEGraph V H)

/-- With minimum degree three every arc has at least two continuations. -/
theorem two_le_card_nextArcs (hdeg : ∀ v, 3 ≤ X.degree v) (h : H) : 2 ≤ #(X.nextArcs h) := by
  have h3 := hdeg (X.head h)
  have heq : X.nextArcs h = (univ.filter fun k => X.vtx k = X.head h).erase (X.opp h) := by
    ext k
    simp only [mem_nextArcs, mem_erase, mem_filter, mem_univ, true_and]
    exact and_comm
  have hm : X.opp h ∈ univ.filter fun k => X.vtx k = X.head h :=
    mem_filter.mpr ⟨mem_univ _, rfl⟩
  rw [heq, card_erase_of_mem hm]
  unfold HEGraph.degree at h3
  omega

/-- The arc code of depth `d + 1` below `h` determines the mark of the head of `h` and the
multiset of the codes of depth `d` of its continuations. -/
theorem arcCode_succ_eq_iff_marks (σ σ' : V → Bool) (d : ℕ) (h : H) :
    X.arcCode σ (d + 1) h = X.arcCode σ' (d + 1) h ↔
      σ (X.head h) = σ' (X.head h) ∧
        (X.nextArcs h).val.map (X.arcCode σ d) = (X.nextArcs h).val.map (X.arcCode σ' d) := by
  simp only [arcCode, Encodable.encode_inj, Prod.mk.injEq, Multiset.sort_eq_sort_iff]
  rfl

/-- The root code of depth `d + 1` at `v` determines the mark of `v` and the multiset of the codes
of depth `d` of the arcs at `v`. -/
theorem rootCode_succ_eq_iff_marks (σ σ' : V → Bool) (d : ℕ) (v : V) :
    X.rootCode σ (d + 1) v = X.rootCode σ' (d + 1) v ↔
      σ v = σ' v ∧
        (univ.filter fun h => X.vtx h = v).val.map (X.arcCode σ d) =
          (univ.filter fun h => X.vtx h = v).val.map (X.arcCode σ' d) := by
  simp only [rootCode, Encodable.encode_inj, Prod.mk.injEq, Multiset.sort_eq_sort_iff]

end Codes

/-- `seeds lem::type`, recursion step for arcs: if every arc code of depth `d` below an arc of a
tree region of depth `d` has mass at most `a`, then every arc code of depth `d + 1` below an arc
of a tree region of depth `d + 1` has mass at most `2 a²`. Two continuations `k₁ ≠ k₂` of `h`
exist by minimum degree three; their subtrees and those of the other continuations are pairwise
disjoint and avoid the head of `h`, so `bernProd_cons_codes_le` applies. -/
theorem arcType_step {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (X : HEGraph V H) (hdeg : ∀ v, 3 ≤ X.degree v) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {d : ℕ}
    {a : ℝ} (ha : ∀ k, InTreeRegion X k d → ∀ κ, bernProd θ {σ | X.arcCode σ d k = κ} ≤ a)
    {h : H} (hh : InTreeRegion X h (d + 1)) (κ : ℕ) :
    bernProd θ {σ | X.arcCode σ (d + 1) h = κ} ≤ 2 * a ^ 2 := by
  by_cases hex : ∃ σ₀ : V → Bool, X.arcCode σ₀ (d + 1) h = κ
  · obtain ⟨σ₀, rfl⟩ := hex
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ :=
      one_lt_card.mp (Nat.lt_of_lt_of_le one_lt_two (two_le_card_nextArcs X hdeg h))
    have hsub : {σ : V → Bool | X.arcCode σ (d + 1) h = X.arcCode σ₀ (d + 1) h} ⊆
        {σ | σ (X.head h) = σ₀ (X.head h) ∧
          (X.nextArcs h).val.map (fun k => X.arcCode σ d k) =
            (X.nextArcs h).val.map (X.arcCode σ₀ d)} :=
      fun σ hσ => (arcCode_succ_eq_iff_marks X σ σ₀ d h).mp hσ
    refine (bernProd_mono h0 h1 hsub).trans ?_
    exact bernProd_cons_codes_le h0 h1 (X.head h) (X.nextArcs h) (subtreeVerts X d)
      (fun σ k => X.arcCode σ d k) (fun k _ σ σ' hσ => arcCode_congr X hσ)
      (fun k hk k' hk' hkk => disjoint_subtreeVerts_of_ne X hh hk hk' hkk)
      (fun k hk => head_not_mem_subtreeVerts X hh hk) hk₁ hk₂ hne (ha k₁ (hh.next X hk₁))
      (ha k₂ (hh.next X hk₂)) _ _
  · have he : {σ : V → Bool | X.arcCode σ (d + 1) h = κ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun σ hσ => hex ⟨σ, hσ⟩
    rw [he, bernProd_empty]
    positivity

/-- `seeds lem::type`, recursion step for roots: if every arc code of depth `d` below an arc of a
tree region of depth `d` has mass at most `a`, then every root code of depth `d + 1` at the
centre of a tree ball of radius `d + 1` has mass at most `2 a²`. The centre has two arcs
`e₁ ≠ e₂` by minimum degree three; the subtrees of the arcs at the centre are pairwise disjoint
and avoid the centre, so `bernProd_cons_codes_le` applies. -/
theorem rootType_step {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (X : HEGraph V H) (hdeg : ∀ v, 3 ≤ X.degree v) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {d : ℕ}
    {a : ℝ} (ha : ∀ k, InTreeRegion X k d → ∀ κ, bernProd θ {σ | X.arcCode σ d k = κ} ≤ a)
    {v : V} (hv : X.IsTreeBall v (d + 1)) (κ : ℕ) :
    bernProd θ {σ | X.rootCode σ (d + 1) v = κ} ≤ 2 * a ^ 2 := by
  by_cases hex : ∃ σ₀ : V → Bool, X.rootCode σ₀ (d + 1) v = κ
  · obtain ⟨σ₀, rfl⟩ := hex
    have hcard : 1 < #(univ.filter fun h => X.vtx h = v) := by
      have h3 := hdeg v
      unfold HEGraph.degree at h3
      omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.mp hcard
    have hsub : {σ : V → Bool | X.rootCode σ (d + 1) v = X.rootCode σ₀ (d + 1) v} ⊆
        {σ | σ v = σ₀ v ∧
          (univ.filter fun h => X.vtx h = v).val.map (fun k => X.arcCode σ d k) =
            (univ.filter fun h => X.vtx h = v).val.map (X.arcCode σ₀ d)} :=
      fun σ hσ => (rootCode_succ_eq_iff_marks X σ σ₀ d v).mp hσ
    refine (bernProd_mono h0 h1 hsub).trans ?_
    exact bernProd_cons_codes_le h0 h1 v (univ.filter fun h => X.vtx h = v) (subtreeVerts X d)
      (fun σ k => X.arcCode σ d k) (fun k _ σ σ' hσ => arcCode_congr X hσ)
      (fun k hk k' hk' hkk => disjoint_subtreeVerts_root X hv (mem_filter.mp hk).2
        (mem_filter.mp hk').2 hkk)
      (fun k hk => root_not_mem_subtreeVerts X hv (mem_filter.mp hk).2) he₁ he₂ hne
      (ha e₁ (InTreeRegion.of_isTreeBall X hv (mem_filter.mp he₁).2))
      (ha e₂ (InTreeRegion.of_isTreeBall X hv (mem_filter.mp he₂).2)) _ _
  · have he : {σ : V → Bool | X.rootCode σ (d + 1) v = κ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun σ hσ => hex ⟨σ, hσ⟩
    rw [he, bernProd_empty]
    positivity

end GraphLinear.Seeds
