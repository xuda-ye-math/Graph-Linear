import GraphLinear.Blocks.Cut
import GraphLinear.Canon.Rank

/-!
# Rounds read only the order type of the colours

A counting round compares the old colours only through their order (refinement def::blocks:
the round ranks the old colour together with the sorted list of the colours of the row). Hence
two colourings with the same order type on the active set give the same colours after at least
one round, the same cells after any number of rounds, and the same output of `Cut`. This is the
compression of the colours between the phases of the second procedure (components def::phases:
"compressing colors in their previous order").
-/

namespace GraphLinear.Blocks

open Finset

variable {n : ℕ}

/-- Two colourings have the same order type on `S`. -/
def OrdEqOn (S : Finset (Fin n)) (c c' : Fin n → ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (c x < c y ↔ c' x < c' y)

namespace OrderType

open Classical in
/-- The recolouring of the values of `c` on `S` by the values of `c'`: the colour of `c'` at a
point of `S` of colour `k` of `c` (zero outside the colours of `S`). -/
noncomputable def recol (S : Finset (Fin n)) (c c' : Fin n → ℕ) (k : ℕ) : ℕ :=
  if h : ∃ a ∈ S, c a = k then c' h.choose else 0

theorem eq_iff_of_ordEqOn {S : Finset (Fin n)} {c c' : Fin n → ℕ} (h : OrdEqOn S c c')
    {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) : c a = c b ↔ c' a = c' b := by
  have h1 := h a ha b hb
  have h2 := h b hb a ha
  omega

theorem recol_apply {S : Finset (Fin n)} {c c' : Fin n → ℕ} (h : OrdEqOn S c c') {a : Fin n}
    (ha : a ∈ S) : recol S c c' (c a) = c' a := by
  have hex : ∃ b ∈ S, c b = c a := ⟨a, ha, rfl⟩
  unfold recol
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (eq_iff_of_ordEqOn h hex.choose_spec.1 ha).1 hex.choose_spec.2

/-- The recolouring is strictly increasing on the colours of `S`. -/
theorem recol_lt_iff {S : Finset (Fin n)} {c c' : Fin n → ℕ} (h : OrdEqOn S c c') :
    ∀ k ∈ S.image c, ∀ l ∈ S.image c, (recol S c c' k < recol S c c' l ↔ k < l) := by
  intro k hk l hl
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hk
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hl
  rw [recol_apply h ha, recol_apply h hb]
  exact (h a ha b hb).symm

/-- A map that is strictly increasing on a set `T` preserves the lexicographic order of lists of
elements of `T`. -/
theorem map_lt_map_iff {T : Finset ℕ} {g : ℕ → ℕ} (hg : ∀ a ∈ T, ∀ b ∈ T, (g a < g b ↔ a < b)) :
    ∀ {l₁ l₂ : List ℕ}, (∀ a ∈ l₁, a ∈ T) → (∀ a ∈ l₂, a ∈ T) →
      (l₁.map g < l₂.map g ↔ l₁ < l₂)
  | [], [], _, _ => by simp
  | [], b :: l, _, _ => by simp
  | a :: l, [], _, _ => by simp
  | a :: l, b :: l', h₁, h₂ => by
    have ha := h₁ a List.mem_cons_self
    have hb := h₂ b List.mem_cons_self
    have heq : g a = g b ↔ a = b := by
      have := hg a ha b hb
      have := hg b hb a ha
      omega
    rw [List.map_cons, List.map_cons, List.cons_lt_cons_iff, List.cons_lt_cons_iff,
      hg a ha b hb, heq,
      map_lt_map_iff hg (fun x hx => h₁ x (List.mem_cons_of_mem a hx))
        (fun x hx => h₂ x (List.mem_cons_of_mem b hx))]

/-- The sorted colour list of a row for `c'` is the recoloured sorted colour list for `c`. -/
theorem sort_map_eq {S : Finset (Fin n)} {c c' : Fin n → ℕ} (h : OrdEqOn S c c') (M : Mat n)
    (x : Fin n) :
    ((rowOn M S x).val.map c').sort (· ≤ ·) =
      (((rowOn M S x).val.map c).sort (· ≤ ·)).map (recol S c c') := by
  have hmem : ∀ k ∈ (rowOn M S x).val.map c, k ∈ S.image c := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hk
    exact mem_image_of_mem c (rowOn_subset M S x ha)
  rw [Multiset.map_sort (r := (· ≤ ·)) (r' := (· ≤ ·)), Multiset.map_map]
  · congr 1
    refine Multiset.map_congr rfl fun a ha => ?_
    exact (recol_apply h (rowOn_subset M S x ha)).symm
  · intro k hk l hl
    have := recol_lt_iff h l (hmem l hl) k (hmem k hk)
    omega

/-- The signatures of a round from `c'` are compared as the signatures from `c`. -/
theorem sigOn_lt_iff {S : Finset (Fin n)} {c c' : Fin n → ℕ} (h : OrdEqOn S c c') (M : Mat n)
    {v w : Fin n} (hv : v ∈ S) (hw : w ∈ S) :
    sigOn M S c' v < sigOn M S c' w ↔ sigOn M S c v < sigOn M S c w := by
  have hmem : ∀ x ∈ S, ∀ k ∈ ((rowOn M S x).val.map c).sort (· ≤ ·), k ∈ S.image c := by
    intro x _ k hk
    rw [Multiset.mem_sort] at hk
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hk
    exact mem_image_of_mem c (rowOn_subset M S x ha)
  rw [sigOn, sigOn, sigOn, sigOn, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex,
    Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, sort_map_eq h M v, sort_map_eq h M w,
    map_lt_map_iff (recol_lt_iff h) (hmem v hv) (hmem w hw), ← eq_iff_of_ordEqOn h hv hw,
    ← h v hv w hw]

end OrderType

open OrderType

/-- **Colourings with the same order type** on `S` give the same colours after at least one
round. -/
theorem roundsOn_congr_ord (M : Mat n) {S : Finset (Fin n)} {c c' : Fin n → ℕ}
    (h : OrdEqOn S c c') {k : ℕ} (hk : 1 ≤ k) {x : Fin n} (hx : x ∈ S) :
    roundsOn M S c' k x = roundsOn M S c k x := by
  have h1 : ∀ y ∈ S, roundsOn M S c' 1 y = roundsOn M S c 1 y := by
    intro y hy
    rw [roundsOn_one, roundsOn_one]
    unfold round
    convert Rank.rankIn_image_eq_of_lt_iff (fun v hv w hw => sigOn_lt_iff h M hv hw) hy
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [roundsOn_add, roundsOn_add]
  exact roundsOn_congr (fun _ _ _ _ => rfl) h1 j hx

/-- Colourings with the same order type on `S` have the same cells after any number of rounds
(for no round, the order type fixes the cells). -/
theorem cellOn_roundsOn_congr_ord (M : Mat n) {S : Finset (Fin n)} {c c' : Fin n → ℕ}
    (h : OrdEqOn S c c') (k : ℕ) {y : Fin n} (hy : y ∈ S) :
    cellOn S (roundsOn M S c' k) y = cellOn S (roundsOn M S c k) y := by
  unfold cellOn
  refine filter_congr fun z hz => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (eq_iff_of_ordEqOn h hz hy).symm
  · rw [roundsOn_congr_ord M h hk hz, roundsOn_congr_ord M h hk hy]

/-- Colourings with the same order type on `S` give the same output of `Cut` inside `S`, for
every `t`: `Cut` reads the starting colours only through the cells of the two snapshots and the
colours after `5 t + 1 ≥ 1` rounds. -/
theorem cut_congr_ord (A : Mat n) {S : Finset (Fin n)} {c c' : Fin n → ℕ} (h : OrdEqOn S c c')
    (t : ℕ) {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) : cut A S c' t x y = cut A S c t x y := by
  have hR : ∀ u v, v ∈ S → cutR A S c' t u v = cutR A S c t u v := by
    intro u v hv
    unfold cutR
    rw [cellOn_roundsOn_congr_ord A h t hv]
  have hF : ∀ u v, v ∈ S → cutFull A S c' t u v = cutFull A S c t u v := by
    intro u v hv
    unfold cutFull
    rw [cellOn_roundsOn_congr_ord A h (5 * t) hv]
    refine decide_eq_decide.2 ⟨fun hh z hz => ?_, fun hh z hz => ?_⟩
    · rw [← hR u z (filter_subset _ _ hz)]
      exact hh z hz
    · rw [hR u z (filter_subset _ _ hz)]
      exact hh z hz
  have hC : ∀ u v, v ∈ S → cutC A S c' t u v = cutC A S c t u v := by
    intro u v hv
    unfold cutC
    rw [hR u v hv, hF u v hv]
  unfold cut symBy
  rw [roundsOn_congr_ord A h (Nat.le_add_left 1 _) hx,
    roundsOn_congr_ord A h (Nat.le_add_left 1 _) hy, hC x y hy, hC y x hx]

end GraphLinear.Blocks
