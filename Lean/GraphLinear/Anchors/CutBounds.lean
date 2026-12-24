import GraphLinear.Anchors.Cuts

/-!
# The sizes of the cuts (`anchors lem::parities`, step P1)

A pair `{a, b}` with `a ∈ U`, `b ∉ U` and `b ∈ Y a` lies in the cut `cutPairs Y U`, and
distinct such ordered pairs give distinct pairs (`card_le_cutPairs`). For the pairs inside a set
`S` with `n ≤ 4 |S|` the cut of `U ⊆ S` has at least `(n / 8) min (|U|, |S| - |U|)` pairs
(`cut_inside`); for the crossing pairs of a split into two parts of at least `n / 4` vertices
the same bound holds with `S` the whole vertex set (`cut_cross`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random
open scoped Classical

variable {n : ℕ}

/-- A pair `{a, b}` with `a ∈ U`, `b ∉ U` and `b ∈ Y a` lies in the cut of `U`. -/
theorem mem_cutPairs {Y : Fin n → Finset (Fin n)} {U : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ U) (hb : b ∉ U) (hab : b ∈ Y a) (hd : ¬ (s(a, b) : Sym2 (Fin n)).IsDiag) :
    (⟨s(a, b), hd⟩ : Pair n) ∈ cutPairs Y U := by
  have hf : (U.filter fun v => ∃ u ∈ Y v, (s(a, b) : Sym2 (Fin n)) = s(v, u)) = {a} := by
    ext v
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hv, u, -, he⟩
      rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1.symm
      · exact absurd (h2 ▸ hv) hb
    · rintro rfl
      exact ⟨ha, b, hab, rfl⟩
  unfold cutPairs
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rw [show (U.filter fun v => ∃ u ∈ Y v, (⟨s(a, b), hd⟩ : Pair n).1 = s(v, u)) = {a} from hf,
    card_singleton]
  exact odd_one

/-- **The cut contains the ordered pairs leaving `U` along `Y`**: a set `D` of ordered pairs
`(a, b)` with `a ∈ U`, `b ∉ U` and `b ∈ Y a` has at most as many elements as the cut of `U`. -/
theorem card_le_cutPairs (Y : Fin n → Finset (Fin n)) (U : Finset (Fin n))
    (D : Finset (Fin n × Fin n)) (hD : ∀ q ∈ D, q.1 ∈ U ∧ q.2 ∉ U ∧ q.2 ∈ Y q.1) :
    #D ≤ #(cutPairs Y U) := by
  have hinj : Set.InjOn (fun q : Fin n × Fin n => (s(q.1, q.2) : Sym2 (Fin n))) ↑D := by
    rintro ⟨a, b⟩ hq ⟨a', b'⟩ hq' he
    have h1 := hD _ hq
    have h2 := hD _ hq'
    simp only at he h1 h2
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · rfl
    · exact absurd h1.1 h2.2.1
  rw [← card_image_of_injOn hinj,
    ← card_map (Function.Embedding.subtype fun e : Sym2 (Fin n) => ¬ e.IsDiag)]
  refine card_le_card fun e he => ?_
  obtain ⟨⟨a, b⟩, hq, rfl⟩ := mem_image.1 he
  have h := hD _ hq
  have hd : ¬ (s(a, b) : Sym2 (Fin n)).IsDiag := by
    rw [Sym2.mk_isDiag_iff]
    rintro rfl
    exact h.2.1 h.1
  exact mem_map.2 ⟨⟨s(a, b), hd⟩, mem_cutPairs h.1 h.2.1 h.2.2 hd, rfl⟩

/-- `n min (u, w) ≤ 8 u w` for `n ≤ 4 (u + w)`. -/
theorem CutBounds.min_mul_le {n u w : ℕ} (h : n ≤ 4 * (u + w)) : n * min u w ≤ 8 * (u * w) := by
  rcases le_total u w with huw | huw
  · rw [min_eq_left huw]
    nlinarith [Nat.mul_le_mul_right u h]
  · rw [min_eq_right huw]
    nlinarith [Nat.mul_le_mul_right w h]

/-- **`lem::parities`, step P1, the pairs inside a set**: for `n ≤ 4 |S|` and `U ⊆ S` the cut
of `U` inside `S` has `|U| (|S| - |U|) ≥ (n / 8) min (|U|, |S| - |U|)` pairs. -/
theorem cut_inside {S : Finset (Fin n)} (hS : n ≤ 4 * #S) :
    ∀ U ⊆ S, n * min #U (#S - #U) ≤ 8 * #(cutPairs (fun v => S.erase v) U) := by
  intro U hU
  have hcard : #(S \ U) + #U = #S := card_sdiff_add_card_eq_card hU
  have hD : #(U ×ˢ (S \ U)) ≤ #(cutPairs (fun v => S.erase v) U) := by
    refine card_le_cutPairs _ U _ fun q hq => ?_
    obtain ⟨h1, h2⟩ := mem_product.1 hq
    obtain ⟨h2S, h2U⟩ := mem_sdiff.1 h2
    refine ⟨h1, h2U, mem_erase.2 ⟨fun he => h2U (he ▸ h1), h2S⟩⟩
  rw [card_product] at hD
  have e : #S - #U = #(S \ U) := by omega
  rw [e]
  refine (CutBounds.min_mul_le (by omega)).trans (Nat.mul_le_mul_left 8 hD)

/-- The arithmetic of the crossing cut: if `p q ≤ p' q'`, then `2 p q ≤ p q' + p' q` (by
`(p q' + p' q)² ≥ 4 p q' p' q ≥ 4 (p q)²`), hence `n (p + q) ≤ 8 (p q' + p' q)` when both parts
`p + p'` and `q + q'` have at least `n / 4` vertices. -/
theorem CutBounds.cross_arith {n p p' q q' : ℕ} (ha : n ≤ 4 * (p + p')) (hb : n ≤ 4 * (q + q'))
    (h : p * q ≤ p' * q') : n * (p + q) ≤ 8 * (p * q' + p' * q) := by
  have hkey : 2 * (p * q) ≤ p * q' + p' * q := by
    by_contra hc
    push Not at hc
    have h1 : (p * q' + p' * q) * (p * q' + p' * q) < (2 * (p * q)) * (2 * (p * q)) :=
      Nat.mul_self_lt_mul_self hc
    have h2 : (2 * (p * q)) * (2 * (p * q)) ≤ 4 * ((p * q) * (p' * q')) := by
      nlinarith [Nat.mul_le_mul_left (p * q) h]
    have h3 : 4 * ((p * q) * (p' * q')) ≤ (p * q' + p' * q) * (p * q' + p' * q) := by
      zify
      nlinarith [sq_nonneg ((p : ℤ) * q' - p' * q)]
    omega
  nlinarith [Nat.mul_le_mul_right p hb, Nat.mul_le_mul_right q ha]

/-- **`lem::parities`, step P1, the crossing pairs of a split**: for a split of the vertices
into two parts of at least `n / 4` vertices, the cut of `U` among the crossing pairs has at
least `(n / 8) min (|U|, n - |U|)` pairs (`x + y - 2 x y ≥ min (x + y, 2 - x - y) / 2` for the
proportions `x`, `y` of the two parts in `U`). -/
theorem cut_cross {X₀ : Finset (Fin n)} (h0 : n ≤ 4 * #X₀) (h1 : n ≤ 4 * #X₀ᶜ) :
    ∀ U ⊆ (univ : Finset (Fin n)), n * min #U (#(univ : Finset (Fin n)) - #U) ≤
      8 * #(cutPairs (fun v => if v ∈ X₀ then X₀ᶜ else X₀) U) := by
  intro U _
  set p := #(X₀.filter (· ∈ U)) with hp
  set p' := #(X₀.filter (· ∉ U)) with hp'
  set q := #(X₀ᶜ.filter (· ∈ U)) with hq
  set q' := #(X₀ᶜ.filter (· ∉ U)) with hq'
  have ha : p + p' = #X₀ := card_filter_add_card_filter_not _
  have hb : q + q' = #X₀ᶜ := card_filter_add_card_filter_not _
  have hn : #X₀ + #X₀ᶜ = n := by rw [card_add_card_compl, Fintype.card_fin]
  have hU : p + q = #U := by
    rw [← card_filter_add_card_filter_not (s := U) (fun v => v ∈ X₀)]
    have e1 : X₀.filter (· ∈ U) = U.filter fun v => v ∈ X₀ := by
      ext v
      simp only [mem_filter]
      tauto
    have e2 : X₀ᶜ.filter (· ∈ U) = U.filter fun v => ¬ v ∈ X₀ := by
      ext v
      simp only [mem_filter, mem_compl]
      tauto
    rw [hp, hq, e1, e2]
  have hcut : p * q' + q * p' ≤ #(cutPairs (fun v => if v ∈ X₀ then X₀ᶜ else X₀) U) := by
    have hdisj : Disjoint ((X₀.filter (· ∈ U)) ×ˢ (X₀ᶜ.filter (· ∉ U)))
        ((X₀ᶜ.filter (· ∈ U)) ×ˢ (X₀.filter (· ∉ U))) := by
      rw [disjoint_left]
      intro r hr hr'
      have h1 := (mem_filter.1 (mem_product.1 hr).1).1
      have h2 := (mem_filter.1 (mem_product.1 hr').1).1
      exact (mem_compl.1 h2) h1
    rw [← card_product, ← card_product, ← card_union_of_disjoint hdisj]
    refine card_le_cutPairs _ U _ fun r hr => ?_
    rcases mem_union.1 hr with hr | hr
    · obtain ⟨ha', hb'⟩ := mem_product.1 hr
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha'
      obtain ⟨hb1, hb2⟩ := mem_filter.1 hb'
      refine ⟨ha2, hb2, ?_⟩
      rw [ite_eq_left ha1]
      exact hb1
    · obtain ⟨ha', hb'⟩ := mem_product.1 hr
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha'
      obtain ⟨hb1, hb2⟩ := mem_filter.1 hb'
      refine ⟨ha2, hb2, ?_⟩
      rw [ite_eq_right (mem_compl.1 ha1)]
      exact hb1
  have hrest : #(univ : Finset (Fin n)) - #U = p' + q' := by
    rw [card_univ, Fintype.card_fin]
    omega
  rw [hrest, ← hU]
  refine le_trans ?_ (Nat.mul_le_mul_left 8 hcut)
  rcases le_total (p * q) (p' * q') with hpq | hpq
  · have key := CutBounds.cross_arith (n := n) (p := p) (p' := p') (q := q) (q' := q')
      (by omega) (by omega) hpq
    refine le_trans (Nat.mul_le_mul_left n (min_le_left _ _)) ?_
    linarith
  · have key := CutBounds.cross_arith (n := n) (p := p') (p' := p) (q := q') (q' := q)
      (by omega) (by omega) hpq
    refine le_trans (Nat.mul_le_mul_left n (min_le_right _ _)) ?_
    linarith

end Anchors

end GraphLinear
