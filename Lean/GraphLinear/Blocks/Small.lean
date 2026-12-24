import GraphLinear.Blocks.SmallHalves

/-!
# Joining at most one other component

refinement lem::small: if `A` differs from `B` by block changes on the starting cells, `U` is a
union of starting cells and `X` is a component of `B[U]` with at most `t` points, then the
components of `Cut(A, Q_0, t)[U]` meeting `X` lie inside `X` and at most one other component of
`B[U]` of the same order.
-/

namespace GraphLinear.Blocks

open Finset Components

variable {n : ℕ}

namespace SmallProof

/-! ### A join -/

/-- **refinement lem::small, the join**: let `u → v` be an entry one of the cleared matrix
between two different components `X ∋ u` and `Y ∋ v` of `B[U]`, one of which has at most `t`
points. Then `|X| = |Y|`, and there is a vector `w` (namely `Pᵗ 1_C`, `C = Q_t(v)`) that is
constant on the cells of `Q_{2t}` inside `U`, positive on `X ∪ Y` and zero on the rest of `U`. -/
theorem small_join {A B : Mat n} {S U : Finset (Fin n)} {c : Fin n → ℕ} {t : ℕ}
    (hB : IsSymmOn B U) (hAB : BlockChange S c A B) (hU : IsUnionOn S c U) (ht : 1 ≤ t)
    {X Y : Finset (Fin n)} (hX : X ∈ comps (offDiag B) U) (hY : Y ∈ comps (offDiag B) U)
    (hXY : X ≠ Y) {u v : Fin n} (hu : u ∈ X) (hv : v ∈ Y) (hE : cutC A S c t u v = true)
    (hs : #X ≤ t ∨ #Y ≤ t) :
    #X = #Y ∧ ∃ w : Fin n → ℚ, ConstOn U (roundsOn A S c (2 * t)) w ∧
      (∀ z ∈ X ∪ Y, 0 < w z) ∧ ∀ z ∈ U, z ∉ X ∪ Y → w z = 0 := by
  have hvS := hU.1 (subset_of_mem_comps hY hv)
  have hwc : ConstOn U (roundsOn A S c (t + t))
      (walkB B U (ind (cellOn S (roundsOn A S c t) v)) t) :=
    walkB_constOn hAB hU (ind_cellOn_constOn hU.1 _ v) t
  have hφc : ConstOn U (roundsOn A S c (t + t + t))
      (walkB B U (invOn (walkB B U (ind (cellOn S (roundsOn A S c t) v)) t)) t) :=
    walkB_constOn hAB hU (constOn_invOn hwc) t
  have h3 : t + t + t = 3 * t := by omega
  have h2 : t + t = 2 * t := by omega
  rw [h3] at hφc
  rw [h2] at hwc
  have hsum := small_sum_eq hB hAB hU ht hX hY hXY hu hv hE hφc
  rw [sum_inter_walkB_invOn hB hX, sum_inter_walkB_invOn hB hY] at hsum
  have hcard : #(X.filter fun z => 0 < walkB B U (ind (cellOn S (roundsOn A S c t) v)) t z) =
      #(Y.filter fun z => 0 < walkB B U (ind (cellOn S (roundsOn A S c t) v)) t z) := by
    exact_mod_cast hsum
  obtain ⟨u', -, -, -, -, hCsub, hCX⟩ := small_two_halves hB hAB hU ht hX hY hXY hu hv hE
  have hgX := card_pos_walkB_ge hB hX hCX t
  have hgY := card_pos_walkB_ge hB hY
    ⟨v, mem_inter.2 ⟨self_mem_cellOn (roundsOn A S c t) hvS, hv⟩⟩ t
  have hleX : #(X.filter fun z => 0 < walkB B U (ind (cellOn S (roundsOn A S c t) v)) t z) ≤
      #X := card_le_card (filter_subset _ _)
  have hleY : #(Y.filter fun z => 0 < walkB B U (ind (cellOn S (roundsOn A S c t) v)) t z) ≤
      #Y := card_le_card (filter_subset _ _)
  have hXfull : ∀ z ∈ X, 0 < walkB B U (ind (cellOn S (roundsOn A S c t) v)) t z :=
    filter_eq_self.1 (eq_of_subset_of_card_le (filter_subset _ _) (by omega))
  have hYfull : ∀ z ∈ Y, 0 < walkB B U (ind (cellOn S (roundsOn A S c t) v)) t z :=
    filter_eq_self.1 (eq_of_subset_of_card_le (filter_subset _ _) (by omega))
  refine ⟨by omega, walkB B U (ind (cellOn S (roundsOn A S c t) v)) t, hwc, ?_, ?_⟩
  · intro z hz
    rcases mem_union.1 hz with h | h
    · exact hXfull z h
    · exact hYfull z h
  · intro z hzU hz
    have hZ := compAt_mem_comps (offDiag B) hzU
    have hzZ := mem_compAt_self (offDiag B) U z
    refine walkB_eq_zero hZ (fun y hy => ?_) t z hzZ
    show ind (cellOn S (roundsOn A S c t) v) y = 0
    unfold ind
    rw [ite_eq_right]
    intro hyC
    rcases mem_union.1 (hCsub hyC) with h | h
    · have hXZ : X = compAt (offDiag B) U z := by
        by_contra hne
        exact disjoint_left.1 (disjoint_of_mem_comps hX hZ hne) h hy
      exact hz (mem_union_left _ (hXZ ▸ hzZ))
    · have hYZ : Y = compAt (offDiag B) U z := by
        by_contra hne
        exact disjoint_left.1 (disjoint_of_mem_comps hY hZ hne) h hy
      exact hz (mem_union_right _ (hYZ ▸ hzZ))

/-! ### No third component -/

/-- **refinement lem::small, the last step** ("no third component"): let `W ⊆ U` be closed under the
entries one of `B` inside `U` (a union of components of `B[U]`), and let `w` be constant on the
cells of `Q_{2t}` inside `U`, positive on `W` and zero on `U \ W`. Then no entry one of the cleared
matrix joins `W` to `U \ W`: such an entry `a → b` would give `b'` of the `Q_{5t}` colour of `b`
with `B_{ab'} = 1` (`small_late`), on the side of `a`, and `w_b = w_{b'}`. -/
theorem small_third {A B : Mat n} {S U : Finset (Fin n)} {c : Fin n → ℕ} {t : ℕ}
    (hB : IsSymmOn B U) (hAB : BlockChange S c A B) (hU : IsUnionOn S c U)
    {W : Finset (Fin n)} (hWU : W ⊆ U) (hW : ∀ a ∈ W, ∀ b ∈ U, B a b = true → b ∈ W)
    {w : Fin n → ℚ} (hw : ConstOn U (roundsOn A S c (2 * t)) w) (hpos : ∀ z ∈ W, 0 < w z)
    (hzero : ∀ z ∈ U, z ∉ W → w z = 0) {a b : Fin n} (ha : a ∈ U) (hb : b ∈ U)
    (hE : cutC A S c t a b = true) : a ∈ W ↔ b ∈ W := by
  have hW' : ∀ a ∈ U, ∀ b ∈ W, B a b = true → a ∈ W := fun a ha b hb h =>
    hW b hb a ha (by rw [hB b (hWU hb) a ha]; exact h)
  by_contra hne
  have hBab : B a b = false := by
    by_contra h
    have h' : B a b = true := by simpa using h
    exact hne ⟨fun haW => hW a haW b hb h', fun hbW => hW' a ha b hbW h'⟩
  obtain ⟨b', hb', hBab'⟩ := small_late hAB t (hU.1 ha) (hU.1 hb) hE hBab
  have hb'S := (mem_cellOn.1 hb').1
  have hb'U : b' ∈ U :=
    (hU.roundsOn A (5 * t)).2 b (hU.1 hb) b' hb'S (mem_cellOn.1 hb').2.symm hb
  have hwb : w b' = w b := hw b' hb'U b hb
    (roundsOn_refinesOn A S c (by omega : 2 * t ≤ 5 * t) b' hb'S b (hU.1 hb)
      (mem_cellOn.1 hb').2)
  have hiff : b' ∈ W ↔ a ∈ W :=
    ⟨fun h => hW' a ha b' h hBab', fun h => hW a h b' hb'U hBab'⟩
  by_cases haW : a ∈ W
  · have hbW : b ∉ W := fun h => hne ⟨fun _ => h, fun _ => haW⟩
    have h1 := hpos b' (hiff.2 haW)
    rw [hwb, hzero b hb hbW] at h1
    exact lt_irrefl _ h1
  · have hbW : b ∈ W := by
      by_contra h
      exact hne ⟨fun h' => absurd h' haW, fun h' => absurd h' h⟩
    have h1 := hpos b hbW
    rw [← hwb, hzero b' hb'U fun h => haW (hiff.1 h)] at h1
    exact lt_irrefl _ h1

end SmallProof

open SmallProof

/-! ### refinement lem::small -/

/-- **refinement lem::small (joining at most one other component)**. Let `B` be symmetric inside
`U` and differ from `A` by block changes on the starting cells, let `U` be a union of starting
cells, `t ≥ 1` and `E = Cut(A, Q_0, t)`. If `X` is a component of `B[U]` of order `s ≤ t`, there
is `Y`, either empty or a component of `B[U]` different from `X` and of the same order `s`, such
that every component of `E[U]` meeting `X` is contained in `X ∪ Y`. ("The algorithm need not know
`B` or `U`": `cut A S c t` depends on neither.) The hypotheses: `1 ≤ t`;
`B` symmetric inside `U`; the block change on the starting cells of the whole active set. The
symmetry of `A` is not needed. -/
theorem cut_small {A B : Mat n} {S U : Finset (Fin n)} {c : Fin n → ℕ} {t : ℕ}
    (hB : IsSymmOn B U) (hAB : BlockChange S c A B) (hU : IsUnionOn S c U) (ht : 1 ≤ t)
    {X : Finset (Fin n)} (hX : X ∈ comps (offDiag B) U) (hXt : #X ≤ t) :
    ∃ Y : Finset (Fin n), (Y = ∅ ∨ (Y ∈ comps (offDiag B) U ∧ Y ≠ X ∧ #Y = #X)) ∧
      ∀ x ∈ X, compAt (offDiag (cut A S c t)) U x ⊆ X ∪ Y := by
  have hXU := subset_of_mem_comps hX
  by_cases hex : ∃ x ∈ X, ∃ y ∈ U, y ∉ X ∧ (offDiag (cut A S c t)).Adj x y
  · obtain ⟨x, hx, y, hyU, hyX, hadj⟩ := hex
    have hY := compAt_mem_comps (offDiag B) hyU
    have hyY := mem_compAt_self (offDiag B) U y
    have hXY : X ≠ compAt (offDiag B) U y := fun h => hyX (h ▸ hyY)
    have hjoin : #X = #(compAt (offDiag B) U y) ∧ ∃ w : Fin n → ℚ,
        ConstOn U (roundsOn A S c (2 * t)) w ∧
        (∀ z ∈ X ∪ compAt (offDiag B) U y, 0 < w z) ∧
        ∀ z ∈ U, z ∉ X ∪ compAt (offDiag B) U y → w z = 0 := by
      rcases cutC_of_offDiag_cut hadj with h | h
      · exact small_join hB hAB hU ht hX hY hXY hx hyY h (Or.inl hXt)
      · have h' := small_join hB hAB hU ht hY hX hXY.symm hyY hx h (Or.inr hXt)
        rw [union_comm] at h'
        exact ⟨h'.1.symm, h'.2⟩
    obtain ⟨hcard, w, hwc, hpos, hzero⟩ := hjoin
    have hWU : X ∪ compAt (offDiag B) U y ⊆ U := union_subset hXU (subset_of_mem_comps hY)
    have hW : ∀ a ∈ X ∪ compAt (offDiag B) U y, ∀ b ∈ U, B a b = true →
        b ∈ X ∪ compAt (offDiag B) U y := by
      intro a ha b hb h
      rcases mem_union.1 ha with h' | h'
      · exact mem_union_left _ (mem_of_entry_of_mem_comps hX h' hb h)
      · exact mem_union_right _ (mem_of_entry_of_mem_comps hY h' hb h)
    refine ⟨compAt (offDiag B) U y, Or.inr ⟨hY, hXY.symm, hcard.symm⟩, fun x' hx' => ?_⟩
    refine compAt_subset_of_closed (fun a ha b hb hab => ?_) (mem_union_left _ hx')
    rcases cutC_of_offDiag_cut hab with h | h
    · exact (small_third hB hAB hU hWU hW hwc hpos hzero (hWU ha) hb h).1 ha
    · exact (small_third hB hAB hU hWU hW hwc hpos hzero hb (hWU ha) h).2 ha
  · refine ⟨∅, Or.inl rfl, fun x hx => ?_⟩
    rw [union_empty]
    refine compAt_subset_of_closed (fun a ha b hb hab => ?_) hx
    by_contra hbX
    exact hex ⟨a, ha, b, hb, hbX, hab⟩

/-- refinement lem::small in the form used by components lem::active: the component in `E[U]` of
a point of a component `X` of `B[U]` of order at most `t` has at most `2 |X| ≤ 2t` points. -/
theorem card_compAt_cut_le {A B : Mat n} {S U : Finset (Fin n)} {c : Fin n → ℕ} {t : ℕ}
    (hB : IsSymmOn B U) (hAB : BlockChange S c A B) (hU : IsUnionOn S c U) (ht : 1 ≤ t)
    {X : Finset (Fin n)} (hX : X ∈ comps (offDiag B) U) (hXt : #X ≤ t) {x : Fin n}
    (hx : x ∈ X) : #(compAt (offDiag (cut A S c t)) U x) ≤ 2 * #X := by
  obtain ⟨Y, hY, hsub⟩ := cut_small hB hAB hU ht hX hXt
  have h1 := (card_le_card (hsub x hx)).trans (card_union_le X Y)
  rcases hY with rfl | ⟨-, -, h⟩
  · rw [card_empty] at h1
    omega
  · omega

end GraphLinear.Blocks
