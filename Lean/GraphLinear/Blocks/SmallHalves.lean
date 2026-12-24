import GraphLinear.Blocks.SmallWalk
import GraphLinear.Blocks.Cut

/-!
# The two halves of refinement lem::small

An edge of the cleared matrix of `Cut` between two components `X`, `Y` of `B[U]` splits the
`Q_t` cell of its end exactly in half between `X` and `Y`, and the sums of every function
constant on the cells of `Q_{3t}` over the two halves agree.
-/

namespace GraphLinear.Blocks.SmallProof

open Finset Components

variable {n : ℕ}

/-! ### Two halves -/

/-- **refinement lem::small, the common part of the first two steps**: if the entry `(u, v)`
survives in the cleared matrix and `B_uv = 0`, then on the `Q_t` cell of `v` the row of `R` at `u`
is the complement of the row of `B` ("the early change at `u` on `C = Q_t(v)` differs from the bit
relating `A` to `B` there"). -/
theorem cutR_eq_not_of_cutC {A B : Mat n} {S : Finset (Fin n)} {c : Fin n → ℕ}
    (hAB : BlockChange S c A B) (t : ℕ) {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S)
    (hE : cutC A S c t u v = true) (hBuv : B u v = false) {z : Fin n}
    (hz : z ∈ cellOn S (roundsOn A S c t) v) : cutR A S c t u z = !B u z := by
  have hzS := (mem_cellOn.1 hz).1
  have hcz : c z = c v :=
    roundsOn_refinesOn A S c (Nat.zero_le t) z hzS v hv (mem_cellOn.1 hz).2
  have h1 := hAB u hu u hu z hzS v hv rfl hcz
  have h4 : cutR A S c t u v = true := cutR_of_cutC hE
  rw [cutR_of_mem_cellOn A S c t u (self_mem_cellOn _ hv)] at h4
  rw [cutR_of_mem_cellOn A S c t u hz]
  rw [hBuv] at h1
  have key : ∀ a b a' e : Bool, xor a b = xor a' false → xor a' e = true → xor a e = !b := by
    decide
  exact key _ _ _ _ h1 h4

/-- **refinement lem::small, a half**: "`u` has at least `|C| / 2` neighbours in `C` in `B`; this is
necessary also at a tie". -/
theorem small_half {A B : Mat n} {S : Finset (Fin n)} {c : Fin n → ℕ}
    (hAB : BlockChange S c A B) (t : ℕ) {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S)
    (hE : cutC A S c t u v = true) (hBuv : B u v = false) :
    #(cellOn S (roundsOn A S c t) v) ≤
      2 * #(rowOn B (cellOn S (roundsOn A S c t) v) u) := by
  have h1 := two_mul_card_filter_xor_maj_le (cellOn S (roundsOn A S c t) v) fun z => A u z
  have he : ((cellOn S (roundsOn A S c t) v).filter fun z =>
      xor (A u z) (maj (cellOn S (roundsOn A S c t) v) fun y => A u y) = true) =
      (cellOn S (roundsOn A S c t) v).filter fun z => ¬ B u z = true := by
    refine filter_congr fun z hz => ?_
    rw [← cutR_of_mem_cellOn A S c t u hz, cutR_eq_not_of_cutC hAB t hu hv hE hBuv hz]
    cases B u z <;> simp
  rw [he, filter_not, card_sdiff_of_subset (filter_subset _ _)] at h1
  have hle : #((cellOn S (roundsOn A S c t) v).filter fun z => B u z = true) ≤
      #(cellOn S (roundsOn A S c t) v) := card_le_card (filter_subset _ _)
  show _ ≤ 2 * #((cellOn S (roundsOn A S c t) v).filter fun z => B u z = true)
  omega

/-- **refinement lem::small, the late cell**: "the entry survived the clearing step, so some `v'` in
this late cell is a `B` neighbour of `u`" (`v' = u` is possible when `B` has a loop). -/
theorem small_late {A B : Mat n} {S : Finset (Fin n)} {c : Fin n → ℕ}
    (hAB : BlockChange S c A B) (t : ℕ) {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S)
    (hE : cutC A S c t u v = true) (hBuv : B u v = false) :
    ∃ v' ∈ cellOn S (roundsOn A S c (5 * t)) v, B u v' = true := by
  have hfull : cutFull A S c t u v = false := by
    have hE' := hE
    unfold cutC at hE'
    revert hE'
    cases cutFull A S c t u v <;> simp
  have hne : ¬ ∀ z ∈ cellOn S (roundsOn A S c (5 * t)) v, cutR A S c t u z = true :=
    of_decide_eq_false hfull
  push Not at hne
  obtain ⟨z, hz, hzR⟩ := hne
  refine ⟨z, hz, ?_⟩
  have hzC : z ∈ cellOn S (roundsOn A S c t) v :=
    mem_cellOn.2 ⟨(mem_cellOn.1 hz).1,
      roundsOn_refinesOn A S c (by omega : t ≤ 5 * t) z (mem_cellOn.1 hz).1 v hv
        (mem_cellOn.1 hz).2⟩
  rw [cutR_eq_not_of_cutC hAB t hu hv hE hBuv hzC] at hzR
  revert hzR
  cases B u z <;> simp

/-- **refinement lem::small, back along a late cell**: "by equality of the late colours of `v`,
`v'`, the point `v` has a `B` neighbour `u'` of the round `5t - 1` colour of `u`". For every `k`: if
`v` and `v'` have equal colours after `k + 1` rounds and `B_{v'u} = 1`, then `B_{vu'} = 1` for some
`u'` with the colour of `u` after `k` rounds. -/
theorem small_back {A B : Mat n} {S : Finset (Fin n)} {c : Fin n → ℕ}
    (hAB : BlockChange S c A B) (k : ℕ) {v v' u : Fin n} (hv : v ∈ S) (hv' : v' ∈ S)
    (hu : u ∈ S) (h : roundsOn A S c (k + 1) v = roundsOn A S c (k + 1) v')
    (hBvu : B v' u = true) : ∃ u' ∈ cellOn S (roundsOn A S c k) u, B v u' = true := by
  have hcnt := card_rowOn_cell_eq_of_blockChange hAB
    (roundsOn_refinesOn A S c (Nat.zero_le k)) hv hv' h (roundsOn A S c k u)
  have hpos : 0 < #((rowOn B S v').filter (fun z => roundsOn A S c k z = roundsOn A S c k u)) :=
    card_pos.2 ⟨u, mem_filter.2 ⟨mem_rowOn.2 ⟨hu, hBvu⟩, rfl⟩⟩
  rw [← hcnt] at hpos
  obtain ⟨u', hu'⟩ := card_pos.1 hpos
  rw [mem_filter, mem_rowOn] at hu'
  exact ⟨u', mem_cellOn.2 ⟨hu'.1.1, hu'.2⟩, hu'.1.2⟩

/-- **refinement lem::small, two halves**: let `u → v` be an entry one of the cleared matrix
between two different components `X ∋ u` and `Y ∋ v` of `B[U]`, and `C = Q_t(v)`. Then there is
`u' ∈ Y` with the colour of `u` after `5t - 1` rounds; the ones of the rows of `u` and of `u'` in
`C` are exactly `C ∩ X` and `C ∩ Y` ("each of `u`, `u'` meets its entire half"); `C ⊆ X ∪ Y` and
`C` meets `X` ("`C` is split exactly in half between `X`, `Y`"). -/
theorem small_two_halves {A B : Mat n} {S U : Finset (Fin n)} {c : Fin n → ℕ} {t : ℕ}
    (hB : IsSymmOn B U) (hAB : BlockChange S c A B) (hU : IsUnionOn S c U) (ht : 1 ≤ t)
    {X Y : Finset (Fin n)} (hX : X ∈ comps (offDiag B) U) (hY : Y ∈ comps (offDiag B) U)
    (hXY : X ≠ Y) {u v : Fin n} (hu : u ∈ X) (hv : v ∈ Y) (hE : cutC A S c t u v = true) :
    ∃ u' ∈ Y, roundsOn A S c (5 * t - 1) u' = roundsOn A S c (5 * t - 1) u ∧
      rowOn B (cellOn S (roundsOn A S c t) v) u = cellOn S (roundsOn A S c t) v ∩ X ∧
      rowOn B (cellOn S (roundsOn A S c t) v) u' = cellOn S (roundsOn A S c t) v ∩ Y ∧
      cellOn S (roundsOn A S c t) v ⊆ X ∪ Y ∧ (cellOn S (roundsOn A S c t) v ∩ X).Nonempty := by
  have hXU := subset_of_mem_comps hX
  have hYU := subset_of_mem_comps hY
  have hdisj := disjoint_of_mem_comps hX hY hXY
  have huU := hXU hu
  have hvU := hYU hv
  have huS := hU.1 huU
  have hvS := hU.1 hvU
  have hBuv : B u v = false := by
    by_contra hne
    have hne' : B u v = true := by simpa using hne
    exact disjoint_left.1 hdisj (mem_of_entry_of_mem_comps hX hu hvU hne') hv
  -- the late cell
  obtain ⟨v', hv', hBuv'⟩ := small_late hAB t huS hvS hE hBuv
  have hv'S := (mem_cellOn.1 hv').1
  have hv'U : v' ∈ U := (hU.roundsOn A (5 * t)).2 v hvS v' hv'S (mem_cellOn.1 hv').2.symm hvU
  -- back along the late cell
  have h5 : 5 * t - 1 + 1 = 5 * t := by omega
  have hvv' : roundsOn A S c (5 * t - 1 + 1) v = roundsOn A S c (5 * t - 1 + 1) v' := by
    rw [h5]
    exact (mem_cellOn.1 hv').2.symm
  have hBv'u : B v' u = true := by
    rw [hB v' hv'U u huU]
    exact hBuv'
  obtain ⟨u', hu', hBvu'⟩ := small_back hAB (5 * t - 1) hvS hv'S huS hvv' hBv'u
  have hu'S := (mem_cellOn.1 hu').1
  have hu'U : u' ∈ U :=
    (hU.roundsOn A (5 * t - 1)).2 u huS u' hu'S (mem_cellOn.1 hu').2.symm huU
  have hu'Y : u' ∈ Y := mem_of_entry_of_mem_comps hY hv hu'U hBvu'
  -- the two rows have equally many ones in `C`
  have ht1 : roundsOn A S c (t + 1) u' = roundsOn A S c (t + 1) u :=
    roundsOn_refinesOn A S c (by omega : t + 1 ≤ 5 * t - 1) u' hu'S u huS (mem_cellOn.1 hu').2
  have hcnt := card_rowOn_cell_eq_of_blockChange hAB
    (roundsOn_refinesOn A S c (Nat.zero_le t)) hu'S huS ht1 (roundsOn A S c t v)
  rw [rowOn_filter_eq B S (roundsOn A S c t) u' v, rowOn_filter_eq B S (roundsOn A S c t) u v]
    at hcnt
  have hcnt' : #(rowOn B (cellOn S (roundsOn A S c t) v) u') =
      #(rowOn B (cellOn S (roundsOn A S c t) v) u) := hcnt
  have hhalf := small_half hAB t huS hvS hE hBuv
  have hCU : cellOn S (roundsOn A S c t) v ⊆ U := (hU.roundsOn A t).cellOn_subset hvU
  have hsubX : rowOn B (cellOn S (roundsOn A S c t) v) u ⊆
      cellOn S (roundsOn A S c t) v ∩ X := fun z hz => by
    rw [mem_rowOn] at hz
    exact mem_inter.2 ⟨hz.1, mem_of_entry_of_mem_comps hX hu (hCU hz.1) hz.2⟩
  have hsubY : rowOn B (cellOn S (roundsOn A S c t) v) u' ⊆
      cellOn S (roundsOn A S c t) v ∩ Y := fun z hz => by
    rw [mem_rowOn] at hz
    exact mem_inter.2 ⟨hz.1, mem_of_entry_of_mem_comps hY hu'Y (hCU hz.1) hz.2⟩
  have hdisj' : Disjoint (cellOn S (roundsOn A S c t) v ∩ X)
      (cellOn S (roundsOn A S c t) v ∩ Y) :=
    hdisj.mono inter_subset_right inter_subset_right
  have hsubC : cellOn S (roundsOn A S c t) v ∩ X ∪ cellOn S (roundsOn A S c t) v ∩ Y ⊆
      cellOn S (roundsOn A S c t) v := union_subset inter_subset_left inter_subset_left
  have hunion := card_le_card hsubC
  rw [card_union_of_disjoint hdisj'] at hunion
  have h1 := card_le_card hsubX
  have h2 := card_le_card hsubY
  have hpos : 0 < #(cellOn S (roundsOn A S c t) v) := card_cellOn_pos _ hvS
  refine ⟨u', hu'Y, (mem_cellOn.1 hu').2, eq_of_subset_of_card_le hsubX (by omega),
    eq_of_subset_of_card_le hsubY (by omega), ?_, card_pos.1 (by omega)⟩
  have hall : cellOn S (roundsOn A S c t) v ∩ X ∪ cellOn S (roundsOn A S c t) v ∩ Y =
      cellOn S (roundsOn A S c t) v :=
    eq_of_subset_of_card_le hsubC (by rw [card_union_of_disjoint hdisj']; omega)
  intro z hz
  rw [← hall] at hz
  rcases mem_union.1 hz with h | h
  · exact mem_union_left _ (mem_inter.1 h).2
  · exact mem_union_right _ (mem_inter.1 h).2

/-! ### The sums over the two halves -/

/-- **refinement lem::small, the sums**: "as `5t - 1 ≥ 3t + 1`, the points `u`, `u'` have equal sums
of `φ` on their neighbours in `C`; these are precisely the sums over the two halves": for every
function `φ` that is constant on the cells of `Q_{3t}` inside `U`, the sums of `φ` over `C ∩ X` and
over `C ∩ Y` are equal. -/
theorem small_sum_eq {A B : Mat n} {S U : Finset (Fin n)} {c : Fin n → ℕ} {t : ℕ}
    (hB : IsSymmOn B U) (hAB : BlockChange S c A B) (hU : IsUnionOn S c U) (ht : 1 ≤ t)
    {X Y : Finset (Fin n)} (hX : X ∈ comps (offDiag B) U) (hY : Y ∈ comps (offDiag B) U)
    (hXY : X ≠ Y) {u v : Fin n} (hu : u ∈ X) (hv : v ∈ Y) (hE : cutC A S c t u v = true)
    {φ : Fin n → ℚ} (hφ : ConstOn U (roundsOn A S c (3 * t)) φ) :
    ∑ z ∈ cellOn S (roundsOn A S c t) v ∩ X, φ z =
      ∑ z ∈ cellOn S (roundsOn A S c t) v ∩ Y, φ z := by
  obtain ⟨u', hu'Y, hcol, hNX, hNY, -, -⟩ := small_two_halves hB hAB hU ht hX hY hXY hu hv hE
  have huS := hU.1 (subset_of_mem_comps hX hu)
  have hvU := subset_of_mem_comps hY hv
  have hu'S := hU.1 (subset_of_mem_comps hY hu'Y)
  have hCU : cellOn S (roundsOn A S c t) v ⊆ U := (hU.roundsOn A t).cellOn_subset hvU
  have hCunion : IsUnionOn S (roundsOn A S c (3 * t)) (cellOn S (roundsOn A S c t) v) :=
    ⟨cellOn_subset _ _ _, fun x hx y hy hxy hxC => mem_cellOn.2 ⟨hy, by
      rw [← (mem_cellOn.1 hxC).2]
      exact (roundsOn_refinesOn A S c (by omega : t ≤ 3 * t) x hx y hy hxy).symm⟩⟩
  have hφC : ConstOn (cellOn S (roundsOn A S c t) v) (roundsOn A S c (3 * t)) φ :=
    fun x hx y hy => hφ x (hCU hx) y (hCU hy)
  have hround : round A S (roundsOn A S c (3 * t)) u = round A S (roundsOn A S c (3 * t)) u' :=
    (roundsOn_refinesOn A S c (by omega : 3 * t + 1 ≤ 5 * t - 1) u' hu'S u huS hcol).symm
  rw [← hNX, ← hNY]
  exact sum_rowOn_eq_of_round_eq hAB (roundsOn_refinesOn A S c (Nat.zero_le _)) hCunion hφC
    huS hu'S hround

end GraphLinear.Blocks.SmallProof
