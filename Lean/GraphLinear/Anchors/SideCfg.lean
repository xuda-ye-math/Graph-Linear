import GraphLinear.Anchors.InnerLaw
import GraphLinear.Anchors.FibreNames
import GraphLinear.Anchors.Exposure
import GraphLinear.Anchors.MaskComponent

/-!
# The naming of one side given its configuration (`anchors lem::success`, S2, S5-S8)

Inside the parity event of a side and an event that does not read the free bits, the naming
procedure on the reservoir declines with relative probability at most `exp (-c N^(2/3))`
(`decline_given_parities`); with the adaptive exposure this holds on the event of each good
configuration (`side_cfg_le`) and, summed over the configurations, on the event of the side
(`side_good_le`). On the mask property every side that passes its tests has a good
configuration (`goodCfg_of_maskGood`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- **`lem::success`, the conditional law in its general form** (steps S5-S8 for one
configuration): for the layers with `α = d / N`, inside the parity event `Par S A` and any event
`Loc` that does not depend on the free bits (the auxiliary bits inside `W` and on the rows
`W × L'`, the fair bits of `H`) and on which the pairs of `H` are masked, the naming procedure
on `(W, P)` declines with relative probability at most `exp (-c N^(2/3))`. -/
theorem decline_given_parities {c : ℝ} {N₀ : ℕ} (hnames : NamesDecline c N₀) {N : ℕ}
    (hN : N₀ ≤ N) (hd : 2 * dAux ≤ N) {β : ℝ} {pe : Sym2 (Fin n) → ℝ}
    (hθ : IsRates (rates ((dAux : ℝ) / N) β pe)) {S W L' τ : Finset (Fin n)} {H : Graph n}
    (hanc : Anchor S W L' τ H) (hL : N ≤ 64 * #L') (A : Finset (Fin n)) {P : Cells n}
    (hres : Reservoir N W P) {Loc : Set (Bits n)}
    (hLoc : DetBy (↑(layerPos Layer.aux (crossBlock W W) ∪ rowPos W L' H) :
      Set (Layer × Pair n))ᶜ (· ∈ Loc))
    (hmask : Loc ⊆ MaskEv H) :
    Trials.prob (rates ((dAux : ℝ) / N) β pe)
        ({y | batches (graphOf y) W P N = none} ∩ (ParEv S A ∩ Loc)) ≤
      Real.exp (-c * (N : ℝ) ^ ((2 : ℝ) / 3)) *
        Trials.prob (rates ((dAux : ℝ) / N) β pe) (ParEv S A ∩ Loc) := by
  have hbias := row_bias_le hd hL
  have hN0 : (0 : ℝ) < N := by
    have h1 : 0 < dAux := by norm_num [dAux]
    have : (0 : ℕ) < N := by omega
    exact_mod_cast this
  have hα0 : (0 : ℝ) ≤ (dAux : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hN0.le
  have hcb : CondBdd (↑(layerPos Layer.aux (crossBlock W W)) : Set (Layer × Pair n))
      (innerWeight ((dAux : ℝ) / N) β pe S A W L' H) ((dAux : ℝ) / (4 * N))
        (4 * (dAux : ℝ) / N) := by
    refine (condBdd_rows hθ hanc A hα0 hbias.1 hbias.2).mono_bounds (le_of_eq ?_) (le_of_eq ?_)
    · field_simp
    · ring
  -- the free positions outside `W` do not touch the pairs inside `W`
  have hWL : Disjoint W L' := Finset.disjoint_of_subset_right hanc.subL hanc.disj
  have hrow : ∀ z ∈ rowPos W L' H, z.2.1 ∉ (crossBlock W W).edgeSet := by
    intro z hz hzW
    rcases Finset.mem_union.1 hz with h1 | h1
    · obtain ⟨u, hu, huL⟩ := exists_mem_of_mem_crossBlock (mem_layerPos.1 h1).2
      exact Finset.disjoint_left.1 hWL (mem_of_mem_crossBlock_self hzW u hu) huL
    · obtain ⟨u, hu⟩ : ∃ u, u ∈ z.2.1 := by
        induction z.2.1 using Sym2.ind with
        | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
      exact Finset.disjoint_left.1 hanc.disj (mem_of_mem_crossBlock_self hzW u hu)
        (hanc.conn.mem_of_mem_edgeSet (mem_layerPos.1 h1).2 u hu)
  have hdisj : Disjoint (layerPos Layer.aux (crossBlock W W)) (rowPos W L' H) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact hrow z hz' (mem_layerPos.1 hz).2
  have hP : ∀ C ∈ P, C ⊆ W := by
    intro C hC v hv
    rw [← hres.cover]
    exact mem_verts.2 ⟨C, hC, hv⟩
  have hE : DetBy (↑(rowPos W L' H) : Set (Layer × Pair n))ᶜ
      (({y | batches (graphOf y) W P N = none} : Set (Bits n)).indicator
        (1 : Bits n → ℝ)) :=
    detBy_indicator_preimage (batches_detBy hP N hrow) {none}
  -- the weight of the parity event
  have e1 : ∀ X : Set (Bits n), X ⊆ MaskEv H →
      Trials.prob (rates ((dAux : ℝ) / N) β pe) (ParEv S A ∩ X) =
        wprob (parWeight ((dAux : ℝ) / N) β pe S A H) X := by
    intro X hX
    unfold parWeight
    rw [wprob_mul_indicator]
    show wprob _ _ = wprob _ _
    congr 1
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, hX h2⟩
    · rintro ⟨h2, h1, -⟩
      exact ⟨h1, h2⟩
  have e2 : ({y | batches (graphOf y) W P N = none} ∩ (ParEv S A ∩ Loc) : Set (Bits n)) =
      ParEv S A ∩ ({y | batches (graphOf y) W P N = none} ∩ Loc) := by
    ext y
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h1, h3⟩
    · rintro ⟨h2, h1, h3⟩
      exact ⟨h1, h2, h3⟩
  have e4 := e1 ({y | batches (graphOf y) W P N = none} ∩ Loc)
    (fun y hy => hmask (Set.mem_of_mem_inter_right hy))
  rw [e2, e4, e1 _ hmask]
  refine wprob_inter_le_of_fibre _ hLoc fun x _ => ?_
  rw [fibreSum_union hdisj, fibreSum_union hdisj]
  have e3 : fibreSum (rowPos W L' H)
      (fun y => parWeight ((dAux : ℝ) / N) β pe S A H y *
        ({y | batches (graphOf y) W P N = none} : Set (Bits n)).indicator 1 y) =
      fun y => innerWeight ((dAux : ℝ) / N) β pe S A W L' H y *
        ({y | batches (graphOf y) W P N = none} : Set (Bits n)).indicator 1 y := by
    funext y
    exact fibreSum_mul_of_detBy _ hE _ y
  rw [e3]
  exact fibre_names_le hnames hN hres hcb x

/-- **`lem::success`, steps S5-S8 for one configuration**: on the event `{V_i = S, cfg = c}`
of a good configuration the naming procedure of the side declines with relative probability at
most `exp (-c N^(2/3))`, `N = |S|`. -/
theorem side_cfg_le {c₀ : ℝ} {N₀ : ℕ} (hnames : NamesDecline c₀ N₀) {S : Finset (Fin n)}
    (hN : N₀ ≤ #S) (hd : 2 * dAux ≤ #S) {β : ℝ} {pe : Sym2 (Fin n) → ℝ}
    (hθ : IsRates (rates ((dAux : ℝ) / #S) β pe)) (i : ℕ) {c : Cfg n} (hc : GoodCfg S c) :
    Trials.prob (rates ((dAux : ℝ) / #S) β pe)
        ({y | batches (graphOf y) c.W c.P #S = none} ∩
          {y | sideSet (graphOf y) i = S ∧ cfg S y = c}) ≤
      Real.exp (-c₀ * (#S : ℝ) ^ ((2 : ℝ) / 3)) *
        Trials.prob (rates ((dAux : ℝ) / #S) β pe)
          {y | sideSet (graphOf y) i = S ∧ cfg S y = c} := by
  obtain ⟨hA, hR, hres, H, τ, hH, hτ, hconn, hcard⟩ := hc
  have hB₁S : c.B₁ S ⊆ S := fun v hv => (mem_sdiff.1 (mem_sdiff.1 hv).1).1
  have hB₁A : ∀ v ∈ c.B₁ S, v ∉ c.A := fun v hv => (mem_sdiff.1 (mem_sdiff.1 hv).1).2
  have hanc : Anchor S c.W (τ ∩ c.B₁ S) τ H := by
    refine ⟨fun v hv => hA (mem_sdiff.1 hv).1, fun v hv => ?_, ?_, inter_subset_left, hconn⟩
    · rcases mem_union.1 (hτ hv) with h | h
      · exact hA (hR h)
      · exact hB₁S h
    · rw [Finset.disjoint_left]
      intro v hv hv'
      rcases mem_union.1 (hτ hv') with h | h
      · exact (mem_sdiff.1 hv).2 h
      · exact hB₁A v h (mem_sdiff.1 hv).1
  obtain ⟨Loc, hLoc, hmask, heq⟩ :=
    cfg_event_eq S i c hA hR (L' := τ ∩ c.B₁ S) inter_subset_right hH
  rw [heq]
  exact decline_given_parities hnames hN hd hθ hanc hcard c.A hres hLoc hmask

/-- **`lem::success`, step S8 ("average over the actual history")**: the sum over the
configurations. Inside `{V_i = S}`, the outcomes with a good configuration at which the side
fails have relative probability at most `exp (-c N^(2/3))`. -/
theorem side_good_le {c₀ : ℝ} {N₀ : ℕ} (hnames : NamesDecline c₀ N₀) {S : Finset (Fin n)}
    (hN : N₀ ≤ #S) (hd : 2 * dAux ≤ #S) {β : ℝ} {pe : Sym2 (Fin n) → ℝ}
    (hθ : IsRates (rates ((dAux : ℝ) / #S) β pe)) (i : ℕ) :
    Trials.prob (rates ((dAux : ℝ) / #S) β pe)
        {y | graphOf y ∈ SideFails S ∧ GoodCfg S (cfg S y) ∧ sideSet (graphOf y) i = S} ≤
      Real.exp (-c₀ * (#S : ℝ) ^ ((2 : ℝ) / 3)) *
        Trials.prob (rates ((dAux : ℝ) / #S) β pe) {y | sideSet (graphOf y) i = S} := by
  have hw0 : ∀ y, 0 ≤ Trials.weight (rates ((dAux : ℝ) / #S) β pe) y := weight_nonneg hθ
  have hε0 : 0 ≤ Real.exp (-c₀ * (#S : ℝ) ^ ((2 : ℝ) / 3)) := (Real.exp_pos _).le
  have key := wprob_le_of_choice
    (fun y => Trials.weight (rates ((dAux : ℝ) / #S) β pe) y *
      ({y | sideSet (graphOf y) i = S} : Set (Bits n)).indicator 1 y) (cfg S)
    {y | graphOf y ∈ SideFails S ∧ GoodCfg S (cfg S y)}
    (ε := Real.exp (-c₀ * (#S : ℝ) ^ ((2 : ℝ) / 3))) (fun _ => (0 : ℝ)) ?_
  · rw [Finset.sum_const_zero, add_zero, wprob_mul_indicator] at key
    have e1 : ({y | graphOf y ∈ SideFails S ∧ GoodCfg S (cfg S y)} ∩
        {y | sideSet (graphOf y) i = S} : Set (Bits n)) =
        {y | graphOf y ∈ SideFails S ∧ GoodCfg S (cfg S y) ∧ sideSet (graphOf y) i = S} := by
      ext y
      exact and_assoc
    rw [e1] at key
    exact key
  · intro c
    rw [add_zero, wprob_mul_indicator, wprob_mul_indicator]
    by_cases hc : GoodCfg S c
    · have hsub : ({y | graphOf y ∈ SideFails S ∧ GoodCfg S (cfg S y)} ∩ {y | cfg S y = c}) ∩
          {y | sideSet (graphOf y) i = S} ⊆
          {y | batches (graphOf y) c.W c.P #S = none} ∩
            {y | sideSet (graphOf y) i = S ∧ cfg S y = c} := by
        rintro y ⟨⟨⟨hf, -⟩, hcy⟩, hs⟩
        have hcy' : cfg S y = c := hcy
        refine ⟨?_, hs, hcy'⟩
        have hb : batches (graphOf y) (cfg S y).W (cfg S y).P #S = none := hf.2.2
        rw [hcy'] at hb
        exact hb
      have heq : ({y | cfg S y = c} ∩ {y | sideSet (graphOf y) i = S} : Set (Bits n)) =
          {y | sideSet (graphOf y) i = S ∧ cfg S y = c} := by
        ext y
        exact and_comm
      rw [heq]
      exact (prob_mono hθ hsub).trans (side_cfg_le hnames hN hd hθ i hc)
    · have hempty : ({y | graphOf y ∈ SideFails S ∧ GoodCfg S (cfg S y)} ∩
          {y | cfg S y = c}) ∩ {y | sideSet (graphOf y) i = S} = (∅ : Set (Bits n)) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨⟨-, hg⟩, hcy⟩, -⟩
        exact hc (hcy ▸ hg)
      rw [hempty, wprob_empty]
      exact mul_nonneg hε0 (wprob_nonneg hw0 _)

/-- **`lem::success`, step S2 (deterministic)**: on the mask property with a parameter `k`,
`128 k ≤ N`, every outcome whose side passes the size and cell tests has a good configuration:
`|R| ≥ N / 32 ≥ 4 k` and `|B₁| ≥ N / 16`, so `exists_component` gives a connected part of the
mask between `R` and `B₁` covering more than `|B₁| - k ≥ N / 64` vertices of `B₁`. -/
theorem goodCfg_of_maskGood {S : Finset (Fin n)} {y : Bits n} {k : ℕ} (hk : 1 ≤ k)
    (hkS : 128 * k ≤ #S) (hs : SizesOK (graphOf y) S) (hc : CellsOK (graphOf y) S)
    (hM : MaskGood k (layerGraph Layer.mask y)) : GoodCfg S (cfg S y) := by
  have hRA : sideR (graphOf y) S ⊆ sideA (graphOf y) S := sideR_subset _ S
  have hAS : sideA (graphOf y) S ⊆ S := Finset.filter_subset _ _
  have hR := card_sideR_ge hs
  have hB₁ := card_sideB₁_ge hs hc
  have hdisj : Disjoint (sideR (graphOf y) S) (sideB₁ (graphOf y) S) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    have h2 : v ∈ sideB (graphOf y) S := (Finset.mem_sdiff.1 hv').1
    exact Finset.disjoint_left.1 (disjoint_sideA_sideB _ S) (hRA hv) h2
  obtain ⟨H, hH, τ, hτ, hconn, -, hY⟩ :=
    exists_component hM hk hdisj (by omega) (by omega)
  have hB1eq : (cfg S y).B₁ S = sideB₁ (graphOf y) S := by
    show (S \ sideA (graphOf y) S) \ sideB₀ (graphOf y) S =
      sideB (graphOf y) S \ sideB₀ (graphOf y) S
    congr 1
    ext v
    simp only [mem_sdiff, sideA, sideB, mem_filter]
    tauto
  refine ⟨hAS, hRA, side_reservoir hs hc, H, τ, ?_, ?_, hconn, ?_⟩
  · rw [hB1eq]
    exact le_inf hH (hH.trans inf_le_right)
  · rw [hB1eq]
    exact hτ
  · rw [hB1eq]
    have h1 : #(sideB₁ (graphOf y) S \ τ) + #(τ ∩ sideB₁ (graphOf y) S) =
        #(sideB₁ (graphOf y) S) := by
      rw [Finset.inter_comm]
      exact Finset.card_sdiff_add_card_inter _ _
    omega

end Anchors

end GraphLinear
