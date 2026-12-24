import GraphLinear.Kernel.Seeds
import GraphLinear.Random.BlockCount
import GraphLinear.Random.Negligible
import GraphLinear.Random.Ranges
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Small cores

`pairing lem::small` (1): for `0 ≤ n p ≤ 1/16` the kernel procedure accepts, for every naming of
the seeds, outside a negligible event. A core with `a` vertices spans at least `a` edges, so by the
union bound over the vertex sets `A` of size `a` and the sets of `a` pairs inside `A`,
`P(|C| ≥ L) ≤ ∑_{a ≥ L} C(n, a) C(C(a, 2), a) p^a ≤ (4/3) 4^(-L) ≤ e^(-b^(j+2))`; and a core with
fewer than `L = b^(j+3)` vertices passes both tests of the procedure once `n` is large.
-/

namespace GraphLinear.Pairing

open Finset Real Scales GraphLinear.Random Decomp HEGraph Kernel

variable {n : ℕ} {p : ℝ}

/-- The complete graph on the vertex set `C`: the pairs of distinct vertices of `C`. -/
def cliqueOn (C : Finset (Fin n)) : Graph n where
  Adj u v := u ≠ v ∧ u ∈ C ∧ v ∈ C
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The edges of the complete graph on `C` are the unordered pairs of distinct elements of `C`. -/
theorem edgeSet_cliqueOn (C : Finset (Fin n)) :
    (cliqueOn C).edgeSet = ↑(C.offDiag.image Sym2.mk.uncurry) := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    simp only [SimpleGraph.mem_edgeSet, coe_image, Set.mem_image, mem_coe, mem_offDiag,
      Prod.exists, Function.uncurry_apply_pair, Sym2.eq_iff]
    constructor
    · rintro ⟨huv, hu, hv⟩
      exact ⟨u, v, ⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨x, y, ⟨hx, hy, hxy⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨hxy, hx, hy⟩
      · exact ⟨hxy.symm, hy, hx⟩

/-- The complete graph on `C` has `C(|C|, 2)` edges. -/
theorem ncard_edgeSet_cliqueOn (C : Finset (Fin n)) :
    (cliqueOn C).edgeSet.ncard = (#C).choose 2 := by
  rw [edgeSet_cliqueOn, Set.ncard_coe_finset, Sym2.card_image_offDiag]

open scoped Classical in
/-- The core graph is the restriction of `G` to the pairs inside the core. -/
theorem coreGraph_eq_inf_core (G : Graph n) : coreGraph G = G ⊓ cliqueOn (core G) := by
  ext u v
  show (G.Adj u v ∧ u ∈ core G ∧ v ∈ core G) ↔ G.Adj u v ∧ (u ≠ v ∧ u ∈ core G ∧ v ∈ core G)
  exact ⟨fun h => ⟨h.1, h.1.ne, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

open scoped Classical in
/-- The core spans at least as many edges as it has vertices, because every core vertex has at
least two neighbours in the core (`kernel lem::decomposition`). -/
theorem card_core_le_ncard_edgeSet (G : Graph n) :
    #(core G) ≤ (coreGraph G).edgeSet.ncard := by
  have h := (coreGraph G).sum_degrees_eq_twice_card_edges
  have h2 : 2 * #(core G) ≤ ∑ v, coreDeg G v :=
    calc 2 * #(core G) = ∑ v ∈ core G, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ core G, coreDeg G v := sum_le_sum fun v hv => two_le_coreDeg G hv
      _ ≤ ∑ v, coreDeg G v := sum_le_sum_of_subset (subset_univ _)
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  unfold coreDeg at h2
  omega

open scoped Classical in
/-- The complete graph on an `a`-set has `C(C(a, 2), a)` subgraphs with `a` edges. -/
theorem card_subgraphs_cliqueOn {A : Finset (Fin n)} {a : ℕ} (hA : #A = a) :
    #((subgraphs (cliqueOn A)).filter fun F => F.edgeSet.ncard = a) = (a.choose 2).choose a := by
  rw [card_filter, sum_subgraphs_ncard (cliqueOn A) fun j => if j = a then 1 else 0,
    ncard_edgeSet_cliqueOn, hA]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
  split_ifs with h
  · rfl
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

open scoped Classical in
/-- The union bound of `pairing lem::small` (1): a core with at least `a₀` vertices has, for its
size `a`, a set `A` of `a` vertices and a set of `a` pairs inside `A` that are all edges; there
are `C(n, a) C(C(a, 2), a)` such choices, each present with probability `p^a`. -/
theorem prob_le_card_core_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a₀ : ℕ) :
    prob n p {G | a₀ ≤ #(core G)} ≤
      ∑ a ∈ Icc a₀ n, (n.choose a : ℝ) * ((a.choose 2).choose a : ℕ) * p ^ a := by
  set S : ℕ → Finset (Fin n) → Finset (Graph n) := fun a A =>
    (subgraphs (cliqueOn A)).filter fun F => F.edgeSet.ncard = a with hS
  have hsub : {G : Graph n | a₀ ≤ #(core G)} ⊆ ⋃ a ∈ Icc a₀ n,
      ⋃ A ∈ powersetCard a (univ : Finset (Fin n)), ⋃ F ∈ S a A, {G | F ≤ G} := by
    intro G hG
    have ha : a₀ ≤ #(core G) := hG
    have hcard : #(core G) ≤ #(coreGraph G).edgeFinset := by
      have := card_core_le_ncard_edgeSet G
      rwa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at this
    obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq hcard
    set F : Graph n := SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n))) with hFdef
    have hs' : (s : Set (Sym2 (Fin n))) ⊆ (coreGraph G).edgeSet := fun e he => by
      simpa using hs he
    have hF : F ≤ coreGraph G :=
      (SimpleGraph.fromEdgeSet_mono hs').trans (SimpleGraph.fromEdgeSet_edgeSet _).le
    have hFe : F.edgeSet.ncard = #(core G) := by
      rw [hFdef, SimpleGraph.edgeSet_fromEdgeSet]
      have : (s : Set (Sym2 (Fin n))) \ Sym2.diagSet = s := by
        ext e
        simp only [Set.mem_sdiff, mem_coe, Sym2.mem_diagSet]
        exact ⟨fun h => h.1, fun he => ⟨he, (coreGraph G).not_isDiag_of_mem_edgeSet (hs' he)⟩⟩
      rw [this, Set.ncard_coe_finset, hsc]
    have hcore : coreGraph G ≤ G ⊓ cliqueOn (core G) := (coreGraph_eq_inf_core G).le
    simp only [Set.mem_iUnion]
    refine ⟨#(core G), mem_Icc.mpr ⟨ha, (card_le_univ _).trans_eq (Fintype.card_fin n)⟩, core G,
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, F, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_subgraphs.mpr (hF.trans (hcore.trans inf_le_right)), hFe⟩
    · exact hF.trans (hcore.trans inf_le_left)
  calc prob n p {G | a₀ ≤ #(core G)}
      ≤ prob n p (⋃ a ∈ Icc a₀ n, ⋃ A ∈ powersetCard a (univ : Finset (Fin n)),
          ⋃ F ∈ S a A, {G | F ≤ G}) := prob_mono hp0 hp1 hsub
    _ ≤ ∑ a ∈ Icc a₀ n, ∑ A ∈ powersetCard a (univ : Finset (Fin n)),
          ∑ F ∈ S a A, prob n p {G | F ≤ G} := by
        refine (prob_biUnion_le hp0 hp1 _ _).trans (sum_le_sum fun a _ => ?_)
        exact (prob_biUnion_le hp0 hp1 _ _).trans
          (sum_le_sum fun A _ => prob_biUnion_le hp0 hp1 _ _)
    _ = ∑ a ∈ Icc a₀ n, (n.choose a : ℝ) * ((a.choose 2).choose a : ℕ) * p ^ a := by
        refine sum_congr rfl fun a _ => ?_
        have hA : ∀ A ∈ powersetCard a (univ : Finset (Fin n)),
            ∑ F ∈ S a A, prob n p {G | F ≤ G} = ((a.choose 2).choose a : ℕ) * p ^ a := by
          intro A hA
          rw [sum_congr rfl fun F hF => by rw [prob_le, (mem_filter.mp hF).2], sum_const,
            nsmul_eq_mul, card_subgraphs_cliqueOn (mem_powersetCard.mp hA).2]
        rw [sum_congr rfl hA, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-- The arithmetic of `pairing lem::small` (1): for `0 ≤ n p ≤ 1/16`,
`C(n, a) C(C(a, 2), a) p^a ≤ (e² n p / 2)^a ≤ 4^(-a)` (from `C(m, a) ≤ (e m / a)^a` and
`e² ≤ 8`), and the geometric tail from `a₀` is at most `(4/3) 4^(-a₀)`. -/
theorem sum_choose_mul_pow_le (hp0 : 0 ≤ p) (hnp : (n : ℝ) * p ≤ 1 / 16) (a₀ : ℕ) :
    ∑ a ∈ Icc a₀ n, (n.choose a : ℝ) * ((a.choose 2).choose a : ℕ) * p ^ a ≤
      4 / 3 * (1 / 4) ^ a₀ := by
  have he : exp 1 ^ 2 ≤ 8 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := (exp_pos 1).le
    nlinarith
  have hterm : ∀ a : ℕ, (n.choose a : ℝ) * ((a.choose 2).choose a : ℕ) * p ^ a ≤ (1 / 4) ^ a := by
    intro a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have h1 := cast_choose_mul_pow_le n a hp0
    have h2 := cast_choose_mul_pow_le (a.choose 2) a zero_le_one
    have hN : ((a.choose 2 : ℕ) : ℝ) ≤ (a : ℝ) ^ 2 / 2 := choose_two_le_sq_div_two
    rw [one_pow, mul_one, mul_one] at h2
    have hnp0 : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg n) hp0
    have hA : 0 ≤ exp 1 * n * p / a := by positivity
    have hB : exp 1 * ((a.choose 2 : ℕ) : ℝ) / a ≤ exp 1 * a / 2 := by
      rw [div_le_iff₀ ha']
      calc exp 1 * ((a.choose 2 : ℕ) : ℝ) ≤ exp 1 * ((a : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hN (exp_pos 1).le
        _ = exp 1 * a / 2 * a := by ring
    have hC : exp 1 ^ 2 * (n * p) / 2 ≤ 1 / 4 := by nlinarith
    calc (n.choose a : ℝ) * ((a.choose 2).choose a : ℕ) * p ^ a
        = ((n.choose a : ℝ) * p ^ a) * ((a.choose 2).choose a : ℕ) := by ring
      _ ≤ (exp 1 * n * p / a) ^ a * (exp 1 * (a.choose 2 : ℕ) / a) ^ a :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ (exp 1 * n * p / a) ^ a * (exp 1 * a / 2) ^ a :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB a) (by positivity)
      _ = (exp 1 ^ 2 * (n * p) / 2) ^ a := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ (1 / 4) ^ a := pow_le_pow_left₀ (by positivity) hC a
  have hIcc : Icc a₀ n = Ico a₀ (n + 1) := by
    ext a
    simp only [mem_Icc, mem_Ico]
    omega
  calc ∑ a ∈ Icc a₀ n, (n.choose a : ℝ) * ((a.choose 2).choose a : ℕ) * p ^ a
      ≤ ∑ a ∈ Icc a₀ n, (1 / 4 : ℝ) ^ a := sum_le_sum fun a _ => hterm a
    _ ≤ (1 / 4) ^ a₀ / (1 - 1 / 4) := by
        rw [hIcc]
        exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 4 / 3 * (1 / 4) ^ a₀ := by ring

open scoped Classical in
/-- Small cores pass both tests (`pairing lem::small` (1)): for `n` large, a core with fewer than
`L = b^(j+3)` vertices is accepted for every naming. The candidates and the kernel vertices lie
in the core, so `N* < L` and `Δ(J) ≤ |C| - 1 < L`; hence
`N* (1 + Δ)^(3r + 2) ≤ L^(3ℓ² + 3) ≤ 2^((j+3) ℓ (3ℓ² + 3)) ≤ n`, as `n ≥ 2^(b - 2)` and
`b ≥ 2^(ℓ - 1)`; and `|Q| ≤ |V(J)| < L ≤ 2^((j+3) ℓ) ≤ 2^(ℓ¹⁰) = U*` once `j + 3 ≤ ℓ⁹`. -/
theorem accepts_of_card_core_lt (j : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ G : Graph n, #(core G) < L j n →
      ∀ nm : KVert G → ℕ, KernelAcceptsWith G (ℓ n) nm := by
  set K : ℝ := 6 * j + 20 with hK
  have hKpos : 0 < K := by positivity
  have hev := (tendsto_pow_const_div_const_pow_of_one_lt 3 (one_lt_two : (1 : ℝ) < 2)).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / (2 * K) by positivity))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (2 ^ 2 ^ (max M (j + 3))) 1, fun n hn G hC nm => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hℓ : max M (j + 3) < ℓ n := lt_ℓ_of_le (le_of_max_le_left hn)
  have hℓM : M ≤ ℓ n := by omega
  have hℓj : j + 3 ≤ ℓ n := by omega
  have hℓ2 := two_le_ℓ n
  -- `(6j + 20) ℓ³ ≤ 2^(ℓ - 1)`
  have hpoly : (6 * j + 20) * ℓ n ^ 3 ≤ 2 ^ (ℓ n - 1) := by
    have h := hM (ℓ n) hℓM
    rw [div_le_iff₀ (by positivity)] at h
    have h2 : (2 : ℝ) ^ ℓ n = 2 * 2 ^ (ℓ n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hr : K * (ℓ n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (ℓ n - 1) :=
      calc K * (ℓ n : ℝ) ^ 3 ≤ K * (1 / (2 * K) * 2 ^ ℓ n) := by gcongr
        _ = 2 ^ (ℓ n - 1) := by
            rw [h2]
            field_simp
    have : (((6 * j + 20) * ℓ n ^ 3 : ℕ) : ℝ) ≤ ((2 ^ (ℓ n - 1) : ℕ) : ℝ) := by
      push_cast
      exact hr
    exact_mod_cast this
  have hb := two_pow_ℓ_sub_one_le_b hn1
  have hn2 := two_pow_b_sub_two_le hn1
  have hLle := L_le_two_pow_ℓ j n
  have hexp : (j + 3) * ℓ n * (3 * ℓ n ^ 2 + 3) ≤ b n - 2 := by
    have h1 : ℓ n ≤ ℓ n ^ 3 := Nat.le_self_pow (by norm_num) _
    have h3 : 1 ≤ ℓ n ^ 3 := Nat.one_le_pow _ _ (by omega)
    have : (j + 3) * ℓ n * (3 * ℓ n ^ 2 + 3) + 2 ≤ (6 * j + 20) * ℓ n ^ 3 := by
      have e1 : (j + 3) * ℓ n * (3 * ℓ n ^ 2 + 3) = 3 * (j + 3) * ℓ n ^ 3 + 3 * (j + 3) * ℓ n := by
        ring
      have e2 : 3 * (j + 3) * ℓ n ≤ 3 * (j + 3) * ℓ n ^ 3 := Nat.mul_le_mul_left _ h1
      rw [e1]
      nlinarith
    omega
  have hpow : L j n ^ (3 * ℓ n ^ 2 + 3) ≤ n :=
    calc L j n ^ (3 * ℓ n ^ 2 + 3) ≤ (2 ^ ((j + 3) * ℓ n)) ^ (3 * ℓ n ^ 2 + 3) :=
          Nat.pow_le_pow_left hLle _
      _ = 2 ^ ((j + 3) * ℓ n * (3 * ℓ n ^ 2 + 3)) := by rw [← pow_mul]
      _ ≤ 2 ^ (b n - 2) := Nat.pow_le_pow_right (by norm_num) hexp
      _ ≤ n := hn2
  have hcap : L j n ≤ ambiguityCap (ℓ n) := by
    unfold ambiguityCap
    refine hLle.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    calc (j + 3) * ℓ n ≤ ℓ n * ℓ n := Nat.mul_le_mul_right _ hℓj
      _ = ℓ n ^ 2 := (sq _).symm
      _ ≤ ℓ n ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hKV : Fintype.card (KVert G) < L j n := (card_kVert_le G).trans_lt hC
  have hΔ : 1 + kernelMaxDegree G ≤ L j n := by
    have := kernelMaxDegree_le_card_core G
    have := one_le_L j n
    omega
  refine (kernelAcceptsWith_iff G _ nm).mpr ⟨(firstTest_iff G _).mpr ?_, ?_⟩
  · calc numCandidates G (ℓ n) * (1 + kernelMaxDegree G) ^ (3 * seedRadius (ℓ n) + 2)
        ≤ L j n * L j n ^ (3 * seedRadius (ℓ n) + 2) :=
          Nat.mul_le_mul ((card_le_univ _).trans hKV.le) (Nat.pow_le_pow_left hΔ _)
      _ = L j n ^ (3 * ℓ n ^ 2 + 3) := by
          unfold seedRadius
          ring
      _ ≤ n := hpow
      _ = Fintype.card (Fin n) := (Fintype.card_fin n).symm
  · calc #(ambiguousWith G (ℓ n) nm) ≤ Fintype.card (KVert G) := card_le_univ _
      _ ≤ L j n := hKV.le
      _ ≤ ambiguityCap (ℓ n) := hcap

/-- The arithmetic of `pairing lem::small` (1): `(4/3) 4^(-L) ≤ 3^(-L) ≤ e^(-L) ≤ e^(-b^(j+2))`. -/
theorem four_thirds_mul_le_exp (j n : ℕ) :
    4 / 3 * (1 / 4 : ℝ) ^ L j n ≤ exp (-1 * (b n : ℝ) ^ (j + 2)) := by
  have hL : 1 ≤ L j n := one_le_L j n
  have hb : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
  have he : exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  calc 4 / 3 * (1 / 4 : ℝ) ^ L j n ≤ (4 / 3) ^ L j n * (1 / 4) ^ L j n := by
        gcongr
        exact le_self_pow₀ (by norm_num) (by omega)
    _ = (1 / 3) ^ L j n := by rw [← mul_pow]; norm_num
    _ ≤ exp (-1) ^ L j n := by
        gcongr
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (exp_pos 1) he
    _ = exp (-(L j n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ exp (-1 * (b n : ℝ) ^ (j + 2)) := by
        rw [exp_le_exp, L]
        push_cast
        have : (b n : ℝ) ^ (j + 2) ≤ (b n : ℝ) ^ (j + 3) := pow_le_pow_right₀ hb (by omega)
        linarith

open scoped Classical in
/-- **`pairing lem::small` (1).** For `0 ≤ n p ≤ 1/16` the kernel procedure accepts, for every
naming of the seeds, outside a negligible event: `P(|C| ≥ L) ≤ (4/3) 4^(-L) ≤ e^(-b^(j+2))`, and
a core with fewer than `L` vertices is accepted once `n` is large. -/
theorem small_accepts (j : ℕ) :
    Negligible j (fun n p => SmallRange n p) fun n p =>
      prob n p {G | ¬ ∀ nm : KVert G → ℕ, KernelAcceptsWith G (ℓ n) nm} := by
  obtain ⟨N₀, hN₀⟩ := accepts_of_card_core_lt j
  refine ⟨1, one_pos, N₀, fun n hn p hp => ?_⟩
  have hsub : {G : Graph n | ¬ ∀ nm : KVert G → ℕ, KernelAcceptsWith G (ℓ n) nm} ⊆
      {G | L j n ≤ #(core G)} := fun G hG => by
    by_contra h
    exact hG (hN₀ n hn G (not_le.mp h))
  calc prob n p _ ≤ prob n p {G | L j n ≤ #(core G)} := prob_mono hp.1 hp.2.1 hsub
    _ ≤ _ := prob_le_card_core_le hp.1 hp.2.1 _
    _ ≤ 4 / 3 * (1 / 4) ^ L j n := sum_choose_mul_pow_le hp.1 hp.2.2 _
    _ ≤ _ := four_thirds_mul_le_exp j n

end GraphLinear.Pairing
