import GraphLinear.HEGraph.SuppressWalk
import GraphLinear.Pairing.Cycles
import GraphLinear.Pairing.Expect

/-!
# The first moment of disjoint short cycles in the kernel of a pairing

The first-moment step of `pairing lem::cycles`. An ordered description of `t` cycles fixes a
length `k_i + 1 ≤ q` for each cycle and, at each of the `w = ∑ (k_i + 1)` positions, an ordered
pair (incoming, outgoing) of half-edges. It is valid when at every position the two half-edges are
distinct and lie at a common vertex of degree other than two, the vertices of the positions being
pairwise distinct; a pairing realizes it when the induced matching of the kept half-edges matches
the outgoing half-edge of every position with the incoming half-edge of the next position on the
same cycle.

A family of `t` disjoint cycles of the kernel gives `t!` distinct valid realized descriptions, one
per order of the cycles. The vertices of a valid description are `w` distinct vertices of degree at
least three, so `3w ≤ h` for the number `h` of kept half-edges, and the matching bound realizes it
with probability at most `(3/h)^w`; the valid descriptions of given lengths number at most
`(L h)^w`. Hence `t! P(t disjoint cycles of length at most q) ≤ ∑_k (3L)^w` (`firstMoment`).
-/

namespace GraphLinear

open Finset

namespace HEGraph

variable {V H : Type*} {X : HEGraph V H}

/-- In a cycle `c`, the arc at index `i` ends at the tail of the arc at the cyclically next index
`(i + 1) mod |c|`, and that arc is not the reverse of the arc at index `i`. -/
theorem IsCycle.head_getElem {c : List H} (hc : X.IsCycle c) {i j : ℕ} (hi : i < c.length)
    (hj : j < c.length) (hij : (i + 1) % c.length = j) :
    X.head c[i] = X.vtx c[j] ∧ c[j] ≠ X.opp c[i] := by
  obtain ⟨hne, ⟨v, hw⟩, hnb, hwrap, -⟩ := hc
  by_cases h : i + 1 < c.length
  · obtain rfl : j = i + 1 := by rw [← hij, Nat.mod_eq_of_lt h]
    exact ⟨(hw.vtx_getElem_succ i h).symm, hnb.getElem i h⟩
  · have hlen : c.length = i + 1 := by omega
    obtain rfl : j = 0 := by rw [← hij, ← hlen, Nat.mod_self]
    have hlast : c.getLast hne = c[i] := by
      rw [List.getLast_eq_getElem]
      simp [hlen]
    have hend : X.head (c.getLast hne) = v := by
      have hw' := hw
      rw [← List.dropLast_append_getLast hne, X.walkFromTo_concat] at hw'
      exact hw'.2
    obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨?_, ?_⟩
    · rw [← hlast, hend]
      exact hw.1.symm
    · rw [← hlast]
      exact hwrap _ _ (List.getLast?_eq_some_getLast hne) rfl

end HEGraph

namespace Pairing

section Descriptions

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {t q : ℕ}

/-- The positions of an ordered description of `t` cycles of lengths `k i + 1`: a cycle and an
index along it. -/
abbrev DescPos (k : Fin t → Fin q) := Σ i : Fin t, Fin ((k i : ℕ) + 1)

/-- The cyclically next position on the same cycle. -/
def DescPos.next {k : Fin t → Fin q} (p : DescPos k) : DescPos k := ⟨p.1, p.2 + 1⟩

/-- Distinct positions have distinct next positions. -/
theorem DescPos.next_injective {k : Fin t → Fin q} :
    Function.Injective (DescPos.next (k := k)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
  have h' : j + 1 = j' + 1 := eq_of_heq h
  rw [add_left_inj] at h'
  rw [h']

/-- The number of positions of the descriptions with lengths `k i + 1` is `∑_i (k i + 1)`. -/
theorem card_descPos (k : Fin t → Fin q) :
    Fintype.card (DescPos k) = ∑ i, ((k i : ℕ) + 1) := by
  simp [Fintype.card_sigma]

/-- An ordered description of `t` cycles of lengths at most `q`: the lengths `k i + 1` and, at
every position, an (incoming, outgoing) pair of half-edges. -/
abbrev CycleDesc (d : V → ℕ) (t q : ℕ) := Σ k : Fin t → Fin q, (DescPos k → Half d × Half d)

/-- A description is valid when at every position the incoming and the outgoing half-edge are
distinct half-edges at a common vertex of degree other than two, and the vertices of distinct
positions are distinct. -/
def CycleDesc.Valid (x : CycleDesc d t q) : Prop :=
  (∀ p, (x.2 p).1 ≠ (x.2 p).2 ∧ (x.2 p).1.1 = (x.2 p).2.1 ∧ d (x.2 p).2.1 ≠ 2) ∧
    Function.Injective fun p => (x.2 p).2.1

/-- A pairing realizes a description when the induced matching of the kept half-edges matches the
outgoing half-edge of every position with the incoming half-edge of the next position. -/
def CycleDesc.Realized (x : CycleDesc d t q) (σ : Pairing (Half d)) : Prop :=
  ∀ p, (configHE σ).suppressOpp (x.2 p).2 = (x.2 p.next).1

/-- The vertices of a valid description are distinct vertices of degree at least three, so three
times its number of positions is at most the number of kept half-edges. -/
theorem CycleDesc.three_mul_card_le {x : CycleDesc d t q} (hx : CycleDesc.Valid x) :
    3 * Fintype.card (DescPos x.1) ≤ keptMass d := by
  classical
  set S := univ.image fun p => (x.2 p).2.1
  have hS : #S = Fintype.card (DescPos x.1) := card_image_of_injective _ hx.2
  have h3 : ∀ v ∈ S, 3 ≤ d v := by
    intro v hv
    obtain ⟨p, -, rfl⟩ := mem_image.mp hv
    obtain ⟨hne, hpv, h2⟩ := hx.1 p
    have : 2 ≤ d (x.2 p).2.1 := by
      rw [← card_filter_fst_eq (d := d)]
      refine one_lt_card.mpr ⟨(x.2 p).1, ?_, (x.2 p).2, ?_, hne⟩ <;> simp [hpv]
    omega
  calc 3 * Fintype.card (DescPos x.1) = ∑ _v ∈ S, 3 := by
        rw [sum_const, smul_eq_mul, hS, mul_comm]
    _ ≤ ∑ v ∈ S, d v := sum_le_sum h3
    _ = #(S.sigma fun v => (univ : Finset (Fin (d v)))) := by
        rw [card_sigma]
        simp
    _ ≤ keptMass d := by
        unfold keptMass
        refine card_le_card fun y hy => ?_
        rw [mem_sigma] at hy
        exact mem_filter.mpr ⟨mem_univ _, by have := h3 _ hy.1; omega⟩

/-- A valid description is realized with probability at most `(3/h)^w`: its `w` pairs (outgoing,
next incoming) are disjoint pairs of kept half-edges, so the matching bound applies, and
`3w ≤ h`. -/
theorem CycleDesc.pairProb_realized_le (hM : MatchBound d) {x : CycleDesc d t q}
    (hx : CycleDesc.Valid x) :
    pairProb (fun σ => CycleDesc.Realized x σ) ≤
      (3 / keptMass d : ℝ) ^ Fintype.card (DescPos x.1) := by
  set w := Fintype.card (DescPos x.1)
  let e := (Fintype.equivFin (DescPos x.1)).symm
  let a : Fin w → Half d := fun i => (x.2 (e i)).2
  let c : Fin w → Half d := fun i => (x.2 (e i).next).1
  have hvert : ∀ p, (x.2 p).1.1 = (x.2 p).2.1 := fun p => (hx.1 p).2.1
  have hinj : Function.Injective (Sum.elim a c) := by
    refine Function.Injective.sumElim (fun i j h => ?_) (fun i j h => ?_) fun i j h => ?_
    · exact e.injective (hx.2 (congrArg Sigma.fst h))
    · have h1 := congrArg Sigma.fst h
      simp only [c, hvert] at h1
      exact e.injective (DescPos.next_injective (hx.2 h1))
    · have h1 := congrArg Sigma.fst h
      simp only [a, c, hvert] at h1
      have h2 := hx.2 h1
      refine (hx.1 (e i)).1 ?_
      simp only [a, c] at h
      rw [h]
      rw [h2]
  have ha : ∀ i, d (a i).1 ≠ 2 := fun i => (hx.1 (e i)).2.2
  have hc : ∀ i, d (c i).1 ≠ 2 := fun i => by
    simp only [c, hvert]
    exact (hx.1 _).2.2
  have hev : (fun σ => CycleDesc.Realized x σ) =
      fun σ : Pairing (Half d) => ∀ i, (configHE σ).suppressOpp (a i) = c i := by
    funext σ
    refine propext ⟨fun h i => h (e i), fun h p => ?_⟩
    simpa [a, c] using h (e.symm p)
  rw [hev]
  exact (hM a c hinj ha hc).trans (prod_le_three_div_pow (CycleDesc.three_mul_card_le hx))

/-- The ordered pairs of distinct half-edges at a common vertex of degree other than two. -/
def turnPairs (d : V → ℕ) : Finset (Half d × Half d) :=
  univ.filter fun xy => xy.1 ≠ xy.2 ∧ xy.1.1 = xy.2.1 ∧ d xy.2.1 ≠ 2

/-- With all degrees at most `L` there are at most `L h` such pairs: at most `L` for each of the
`h` kept half-edges. -/
theorem card_turnPairs_le {L : ℕ} (hd : ∀ v, d v ≤ L) : #(turnPairs d) ≤ L * keptMass d := by
  refine card_le_mul_card_image_of_maps_to (f := Prod.snd) (fun xy hxy => ?_) L
    fun y hy => ?_
  · obtain ⟨-, -, -, h2⟩ := mem_filter.mp hxy
    exact mem_filter.mpr ⟨mem_univ _, h2⟩
  · calc #((turnPairs d).filter fun xy => xy.2 = y)
        ≤ #(univ.filter fun x : Half d => x.1 = y.1) := by
          refine card_le_card_of_injOn Prod.fst (fun xy hxy => ?_) fun xy hxy xy' hxy' h => ?_
          · obtain ⟨hm, rfl⟩ := mem_filter.mp hxy
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2.2.1⟩
          · exact Prod.ext h (((mem_filter.mp hxy).2).trans ((mem_filter.mp hxy').2).symm)
      _ = d y.1 := card_filter_fst_eq _
      _ ≤ L := hd _

open scoped Classical in
/-- The valid descriptions with lengths `k i + 1` number at most `(L h)^w`. -/
theorem card_valid_cycleDesc_le {L : ℕ} (hd : ∀ v, d v ≤ L) (k : Fin t → Fin q) :
    #(univ.filter fun D : DescPos k → Half d × Half d => CycleDesc.Valid (d := d) ⟨k, D⟩) ≤
      (L * keptMass d) ^ Fintype.card (DescPos k) := by
  calc _ ≤ #(Fintype.piFinset fun _ : DescPos k => turnPairs d) := by
        refine card_le_card fun D hD => ?_
        rw [Fintype.mem_piFinset]
        intro p
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hD).2.1 p⟩
    _ = #(turnPairs d) ^ Fintype.card (DescPos k) := by
        rw [Fintype.card_piFinset, prod_const, card_univ]
    _ ≤ _ := Nat.pow_le_pow_left (card_turnPairs_le hd) _

end Descriptions

section Kernel

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {t q : ℕ}

/-- The element at index `j` of the `i`-th list of a family of lists of lengths `k i + 1`. -/
def famArc {β : Type*} (cs : Fin t → List β) (k : Fin t → Fin q)
    (hk : ∀ i, (cs i).length = (k i : ℕ) + 1) (i : Fin t) (j : Fin ((k i : ℕ) + 1)) : β :=
  (cs i)[(j : ℕ)]'(by rw [hk i]; exact j.2)

/-- The element at index `j` of the `i`-th list belongs to that list. -/
theorem famArc_mem {β : Type*} {cs : Fin t → List β} {k : Fin t → Fin q}
    {hk : ∀ i, (cs i).length = (k i : ℕ) + 1} (i : Fin t) (j : Fin ((k i : ℕ) + 1)) :
    famArc cs k hk i j ∈ cs i :=
  List.getElem_mem _

/-- Along a cycle of a family, the arc at index `j` ends at the tail of the arc at index `j + 1`
(cyclically), which is not its reverse. -/
theorem famArc_succ {W β : Type*} {X : HEGraph W β} {cs : Fin t → List β} {k : Fin t → Fin q}
    {hk : ∀ i, (cs i).length = (k i : ℕ) + 1} {i : Fin t} (hc : X.IsCycle (cs i))
    (j : Fin ((k i : ℕ) + 1)) :
    X.head (famArc cs k hk i j) = X.vtx (famArc cs k hk i (j + 1)) ∧
      famArc cs k hk i (j + 1) ≠ X.opp (famArc cs k hk i j) :=
  hc.head_getElem (by rw [hk i]; exact j.2) (by rw [hk i]; exact (j + 1).2)
    (by rw [hk i, Fin.val_add, Fin.val_one', Nat.add_mod_mod])

/-- The description of a family of cycles of the kernel of `σ` of lengths `k i + 1`: at index `j`
of the `i`-th cycle, the outgoing half-edge is its arc `j` and the incoming half-edge is the
reverse in the kernel of its arc `j - 1`. -/
noncomputable def kernelDesc (σ : Pairing (Half d))
    (cs : Fin t → List {x : Half d // (configHE σ).Kept ((configHE σ).vtx x)})
    (k : Fin t → Fin q) (hk : ∀ i, (cs i).length = (k i : ℕ) + 1) : CycleDesc d t q :=
  ⟨k, fun p => (((pairKernel σ).opp (famArc cs k hk p.1 (p.2 - 1))).1,
    (famArc cs k hk p.1 p.2).1)⟩

variable {σ : Pairing (Half d)}
  {cs : Fin t → List {x : Half d // (configHE σ).Kept ((configHE σ).vtx x)}}
  {k : Fin t → Fin q} {hk : ∀ i, (cs i).length = (k i : ℕ) + 1}

/-- The pairing `σ` realizes the description of a family of cycles of its kernel. -/
theorem kernelDesc_realized : CycleDesc.Realized (kernelDesc σ cs k hk) σ := by
  rintro ⟨i, (j : Fin ((k i : ℕ) + 1))⟩
  show (configHE σ).suppressOpp (famArc cs k hk i j).1 =
    ((pairKernel σ).opp (famArc cs k hk i (j + 1 - 1))).1
  rw [add_sub_cancel_right]
  rfl

/-- The description of a family of vertex-disjoint cycles of the kernel is valid: consecutive arcs
of a cycle meet at a kept vertex and do not backtrack, and the cycles have distinct vertices. -/
theorem kernelDesc_valid (hc : ∀ i, (pairKernel σ).IsCycle (cs i))
    (hdisj : ∀ i i', i ≠ i' → ∀ a ∈ cs i, ∀ a' ∈ cs i',
      (pairKernel σ).vtx a ≠ (pairKernel σ).vtx a') :
    CycleDesc.Valid (kernelDesc σ cs k hk) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, (j : Fin ((k i : ℕ) + 1))⟩
    obtain ⟨h1, h2⟩ := famArc_succ (hk := hk) (hc i) (j - 1)
    rw [sub_add_cancel] at h1 h2
    refine ⟨fun h => h2 (Subtype.ext h.symm), congrArg Subtype.val h1, ?_⟩
    have := (famArc cs k hk i j).2.2
    rwa [configHE_degree] at this
  · rintro ⟨i, (j : Fin ((k i : ℕ) + 1))⟩ ⟨i', (j' : Fin ((k i' : ℕ) + 1))⟩ h
    have hv : (pairKernel σ).vtx (famArc cs k hk i j) =
        (pairKernel σ).vtx (famArc cs k hk i' j') := Subtype.ext h
    by_cases hii : i = i'
    · subst hii
      have hnd := (hc i).2.2.2.2
      have hj : (j : ℕ) < ((cs i).map (pairKernel σ).vtx).length := by
        rw [List.length_map, hk i]
        exact j.2
      have hj' : (j' : ℕ) < ((cs i).map (pairKernel σ).vtx).length := by
        rw [List.length_map, hk i]
        exact j'.2
      have hjj := (hnd.getElem_inj_iff (hi := hj) (hj := hj')).mp (by simpa [famArc] using hv)
      obtain rfl : j = j' := Fin.ext hjj
      rfl
    · exact absurd hv (hdisj i i' hii _ (famArc_mem i j) _ (famArc_mem i' j'))

open scoped Classical in
/-- A pairing whose kernel has `t` vertex-disjoint cycles of lengths at most `q` realizes at least
`t!` valid descriptions, one for each order of the cycles (the first arcs of the cycles, at
distinct vertices, recover the order). -/
theorem factorial_le_card_desc (hσ : (pairKernel σ).HasDisjointShortCycles q t) :
    t.factorial ≤ #(univ.filter fun x : CycleDesc d t q =>
      CycleDesc.Valid x ∧ CycleDesc.Realized x σ) := by
  obtain ⟨cs, hc, hdisj⟩ := hσ
  have hpos : ∀ i, 0 < (cs i).length := fun i => List.length_pos_iff.mpr (hc i).1.1
  let k : Fin t → Fin q := fun i =>
    ⟨(cs i).length - 1, by have := (hc i).2; have := hpos i; omega⟩
  have hk : ∀ i, (cs i).length = (k i : ℕ) + 1 := fun i => by
    have := hpos i
    simp only [k]
    omega
  let f : Equiv.Perm (Fin t) → CycleDesc d t q := fun π =>
    kernelDesc σ (cs ∘ π) (k ∘ π) fun i => hk (π i)
  have hf : Function.Injective f := by
    intro π π' h
    refine Equiv.ext fun i => ?_
    have h1 := congrArg (fun x : CycleDesc d t q => (x.2 ⟨i, 0⟩).2) h
    change (famArc cs k hk (π i) 0).1 = (famArc cs k hk (π' i) 0).1 at h1
    by_contra hne
    exact hdisj (π i) (π' i) hne _ (famArc_mem _ _) _ (famArc_mem _ _)
      (congrArg _ (Subtype.ext h1))
  calc t.factorial = #(univ.image f) := by
        rw [card_image_of_injective _ hf, card_univ, Fintype.card_perm, Fintype.card_fin]
    _ ≤ _ := card_le_card fun x hx => by
        obtain ⟨π, -, rfl⟩ := mem_image.mp hx
        refine mem_filter.mpr ⟨mem_univ _, kernelDesc_valid (fun i => (hc (π i)).1) ?_,
          kernelDesc_realized⟩
        exact fun i i' hii => hdisj (π i) (π i') (π.injective.ne hii)

end Kernel

/-- The probability of an event under the uniform pairing, with any decidability instance. -/
private theorem pairProb_eq_card_filter {α : Type*} [Fintype α] [DecidableEq α]
    (E : Pairing α → Prop) [DecidablePred E] :
    pairProb E = (#(univ.filter E) : ℝ) / Fintype.card (Pairing α) := by
  unfold pairProb
  congr

/-- `CycleSteps.firstMoment` (`pairing lem::cycles`): for degrees at most `L`, under the matching
bound, `t!` times the probability that the kernel of the uniform pairing has `t` vertex-disjoint
cycles of lengths at most `q` is at most `∑_k ∏_i (3L)^(k_i + 1)`, the sum over the lengths
`k_i + 1 ≤ q`. A pairing with such cycles realizes at least `t!` valid descriptions; the valid
descriptions with lengths `k_i + 1` number at most `(L h)^w`, `w = ∑ (k_i + 1)`, and each is
realized with probability at most `(3/h)^w`. -/
theorem firstMoment {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ) {L : ℕ} :
    (∀ v, d v ≤ L) → MatchBound d → ∀ q t : ℕ,
      (t.factorial : ℝ) *
          pairProb (fun σ : Pairing (Half d) => (pairKernel σ).HasDisjointShortCycles q t) ≤
        ∑ k : Fin t → Fin q, ∏ i, (3 * L : ℝ) ^ ((k i : ℕ) + 1) := by
  classical
  intro hd hM q t
  set h := keptMass d
  -- double counting of (pairing, realized valid description)
  have hnat : t.factorial * #(univ.filter fun σ : Pairing (Half d) =>
      (pairKernel σ).HasDisjointShortCycles q t) ≤
      ∑ x : CycleDesc d t q, #(univ.filter fun σ : Pairing (Half d) =>
        CycleDesc.Valid x ∧ CycleDesc.Realized x σ) := by
    calc _ = ∑ σ ∈ univ.filter (fun σ : Pairing (Half d) =>
            (pairKernel σ).HasDisjointShortCycles q t), t.factorial := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ σ ∈ univ.filter (fun σ : Pairing (Half d) =>
            (pairKernel σ).HasDisjointShortCycles q t),
            #(univ.filter fun x : CycleDesc d t q =>
              CycleDesc.Valid x ∧ CycleDesc.Realized x σ) :=
          sum_le_sum fun σ hσ => factorial_le_card_desc (mem_filter.mp hσ).2
      _ ≤ ∑ σ, #(univ.filter fun x : CycleDesc d t q =>
              CycleDesc.Valid x ∧ CycleDesc.Realized x σ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
      _ = _ := by
          simp only [card_filter]
          exact sum_comm
  have step1 : (t.factorial : ℝ) *
      pairProb (fun σ : Pairing (Half d) => (pairKernel σ).HasDisjointShortCycles q t) ≤
      ∑ x : CycleDesc d t q,
        pairProb (fun σ => CycleDesc.Valid x ∧ CycleDesc.Realized x σ) := by
    simp only [pairProb_eq_card_filter]
    rw [← sum_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast hnat
  -- the probability of each description
  have step2 : ∀ x : CycleDesc d t q,
      pairProb (fun σ => CycleDesc.Valid x ∧ CycleDesc.Realized x σ) ≤
        if CycleDesc.Valid x then (3 / h : ℝ) ^ Fintype.card (DescPos x.1) else 0 := by
    intro x
    split_ifs with hx
    · simp only [hx, true_and]
      exact CycleDesc.pairProb_realized_le hM hx
    · simp [hx, pairProb_eq_card_filter]
  refine step1.trans ((sum_le_sum fun x _ => step2 x).trans ?_)
  rw [Fintype.sum_sigma]
  refine sum_le_sum fun k _ => ?_
  have hw : ∏ i, (3 * L : ℝ) ^ ((k i : ℕ) + 1) = (3 * L : ℝ) ^ Fintype.card (DescPos k) := by
    rw [prod_pow_eq_pow_sum, card_descPos]
  have hle : (L : ℝ) * h * (3 / h) ≤ 3 * L := by
    rcases eq_or_ne (h : ℝ) 0 with h0 | h0
    · rw [h0]
      simp
    · rw [mul_assoc, mul_div_cancel₀ _ h0, mul_comm]
  dsimp only
  rw [← sum_filter, hw]
  set w := Fintype.card (DescPos k)
  calc ∑ D ∈ univ.filter (fun D : DescPos k → Half d × Half d =>
          CycleDesc.Valid (d := d) ⟨k, D⟩), (3 / h : ℝ) ^ w
      = (#(univ.filter fun D : DescPos k → Half d × Half d =>
          CycleDesc.Valid (d := d) ⟨k, D⟩) : ℝ) * (3 / h : ℝ) ^ w := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((L * h : ℕ) : ℝ) ^ w * (3 / h : ℝ) ^ w := by
        gcongr
        exact_mod_cast card_valid_cycleDesc_le hd k
    _ = ((L : ℝ) * h * (3 / h)) ^ w := by
        push_cast
        ring
    _ ≤ (3 * L : ℝ) ^ w := pow_le_pow_left₀ (by positivity) hle _

end Pairing

end GraphLinear
