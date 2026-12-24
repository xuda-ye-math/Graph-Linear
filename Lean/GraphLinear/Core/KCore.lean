import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# `k`-cores

The `k`-core of a finite simple graph (`kernel def::core`) is the largest vertex set that induces
minimum degree at least `k`; it is the union of all such sets. Peeling the vertices of degree
below `k`, in simultaneous rounds or one at a time in any order, leaves exactly the `k`-core.
-/

namespace GraphLinear.Decomp

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of neighbours of `v` inside the vertex set `S`. -/
def degIn (S : Finset V) (v : V) : ℕ := #(G.neighborFinset v ∩ S)

/-- The vertex set `S` induces a subgraph of minimum degree at least `k`. -/
def IsDense (k : ℕ) (S : Finset V) : Prop := ∀ v ∈ S, k ≤ degIn G S v

instance (k : ℕ) : DecidablePred (IsDense G k) := fun S => by
  unfold IsDense; infer_instance

/-- The `k`-core (`kernel def::core`): the union of all vertex sets that induce minimum degree at
least `k`. -/
def kCore (k : ℕ) : Finset V :=
  ((univ : Finset V).powerset.filter (IsDense G k)).sup id

/-- One round of simultaneous peeling: delete every vertex of `S` with fewer than `k` neighbours
in `S`. -/
def peelStep (k : ℕ) (S : Finset V) : Finset V := S.filter fun v => k ≤ degIn G S v

/-- The vertex set after `t` rounds of simultaneous peeling, starting from all vertices. -/
def peel (k : ℕ) : ℕ → Finset V
  | 0 => univ
  | t + 1 => peelStep G k (peel k t)

/-- A peeling list: the vertices of `l` are distinct and each has fewer than `k` neighbours among
the vertices not deleted before it. -/
def IsPeelingList (k : ℕ) (l : List V) : Prop :=
  l.Nodup ∧ ∀ i (hi : i < l.length), degIn G (univ \ (l.take i).toFinset) l[i] < k

/-- A peeling list that cannot be extended: every remaining vertex has at least `k` remaining
neighbours. -/
def IsMaximalPeelingList (k : ℕ) (l : List V) : Prop :=
  IsPeelingList G k l ∧ ∀ v, v ∉ l → k ≤ degIn G (univ \ l.toFinset) v

variable {G}

/-- The number of neighbours inside a set grows with the set. -/
theorem degIn_mono {S T : Finset V} (h : S ⊆ T) (v : V) : degIn G S v ≤ degIn G T v :=
  card_le_card (inter_subset_inter_left h)

variable (G)

/-- The `k`-core induces minimum degree at least `k`. -/
theorem kCore_isDense (k : ℕ) : IsDense G k (kCore G k) := by
  intro v hv
  obtain ⟨S, hS, hvS⟩ := mem_sup.mp hv
  rw [mem_filter] at hS
  refine (hS.2 v hvS).trans (degIn_mono (G := G) (T := kCore G k)
    (fun x hx => mem_sup.mpr ⟨S, ?_, hx⟩) v)
  exact mem_filter.mpr hS

/-- Every vertex set of induced minimum degree at least `k` lies in the `k`-core. -/
theorem subset_kCore {k : ℕ} {S : Finset V} (hS : IsDense G k S) : S ⊆ kCore G k :=
  fun _ hx => mem_sup.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), hS⟩, hx⟩

/-- The `k`-core is the largest vertex set of induced minimum degree at least `k`; in particular it
is unique. -/
theorem kCore_isGreatest (k : ℕ) : IsGreatest {S | IsDense G k S} (kCore G k) :=
  ⟨kCore_isDense G k, fun _ hS => subset_kCore G hS⟩

/-- The `k`-core grows with the graph. -/
theorem kCore_mono {G' : SimpleGraph V} [DecidableRel G'.Adj] (h : G ≤ G') (k : ℕ) :
    kCore G k ⊆ kCore G' k := by
  refine subset_kCore G' fun v hv => (kCore_isDense G k v hv).trans (card_le_card ?_)
  refine inter_subset_inter_right fun w hw => ?_
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact h hw

/-- The `k`-core shrinks as `k` grows. -/
theorem kCore_anti {k k' : ℕ} (h : k ≤ k') : kCore G k' ⊆ kCore G k :=
  subset_kCore G fun v hv => h.trans (kCore_isDense G k' v hv)

/-- Converse characterization for general `k`: `C` is the `k`-core exactly when it induces minimum
degree at least `k` and no nonempty set outside `C` can be added with every new vertex having at
least `k` neighbours in the enlarged set. -/
theorem kCore_eq_iff (k : ℕ) (C : Finset V) :
    kCore G k = C ↔
      IsDense G k C ∧
        ∀ T : Finset V, T.Nonempty → Disjoint T C → ¬ ∀ x ∈ T, k ≤ degIn G (C ∪ T) x := by
  constructor
  · rintro rfl
    refine ⟨kCore_isDense G k, fun T hT hdis hdeg => ?_⟩
    have hU : IsDense G k (kCore G k ∪ T) := by
      intro v hv
      rcases mem_union.mp hv with hv | hv
      · exact (kCore_isDense G k v hv).trans (degIn_mono subset_union_left v)
      · exact hdeg v hv
    obtain ⟨x, hx⟩ := hT
    exact disjoint_left.mp hdis hx (subset_kCore G hU (mem_union_right _ hx))
  · rintro ⟨hC, hmax⟩
    have hsub : C ⊆ kCore G k := subset_kCore G hC
    by_contra hne
    have hT : (kCore G k \ C).Nonempty := by
      rw [sdiff_nonempty]
      exact fun h => hne (Subset.antisymm h hsub)
    refine hmax _ hT sdiff_disjoint fun x hx => ?_
    rw [union_sdiff_of_subset hsub]
    exact kCore_isDense G k x (mem_sdiff.mp hx).1

/-! ### Peeling in rounds -/

/-- A round of peeling only deletes vertices. -/
theorem peel_succ_subset (k t : ℕ) : peel G k (t + 1) ⊆ peel G k t := filter_subset _ _

/-- The `k`-core survives every round of peeling. -/
theorem kCore_subset_peel (k t : ℕ) : kCore G k ⊆ peel G k t := by
  induction t with
  | zero => exact subset_univ _
  | succ t ih =>
    intro v hv
    exact mem_filter.mpr ⟨ih hv, (kCore_isDense G k v hv).trans (degIn_mono ih v)⟩

/-- A round of peeling that deletes nothing leaves a set of induced minimum degree at least
`k`. -/
theorem isDense_of_peel_succ_eq {k t : ℕ} (h : peel G k (t + 1) = peel G k t) :
    IsDense G k (peel G k t) := by
  intro v hv
  rw [← h] at hv
  exact (mem_filter.mp hv).2

/-- Once a round deletes nothing, peeling has stopped for good. -/
theorem peel_eq_of_succ_eq {k t : ℕ} (h : peel G k (t + 1) = peel G k t) :
    ∀ s, t ≤ s → peel G k s = peel G k t := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s _ ih => rw [show peel G k (s + 1) = peelStep G k (peel G k s) from rfl, ih]; exact h

/-- As long as every round deletes a vertex, `t` rounds leave at most `|V| - t` vertices. -/
theorem card_peel_add_le {k t : ℕ} (h : ∀ s < t, peel G k (s + 1) ≠ peel G k s) :
    #(peel G k t) + t ≤ Fintype.card V := by
  induction t with
  | zero => simp [peel]
  | succ t ih =>
    have hlt : #(peel G k (t + 1)) < #(peel G k t) :=
      card_lt_card ((peel_succ_subset G k t).ssubset_of_ne (h t (Nat.lt_succ_self t)))
    have := ih fun s hs => h s (hs.trans (Nat.lt_succ_self t))
    omega

/-- Simultaneous peeling reaches the `k`-core after at most `|V|` rounds. -/
theorem kCore_eq_peel (k : ℕ) : kCore G k = peel G k (Fintype.card V) := by
  set N := Fintype.card V
  have hstab : peel G k (N + 1) = peel G k N := by
    by_contra hne
    have hall : ∀ s < N + 1, peel G k (s + 1) ≠ peel G k s := by
      intro s hs hs'
      exact hne ((peel_eq_of_succ_eq G hs' (N + 1) (by omega)).trans
        (peel_eq_of_succ_eq G hs' N (by omega)).symm)
    have := card_peel_add_le G hall
    omega
  exact Subset.antisymm (kCore_subset_peel G k N) (subset_kCore G (isDense_of_peel_succ_eq G hstab))

/-! ### Peeling in any order -/

/-- Peeling in any order (`kernel def::core`, "repeatedly removing any vertex of current degree
below `k`") leaves exactly the `k`-core. -/
theorem kCore_eq_of_isMaximalPeelingList {k : ℕ} {l : List V} (hl : IsMaximalPeelingList G k l) :
    kCore G k = univ \ l.toFinset := by
  refine Subset.antisymm (fun v hv => ?_) (subset_kCore G fun v hv => hl.2 v ?_)
  · have key : ∀ i (hi : i < l.length), l[i] ∉ kCore G k := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi hmem
        have hsub : kCore G k ⊆ univ \ (l.take i).toFinset := by
          intro x hx
          rw [mem_sdiff, List.mem_toFinset]
          refine ⟨mem_univ x, fun hxt => ?_⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxt
          rw [List.length_take] at hj
          rw [List.getElem_take] at hx
          exact ih j (by omega) (by omega) hx
        exact absurd ((kCore_isDense G k _ hmem).trans (degIn_mono hsub _))
          (not_le.mpr (hl.1.2 i hi))
    rw [mem_sdiff, List.mem_toFinset]
    refine ⟨mem_univ v, fun hvl => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvl
    exact key i hi hv
  · simpa using hv

/-- Appending a vertex of remaining degree below `k` to a peeling list gives a peeling list. -/
theorem IsPeelingList.append {k : ℕ} {l : List V} (hl : IsPeelingList G k l) {v : V}
    (hv : v ∉ l) (hdeg : degIn G (univ \ l.toFinset) v < k) : IsPeelingList G k (l ++ [v]) := by
  refine ⟨List.nodup_append.mpr ⟨hl.1, List.nodup_singleton v, ?_⟩, fun i hi => ?_⟩
  · intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact fun hab => hv (hab ▸ ha)
  · rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [List.take_append_of_le_length hi.le, List.getElem_append_left hi]
      exact hl.2 i hi
    · rw [List.take_left', List.getElem_append_right (le_refl _)]
      · simpa using hdeg
      · rfl

/-- A peeling list of all vertices outside the `k`-core exists. -/
theorem exists_isMaximalPeelingList (k : ℕ) :
    ∃ l : List V, IsMaximalPeelingList G k l ∧ l.toFinset = univ \ kCore G k := by
  have hext : ∀ m (l : List V), IsPeelingList G k l → Fintype.card V - l.length = m →
      ∃ l', IsMaximalPeelingList G k l' := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro l hl hm
      by_cases hmax : ∀ v, v ∉ l → k ≤ degIn G (univ \ l.toFinset) v
      · exact ⟨l, hl, hmax⟩
      push Not at hmax
      obtain ⟨v, hv, hdeg⟩ := hmax
      have hlen : (l ++ [v]).length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup (hl.append G hv hdeg).1]
        exact card_le_univ _
      rw [List.length_append, List.length_singleton] at hlen
      refine ih (Fintype.card V - (l ++ [v]).length) ?_ _ (hl.append G hv hdeg) rfl
      rw [List.length_append, List.length_singleton]
      omega
  obtain ⟨l, hl⟩ := hext _ [] ⟨List.nodup_nil, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ rfl
  refine ⟨l, hl, ?_⟩
  rw [kCore_eq_of_isMaximalPeelingList G hl, Finset.sdiff_sdiff_eq_self (subset_univ _)]

end GraphLinear.Decomp
