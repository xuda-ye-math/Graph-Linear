import GraphLinear.Anchors.Config
import GraphLinear.Anchors.Law

/-!
# The exposure of a configuration (`anchors lem::success`, step S5)

For a configuration `c` of a side `S`, the free positions are the auxiliary bits inside
`W = A ∖ R`, the auxiliary bits on the rows `W × L'` with `L' ⊆ B₁`, and the fair bits of a
graph `H` of masked pairs between `R` and `B₁`. Every free pair joins a vertex of `A` to a
vertex of `S ∖ B₀` (`mem_free_freePair`). Hence a change of the free bits does not change the
degrees outside `S`, the crossing degrees, the graph inside `B = S ∖ A` and the pairs between
`A` and `B₀`; once the internal parities of `S` are prescribed (`ParEv S A`), the side, the
rankings, the prefixes and the mask are read off the other bits. So the event
`{V_i = S, cfg = c}` is the parity event intersected with an event that does not depend on the
free positions (`cfg_event_eq`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

namespace Exposure

/-- A pair that joins a vertex of `A` to a vertex of `S` outside `B₀`. -/
def FreePair (A S B₀ : Finset (Fin n)) (e : Sym2 (Fin n)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ S, b ∉ B₀ ∧ e = s(a, b)

/-- Two outcomes that agree outside a set of positions whose pairs satisfy `p` have the same
adjacency on every pair that fails `p`. -/
theorem adj_iff_of_agree {F : Finset (Layer × Pair n)} {p : Sym2 (Fin n) → Prop}
    (hF : ∀ z ∈ F, p z.2.1) {y y' : Bits n} (h : ∀ z, z ∉ F → y z = y' z) {u v : Fin n}
    (huv : ¬ p s(u, v)) : (graphOf y).Adj u v ↔ (graphOf y').Adj u v := by
  refine graphOf_adj_congr fun l e he => h (l, e) fun hz => huv ?_
  have h1 : p (l, e).2.1 := hF _ hz
  rwa [show (l, e).2.1 = s(u, v) from he] at h1

/-- A free pair lies inside `S` (for `A ⊆ S`). -/
theorem not_freePair_of_not_mem {A S B₀ : Finset (Fin n)} (hA : A ⊆ S) {u v : Fin n}
    (h : u ∉ S ∨ v ∉ S) : ¬ FreePair A S B₀ s(u, v) := by
  rintro ⟨a, ha, b, hb, -, he⟩
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h with h | h
    · exact h (hA ha)
    · exact h hb
  · rcases h with h | h
    · exact h hb
    · exact h (hA ha)

/-- No free pair has an end in `B₀` (for disjoint `A`, `B₀`). -/
theorem not_freePair_of_mem_B₀ {A S B₀ : Finset (Fin n)} (hd : Disjoint A B₀) (u : Fin n)
    {v : Fin n} (hv : v ∈ B₀) : ¬ FreePair A S B₀ s(u, v) := by
  rintro ⟨a, ha, b, -, hb, he⟩
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hb hv
  · exact Finset.disjoint_left.1 hd ha hv

/-- No free pair lies outside `A` at both ends. -/
theorem not_freePair_of_not_mem_A {A S B₀ : Finset (Fin n)} {u v : Fin n} (hu : u ∉ A)
    (hv : v ∉ A) : ¬ FreePair A S B₀ s(u, v) := by
  rintro ⟨a, ha, b, -, -, he⟩
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hu ha
  · exact hv ha

/-- **Every free position is a free pair**: the auxiliary bits inside `W = A ∖ R`, on the rows
`W × L'` with `L' ⊆ (S ∖ A) ∖ B₀`, and the fair bits of `H ≤ crossBlock R ((S ∖ A) ∖ B₀)`
with `R ⊆ A`. -/
theorem mem_free_freePair {S A B₀ R L' : Finset (Fin n)} {H : Graph n} (hA : A ⊆ S)
    (hd : Disjoint A B₀) (hR : R ⊆ A) (hL : L' ⊆ (S \ A) \ B₀)
    (hH : H ≤ crossBlock R ((S \ A) \ B₀)) :
    ∀ z ∈ layerPos Layer.aux (crossBlock (A \ R) (A \ R)) ∪ rowPos (A \ R) L' H,
      FreePair A S B₀ z.2.1 := by
  have hB : ∀ b ∈ (S \ A) \ B₀, b ∈ S ∧ b ∉ B₀ := fun b hb =>
    ⟨(mem_sdiff.1 (mem_sdiff.1 hb).1).1, (mem_sdiff.1 hb).2⟩
  intro z hz
  obtain ⟨a, b, hab⟩ : ∃ a b, z.2.1 = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) z.2.1
  rcases mem_union.1 hz with h | h
  · have h1 := (mem_layerPos.1 h).2
    rw [hab, SimpleGraph.mem_edgeSet, crossBlock_adj_iff] at h1
    have ha : a ∈ A \ R := by
      rcases h1.1 with h2 | h2
      · exact h2.1
      · exact h2.2
    have hb : b ∈ A \ R := by
      rcases h1.1 with h2 | h2
      · exact h2.2
      · exact h2.1
    have hbA := (mem_sdiff.1 hb).1
    exact ⟨a, (mem_sdiff.1 ha).1, b, hA hbA, Finset.disjoint_left.1 hd hbA, hab⟩
  · rcases mem_union.1 h with h | h
    · have h1 := (mem_layerPos.1 h).2
      rw [hab, SimpleGraph.mem_edgeSet, crossBlock_adj_iff] at h1
      rcases h1.1 with h2 | h2
      · obtain ⟨hbS, hbB⟩ := hB b (hL h2.2)
        exact ⟨a, (mem_sdiff.1 h2.1).1, b, hbS, hbB, hab⟩
      · obtain ⟨haS, haB⟩ := hB a (hL h2.2)
        exact ⟨b, (mem_sdiff.1 h2.1).1, a, haS, haB, hab.trans Sym2.eq_swap⟩
    · have h1 := (mem_layerPos.1 h).2
      rw [hab, SimpleGraph.mem_edgeSet] at h1
      have h2 := (crossBlock_adj_iff.1 (hH h1)).1
      rcases h2 with h2 | h2
      · obtain ⟨hbS, hbB⟩ := hB b h2.2
        exact ⟨a, hR h2.1, b, hbS, hbB, hab⟩
      · obtain ⟨haS, haB⟩ := hB a h2.2
        exact ⟨b, hR h2.1, a, haS, haB, hab.trans Sym2.eq_swap⟩

/-- The mask is not a free position. -/
theorem mask_not_mem {K K' H : Graph n} (e : Pair n) :
    (Layer.mask, e) ∉ layerPos Layer.aux K ∪ (layerPos Layer.aux K' ∪ layerPos Layer.fair H) := by
  simp [mem_layerPos]

/-- `B₀` lies in `B`. -/
theorem sideB₀_subset (G : Graph n) (S : Finset (Fin n)) : sideB₀ G S ⊆ sideB G S := by
  intro v hv
  obtain ⟨C, hC, hvC⟩ := mem_verts.1 hv
  have h1 : v ∈ verts (cellsB G S) := mem_verts.2 ⟨C, (reach_prefix _ _ _ _).subset hC, hvC⟩
  rwa [cellsB, verts_keyCells] at h1

/-- `A` and `B₀` are disjoint. -/
theorem disjoint_sideA_sideB₀ (G : Graph n) (S : Finset (Fin n)) :
    Disjoint (sideA G S) (sideB₀ G S) := by
  rw [Finset.disjoint_left]
  intro v hA hB
  have h1 := (mem_filter.1 hA).2
  have h2 := (mem_filter.1 (sideB₀_subset G S hB)).2
  exact h2 h1

/-- The parity of `x + y` is read off the parity of `x`. -/
theorem add_mod_two_congr {x x' y : ℕ} (h : Even x ↔ Even x') : (x + y) % 2 = (x' + y) % 2 := by
  rw [Nat.even_iff, Nat.even_iff] at h
  omega

/-- **The sides are equal**: if two graphs have the same parities inside `S` and the same
adjacency on every pair with an end outside `S`, every vertex has the same side. -/
theorem sideOf_eq_of_par {G G' : Graph n} {S : Finset (Fin n)}
    (hpar : ∀ v ∈ S, (Even (nbrCount G S v) ↔ Even (nbrCount G' S v)))
    (hout : ∀ u v, (u ∉ S ∨ v ∉ S) → (G.Adj u v ↔ G'.Adj u v)) (v : Fin n) :
    sideOf G v = sideOf G' v := by
  unfold sideOf
  by_cases hv : v ∈ S
  · have hc : nbrCount G Sᶜ v = nbrCount G' Sᶜ v :=
      nbrCount_congr_adj fun u hu => hout v u (Or.inr (mem_compl.1 hu))
    rw [← nbrCount_add_compl G S v, ← nbrCount_add_compl G' S v, hc]
    exact add_mod_two_congr (hpar v hv)
  · have hc : nbrCount G univ v = nbrCount G' univ v :=
      nbrCount_congr_adj fun u _ => hout v u (Or.inl hv)
    exact congrArg (· % 2) hc

end Exposure

open Exposure in
/-- **`lem::success`, step S5 (the adaptive exposure)**: for a configuration `c` and free
positions inside `W`, on the rows `W × L'` with `L' ⊆ B₁`, and on the fair bits of a graph `H`
of pairs between `R` and `B₁`, the event `{V_i = S, cfg = c}` is the parity event `Par S A`
intersected with an event `Loc` that does not depend on the free positions: once the internal
parities of `S` are prescribed, the outer side, the rankings, the prefixes and the mask are
read off the other bits. On `Loc` the pairs of `H` are masked. -/
theorem cfg_event_eq (S : Finset (Fin n)) (i : ℕ) (c : Cfg n) (hA : c.A ⊆ S)
    (hR : c.R ⊆ c.A) {L' : Finset (Fin n)} (hL : L' ⊆ c.B₁ S) {H : Graph n}
    (hH : H ≤ c.M ⊓ crossBlock c.R (c.B₁ S)) :
    ∃ Loc : Set (Bits n),
      DetBy (↑(layerPos Layer.aux (crossBlock c.W c.W) ∪ rowPos c.W L' H) :
        Set (Layer × Pair n))ᶜ (· ∈ Loc) ∧
      Loc ⊆ MaskEv H ∧
      {y : Bits n | sideSet (graphOf y) i = S ∧ cfg S y = c} = ParEv S c.A ∩ Loc := by
  refine ⟨{y | ∃ y' : Bits n, (∀ z, z ∉ layerPos Layer.aux (crossBlock c.W c.W) ∪
      rowPos c.W L' H → y' z = y z) ∧ sideSet (graphOf y') i = S ∧ cfg S y' = c},
    ?_, ?_, ?_⟩
  · intro x x' hxx
    apply propext
    constructor
    · rintro ⟨y', hy', h1, h2⟩
      exact ⟨y', fun z hz => (hy' z hz).trans (hxx z hz), h1, h2⟩
    · rintro ⟨y', hy', h1, h2⟩
      exact ⟨y', fun z hz => (hy' z hz).trans (hxx z hz).symm, h1, h2⟩
  · rintro y ⟨y', hy', -, hc⟩
    have hM : layerGraph Layer.mask y' = layerGraph Layer.mask y := by
      unfold layerGraph
      congr 1
      funext e
      exact hy' _ (mask_not_mem e)
    have h1 : H ≤ c.M := hH.trans inf_le_left
    rw [← hc] at h1
    show H ≤ layerGraph Layer.mask y
    rw [← hM]
    exact h1.trans inf_le_left
  · ext y
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun v hv => ?_, y, fun _ _ => rfl, h1, h2⟩
      rw [← h2]
      show _ ↔ v ∈ sideA (graphOf y) S
      rw [sideA, mem_filter]
      exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
    · rintro ⟨hpar, y', hy', h1, h2⟩
      have hA' : c.A = sideA (graphOf y') S := by rw [← h2]; rfl
      have hB₀' : c.B₀ = sideB₀ (graphOf y') S := by rw [← h2]; rfl
      have hd : Disjoint c.A c.B₀ := by
        rw [hA', hB₀']
        exact disjoint_sideA_sideB₀ _ _
      have hfree := mem_free_freePair hA hd hR hL (hH.trans inf_le_right)
      have hag : ∀ z, z ∉ layerPos Layer.aux (crossBlock c.W c.W) ∪ rowPos c.W L' H →
          y z = y' z := fun z hz => (hy' z hz).symm
      have hout : ∀ u v, (u ∉ S ∨ v ∉ S) → ((graphOf y).Adj u v ↔ (graphOf y').Adj u v) :=
        fun u v h => adj_iff_of_agree hfree hag (not_freePair_of_not_mem hA h)
      have hpar' : ∀ v ∈ S, (Even (nbrCount (graphOf y) S v) ↔
          Even (nbrCount (graphOf y') S v)) := by
        intro v hv
        rw [hpar v hv, hA', sideA, mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
      have hside := sideOf_eq_of_par hpar' hout
      refine ⟨?_, ?_⟩
      · rw [← h1]
        unfold sideSet
        exact filter_congr fun v _ => by rw [hside v]
      have hAB := sideA_congr hpar'
      have hcB : cellsB (graphOf y) S = cellsB (graphOf y') S := by
        refine cellsB_congr hAB.2 fun a ha b hb => adj_iff_of_agree hfree hag ?_
        rw [hAB.2] at ha hb
        have hna : a ∉ c.A := by
          rw [hA', sideA, mem_filter]
          exact fun h => (mem_filter.1 ha).2 h.2
        have hnb : b ∉ c.A := by
          rw [hA', sideA, mem_filter]
          exact fun h => (mem_filter.1 hb).2 h.2
        exact not_freePair_of_not_mem_A hna hnb
      have hB₀ : sideB₀ (graphOf y) S = sideB₀ (graphOf y') S := by
        rw [sideB₀, sideB₀, hcB]
      have hcA : cellsA (graphOf y) S = cellsA (graphOf y') S := by
        refine cellsA_congr hAB.1 hB₀ fun a ha b hb => adj_iff_of_agree hfree hag ?_
        rw [hB₀, ← hB₀'] at hb
        exact not_freePair_of_mem_B₀ hd a hb
      have hRe : sideR (graphOf y) S = sideR (graphOf y') S := by rw [sideR, sideR, hcA]
      have hPe : sideP (graphOf y) S = sideP (graphOf y') S := by rw [sideP, sideP, hcA]
      have hB₁ : sideB₁ (graphOf y) S = sideB₁ (graphOf y') S := by
        rw [sideB₁, sideB₁, hAB.2, hB₀]
      have hM : layerGraph Layer.mask y = layerGraph Layer.mask y' := by
        unfold layerGraph
        congr 1
        funext e
        exact hag _ (mask_not_mem e)
      rw [← h2]
      simp only [cfg, hAB.1, hB₀, hRe, hPe, hB₁, hM]

end Anchors

end GraphLinear
