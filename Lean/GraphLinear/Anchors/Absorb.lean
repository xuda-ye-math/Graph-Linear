import GraphLinear.Anchors.Mask
import Mathlib.Combinatorics.SimpleGraph.Trails

/-!
# Absorption, the counting form (`anchors lem::tree`, part 2)

A finite set `F` of pairs has the boundary `bd F`, the vertices at an odd number of its pairs.
The boundary is additive under symmetric differences (`bd_symmDiff`) and has even size, by the
handshake lemma (`even_card_bd`). For a graph `H` that is connected on `τ`, the boundaries of
the sets of pairs of `H` are exactly the even subsets of `τ`: a path from `u` to `v` has the
boundary `{u, v}` (`exists_bd`). Hence every non-empty fibre of the boundary map is a coset of
its kernel, and counting all `2^|E(H)|` sets gives the size `2^(|E(H)| + 1 - |τ|)` of every
fibre over an even subset of `τ` (`card_fib`, `absorb_count`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open GraphLinear.Refine
open scoped Classical symmDiff

variable {n : ℕ}

namespace Absorb

/-- The number of the pairs of `F` at the vertex `v`. -/
noncomputable def inc (F : Finset (Sym2 (Fin n))) (v : Fin n) : ℕ := #(F.filter (v ∈ ·))

/-- The boundary of a set of pairs: the vertices at an odd number of its pairs. -/
noncomputable def bd (F : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  univ.filter fun v => Odd (inc F v)

theorem mem_bd {F : Finset (Sym2 (Fin n))} {v : Fin n} : v ∈ bd F ↔ Odd (inc F v) := by
  simp [bd]

/-- The parity of the size of a symmetric difference is the sum of the parities. -/
theorem even_card_symmDiff {α : Type*} [DecidableEq α] (X Y : Finset α) :
    Even #(X ∆ Y) ↔ (Even #X ↔ Even #Y) := by
  have h1 : #(X ∆ Y) + #(X ∩ Y) = #(X ∪ Y) := by
    rw [symmDiff_eq_sup_sdiff_inf]
    exact card_sdiff_add_card_eq_card inter_subset_union
  have h2 := card_union_add_card_inter X Y
  have h3 : #X + #Y = #(X ∆ Y) + 2 * #(X ∩ Y) := by omega
  have h4 : Even (2 * #(X ∩ Y)) := even_two_mul _
  rw [← Nat.even_add, h3, Nat.even_add]
  tauto

theorem filter_mem_symmDiff (F G : Finset (Sym2 (Fin n))) (v : Fin n) :
    (F ∆ G).filter (v ∈ ·) = F.filter (v ∈ ·) ∆ G.filter (v ∈ ·) := by
  ext e
  simp only [mem_filter, mem_symmDiff]
  tauto

/-- The boundary is additive: `bd (F ∆ G) = bd F ∆ bd G`. -/
theorem bd_symmDiff (F G : Finset (Sym2 (Fin n))) : bd (F ∆ G) = bd F ∆ bd G := by
  ext v
  simp only [mem_symmDiff, mem_bd, inc, filter_mem_symmDiff, ← Nat.not_even_iff_odd,
    even_card_symmDiff]
  tauto

@[simp] theorem bd_empty : bd (∅ : Finset (Sym2 (Fin n))) = ∅ := by
  ext v
  simp [mem_bd, inc]

/-- A single pair has its two ends as the boundary. -/
theorem bd_pair (a b : Fin n) : bd {s(a, b)} = {a, b} := by
  ext v
  rw [mem_bd, inc, filter_singleton]
  by_cases h : v ∈ s(a, b)
  · simp only [h, ↓reduceIte, card_singleton]
    rw [Sym2.mem_iff] at h
    simp only [mem_insert, mem_singleton]
    exact ⟨fun _ => h, fun _ => odd_one⟩
  · simp only [h, ↓reduceIte, card_empty]
    rw [Sym2.mem_iff] at h
    simp only [mem_insert, mem_singleton]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

/-- **The handshake lemma**: a set of pairs of distinct vertices has a boundary of even size. -/
theorem even_card_bd {F : Finset (Sym2 (Fin n))} (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    Even #(bd F) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert e F he ih =>
    have hF' : ∀ e ∈ F, ¬ e.IsDiag := fun e' h' => hF e' (mem_insert_of_mem h')
    have e1 : insert e F = {e} ∆ F := by
      rw [symmDiff_eq_union (disjoint_singleton_left.2 he), insert_eq]
    obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) e
    have hab : a ≠ b := by simpa using hF _ (mem_insert_self _ _)
    rw [e1, bd_symmDiff, bd_pair a b, even_card_symmDiff, card_pair hab]
    have h2 : Even 2 := even_two
    tauto

/-! ### The pairs of a graph -/

/-- The pairs of a graph as a finite set. -/
noncomputable def edgesOf (G : Graph n) : Finset (Sym2 (Fin n)) := univ.filter (· ∈ G.edgeSet)

theorem mem_edgesOf {G : Graph n} {e : Sym2 (Fin n)} : e ∈ edgesOf G ↔ e ∈ G.edgeSet := by
  simp [edgesOf]

theorem coe_edgesOf (G : Graph n) : (↑(edgesOf G) : Set (Sym2 (Fin n))) = G.edgeSet := by
  ext e
  simp [edgesOf]

theorem not_isDiag_of_mem_edgesOf {G : Graph n} {e : Sym2 (Fin n)} (h : e ∈ edgesOf G) :
    ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (mem_edgesOf.1 h)

theorem ncard_edgeSet_eq (G : Graph n) : G.edgeSet.ncard = #(edgesOf G) := by
  rw [← coe_edgesOf, Set.ncard_coe_finset]

/-- A set of pairs of `G` is the set of the pairs of the graph that it spans. -/
theorem edgesOf_fromEdgeSet {F : Finset (Sym2 (Fin n))} (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    edgesOf (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 (Fin n)))) = F := by
  ext e
  rw [mem_edgesOf, SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · intro h
    exact ⟨h, hF e h⟩

/-- For `v ∈ S`, the number of neighbours of `v` in `S` is the number of the pairs of `G` at `v`
with both ends in `S`. -/
theorem nbrCount_eq_inc (G : Graph n) {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) :
    nbrCount G S v = inc ((edgesOf G).filter fun e => ∀ w ∈ e, w ∈ S) v := by
  unfold nbrCount inc
  rw [filter_filter]
  refine card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    rw [mem_filter] at hw ⊢
    refine ⟨mem_edgesOf.2 hw.2, fun x hx => ?_, Sym2.mem_mk_left v w⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact hv
    · exact hw.1
  · intro w₁ _ w₂ _ h
    exact Sym2.congr_right.1 h
  · intro e he
    rw [mem_filter] at he
    obtain ⟨he1, he2, he3⟩ := he
    obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) e
    have hadj : G.Adj a b := mem_edgesOf.1 he1
    rcases Sym2.mem_iff.1 he3 with rfl | rfl
    · exact ⟨b, mem_filter.2 ⟨he2 b (Sym2.mem_mk_right _ _), hadj⟩, rfl⟩
    · exact ⟨a, mem_filter.2 ⟨he2 a (Sym2.mem_mk_left _ _), hadj.symm⟩, Sym2.eq_swap⟩

/-- The degree is the number of the pairs of the graph at the vertex. -/
theorem deg_eq_inc (G : Graph n) (v : Fin n) : deg G v = inc (edgesOf G) v := by
  have e : deg G v = nbrCount G univ v := rfl
  have h : (edgesOf G).filter (fun e => ∀ w ∈ e, w ∈ (univ : Finset (Fin n))) = edgesOf G :=
    filter_true_of_mem fun e _ => fun w (_ : w ∈ e) => mem_univ w
  rw [e, nbrCount_eq_inc G (mem_univ v), h]

/-- The boundary of a set of pairs of a graph connected on `τ` lies in `τ`. -/
theorem bd_subset {H : Graph n} {τ : Finset (Fin n)} (hH : ConnectedOn H τ)
    {F : Finset (Sym2 (Fin n))} (hF : F ⊆ edgesOf H) : bd F ⊆ τ := by
  intro v hv
  rw [mem_bd] at hv
  obtain ⟨e, he⟩ := card_pos.1 hv.pos
  rw [mem_filter] at he
  exact hH.mem_of_mem_edgeSet (mem_edgesOf.1 (hF he.1)) v he.2

/-- A path from `u` to `v ≠ u` has the boundary `{u, v}`. -/
theorem exists_bd_pair {H : Graph n} {u v : Fin n} (huv : u ≠ v) (h : H.Reachable u v) :
    ∃ P ⊆ edgesOf H, bd P = {u, v} := by
  obtain ⟨p⟩ := h
  have ht : p.bypass.IsTrail := (SimpleGraph.Walk.bypass_isPath p).isTrail
  refine ⟨p.bypass.edges.toFinset, fun e he => mem_edgesOf.2
    (p.bypass.edges_subset_edgeSet (List.mem_toFinset.1 he)), ?_⟩
  ext x
  rw [mem_bd, ← Nat.not_even_iff_odd]
  have hc : inc p.bypass.edges.toFinset x = p.bypass.edges.countP (fun e => x ∈ e) := by
    unfold inc
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (ht.edges_nodup.filter _),
      List.toFinset_filter]
    rfl
  rw [hc, ht.even_countP_edges_iff]
  simp only [mem_insert, mem_singleton]
  tauto

/-- **The image of the boundary map**: every even subset of `τ` is the boundary of a set of
pairs of a graph that is connected on `τ`. -/
theorem exists_bd {H : Graph n} {τ : Finset (Fin n)} (hH : ConnectedOn H τ)
    (O : Finset (Fin n)) (hO : O ⊆ τ) (he : Even #O) : ∃ F ⊆ edgesOf H, bd F = O := by
  induction h : #O using Nat.strong_induction_on generalizing O with
  | _ m ih =>
  rcases O.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨∅, empty_subset _, bd_empty⟩
  · have h1 : 1 < #O := by
      have h0 : 0 < #O := card_pos.2 ⟨u, hu⟩
      rcases he with ⟨r, hr⟩
      omega
    obtain ⟨v, hv, hvu⟩ := exists_mem_ne h1 u
    have hc : #((O.erase u).erase v) + 2 = #O := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hvu, hv⟩), card_erase_of_mem hu]
      omega
    have hO' : (O.erase u).erase v ⊆ τ := fun w hw => hO (mem_of_mem_erase (mem_of_mem_erase hw))
    have he' : Even #((O.erase u).erase v) := by
      rw [← hc] at he
      exact (Nat.even_add.1 he).2 even_two
    obtain ⟨F, hF, hbd⟩ := ih _ (by omega) _ hO' he' rfl
    obtain ⟨P, hP, hbdP⟩ := exists_bd_pair hvu.symm (hH.2.2 u (hO hu) v (hO hv))
    refine ⟨F ∆ P, fun e he => ?_, ?_⟩
    · rcases mem_symmDiff.1 he with ⟨h, -⟩ | ⟨h, -⟩
      · exact hF h
      · exact hP h
    · rw [bd_symmDiff, hbd, hbdP]
      ext w
      simp only [mem_symmDiff, mem_erase, mem_insert, mem_singleton]
      by_cases hwu : w = u
      · subst hwu
        tauto
      · by_cases hwv : w = v
        · subst hwv
          tauto
        · tauto

/-! ### Counting -/

/-- Half of the subsets of a non-empty set have even size. -/
theorem card_even_subsets {τ : Finset (Fin n)} (hτ : τ.Nonempty) :
    #(τ.powerset.filter fun O => Even #O) * 2 = 2 ^ #τ := by
  obtain ⟨a, ha⟩ := hτ
  have hpar : ∀ O : Finset (Fin n), Even #(O ∆ {a}) ↔ ¬ Even #O := by
    intro O
    rw [even_card_symmDiff, card_singleton]
    simp
  have hsub : ∀ O ⊆ τ, O ∆ {a} ⊆ τ := by
    intro O hO x hx
    rcases mem_symmDiff.1 hx with ⟨h, -⟩ | ⟨h, -⟩
    · exact hO h
    · rw [mem_singleton.1 h]
      exact ha
  have h1 : #(τ.powerset.filter fun O => Even #O) =
      #(τ.powerset.filter fun O => ¬ Even #O) := by
    refine card_nbij' (· ∆ {a}) (· ∆ {a}) ?_ ?_ ?_ ?_
    · intro O hO
      simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hO ⊢
      exact ⟨hsub O hO.1, fun h => (hpar O).1 h hO.2⟩
    · intro O hO
      simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hO ⊢
      exact ⟨hsub O hO.1, (hpar O).2 hO.2⟩
    · intro O _
      exact symmDiff_symmDiff_cancel_right _ _
    · intro O _
      exact symmDiff_symmDiff_cancel_right _ _
  have h2 := card_filter_add_card_filter_not (s := τ.powerset) fun O => Even #O
  rw [card_powerset] at h2
  rw [← h2, ← h1]
  ring

/-- The sets of pairs of `H` with the boundary `O`. -/
noncomputable def fib (H : Graph n) (O : Finset (Fin n)) : Finset (Finset (Sym2 (Fin n))) :=
  (edgesOf H).powerset.filter fun F => bd F = O

/-- The fibres are cosets: translating by a set of pairs with the boundary `O₀` maps the fibre
over `O` onto the fibre over `O ∆ O₀`. -/
theorem card_fib_translate {H : Graph n} {O O₀ : Finset (Fin n)} {F₀ : Finset (Sym2 (Fin n))}
    (hF₀ : F₀ ⊆ edgesOf H) (h₀ : bd F₀ = O₀) : #(fib H O) = #(fib H (O ∆ O₀)) := by
  have hsub : ∀ F ⊆ edgesOf H, F ∆ F₀ ⊆ edgesOf H := by
    intro F hF e he
    rcases mem_symmDiff.1 he with ⟨h, -⟩ | ⟨h, -⟩
    · exact hF h
    · exact hF₀ h
  refine card_nbij' (· ∆ F₀) (· ∆ F₀) ?_ ?_ ?_ ?_
  · intro F hF
    simp only [fib, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hF ⊢
    exact ⟨hsub F hF.1, by rw [bd_symmDiff, hF.2, h₀]⟩
  · intro F hF
    simp only [fib, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hF ⊢
    exact ⟨hsub F hF.1, by rw [bd_symmDiff, hF.2, h₀, symmDiff_symmDiff_cancel_right]⟩
  · intro F _
    exact symmDiff_symmDiff_cancel_right _ _
  · intro F _
    exact symmDiff_symmDiff_cancel_right _ _

/-- **The fibres of the boundary map** of a graph `H` connected on `τ`: the number of the sets of
pairs of `H` with the boundary `O` is `2^(|E(H)| + 1 - |τ|)` if `O` is an even subset of `τ`,
and `0` otherwise. -/
theorem card_fib {H : Graph n} {τ : Finset (Fin n)} (hH : ConnectedOn H τ) (O : Finset (Fin n)) :
    #(fib H O) = if O ⊆ τ ∧ Even #O then 2 ^ (#(edgesOf H) + 1 - #τ) else 0 := by
  have hK : ∀ O, O ⊆ τ → Even #O → #(fib H O) = #(fib H ∅) := by
    intro O hO he
    obtain ⟨F₀, hF₀, h₀⟩ := exists_bd hH O hO he
    rw [card_fib_translate hF₀ h₀, symmDiff_self]
    rfl
  have hbd : ∀ F ∈ (edgesOf H).powerset, bd F ∈ τ.powerset.filter fun O => Even #O := by
    intro F hF
    rw [mem_powerset] at hF
    rw [mem_filter, mem_powerset]
    exact ⟨bd_subset hH hF, even_card_bd fun e he => not_isDiag_of_mem_edgesOf (hF he)⟩
  have htot : 2 ^ #(edgesOf H) = #(τ.powerset.filter fun O => Even #O) * #(fib H ∅) := by
    rw [← card_powerset, card_eq_sum_card_fiberwise hbd, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun O hO => ?_
    rw [mem_filter, mem_powerset] at hO
    exact hK O hO.1 hO.2
  have hK1 : 1 ≤ #(fib H ∅) := card_pos.2 ⟨∅, by simp [fib]⟩
  have hev := card_even_subsets hH.1
  have ht : 1 ≤ #τ := card_pos.2 hH.1
  obtain ⟨E, hE⟩ : ∃ E, E = #(edgesOf H) := ⟨_, rfl⟩
  obtain ⟨t, htt⟩ : ∃ t, t + 1 = #τ := ⟨#τ - 1, by omega⟩
  obtain ⟨K, hKK⟩ : ∃ K, K = #(fib H ∅) := ⟨_, rfl⟩
  rw [← htt, pow_succ] at hev
  have hev' : #(τ.powerset.filter fun O => Even #O) = 2 ^ t := by omega
  rw [hev', ← hE, ← hKK] at htot
  rw [← hKK] at hK1
  have hte : t ≤ E := by
    by_contra hlt
    have h3 : 2 ^ E < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
    nlinarith
  have hKv : K = 2 ^ (E - t) := by
    have h4 : 2 ^ E = 2 ^ t * 2 ^ (E - t) := by
      rw [← pow_add, Nat.add_sub_cancel' hte]
    rw [h4] at htot
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) htot).symm
  split_ifs with h
  · rw [hK O h.1 h.2, ← hKK, hKv, ← hE, ← htt]
    congr 1
    omega
  · rw [card_eq_zero, fib, filter_eq_empty_iff]
    intro F hF hbdF
    apply h
    have h5 := hbd F hF
    rw [hbdF, mem_filter, mem_powerset] at h5
    exact h5

end Absorb

open Absorb

/-- The absorption lemma in its counting form (`anchors lem::tree` part 2, steps T4, T5; for a
tree this is the leaf elimination): for a connected graph `H` on `τ` and a set `O ⊆ τ`, the
number of subgraphs of `H` whose vertices of odd degree are exactly `O` is
`2^(|E(H)| + 1 - |τ|)` if `|O|` is even, and `0` if `|O|` is odd. -/
theorem absorb_count {H : Graph n} {τ : Finset (Fin n)} (hH : ConnectedOn H τ)
    {O : Finset (Fin n)} (hO : O ⊆ τ) :
    #(univ.filter fun φ : Graph n => φ ≤ H ∧ ∀ v, (Odd (deg φ v) ↔ v ∈ O)) =
      if Even #O then 2 ^ (H.edgeSet.ncard + 1 - #τ) else 0 := by
  have e : #(univ.filter fun φ : Graph n => φ ≤ H ∧ ∀ v, (Odd (deg φ v) ↔ v ∈ O)) =
      #(fib H O) := by
    refine card_nbij' edgesOf (fun F => SimpleGraph.fromEdgeSet (↑F : Set (Sym2 (Fin n))))
      ?_ ?_ ?_ ?_
    · intro φ hφ
      simp only [fib, coe_filter, mem_univ, true_and, mem_powerset, Set.mem_ofPred_eq] at hφ ⊢
      refine ⟨fun e he => mem_edgesOf.2 (SimpleGraph.edgeSet_mono hφ.1 (mem_edgesOf.1 he)), ?_⟩
      ext v
      rw [mem_bd, ← deg_eq_inc]
      exact hφ.2 v
    · intro F hF
      simp only [fib, coe_filter, mem_univ, true_and, mem_powerset, Set.mem_ofPred_eq] at hF ⊢
      have hdiag : ∀ e ∈ F, ¬ e.IsDiag := fun e he => not_isDiag_of_mem_edgesOf (hF.1 he)
      refine ⟨fun a b hab => ?_, fun v => ?_⟩
      · rw [SimpleGraph.fromEdgeSet_adj] at hab
        exact mem_edgesOf.1 (hF.1 hab.1)
      · rw [deg_eq_inc, edgesOf_fromEdgeSet hdiag, ← mem_bd, hF.2]
    · intro φ _
      simp only
      rw [coe_edgesOf, SimpleGraph.fromEdgeSet_edgeSet]
    · intro F hF
      simp only [fib, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hF
      exact edgesOf_fromEdgeSet fun e he => not_isDiag_of_mem_edgesOf (hF.1 he)
  rw [e, card_fib hH O, ncard_edgeSet_eq]
  simp only [hO, true_and]

end Anchors

end GraphLinear
