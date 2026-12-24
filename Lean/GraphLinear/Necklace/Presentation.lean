import GraphLinear.Forest.Desc
import GraphLinear.Necklace.Cyclic
import GraphLinear.Necklace.Necklaces

/-!
# The marked graph of a collection of necklaces determines its codes

A well-formed collection of necklaces (records lem::necklaces) is a presentation of its marked
graph. The graph forces the presentation up to the order of the cycles and their rotations and
reflections: the attached forest is the same in every presentation (`forest_eq_of_toMGraph_eq`;
the parent of a tree vertex is its neighbour closer to the cycles, proved by induction on the
size of its subtree), and the cycles through a vertex are dihedrally equivalent
(`dihedralEquiv_of_toMGraph_eq`). Hence the multiset of canonical cycle words is an invariant of
the marked graph (`codes_eq_of_smul_eq`).
-/

namespace GraphLinear.Necklace.Necklaces

open Finset

variable {N : ℕ}

theorem adj_toMGraph {X : Necklaces N} {a b : Fin N} :
    X.toMGraph.graph.Adj a b ↔ a ≠ b ∧ ((∃ c ∈ X.cycles, CycAdj c a b) ∨
      X.forest.parent a = some b ∨ X.forest.parent b = some a) := by
  simp only [toMGraph, SimpleGraph.fromRel_adj, mem_zip_rotate_iff, CycAdj]
  constructor
  · rintro ⟨hne, (⟨c, hc, h⟩ | h) | (⟨c, hc, h⟩ | h)⟩
    · exact ⟨hne, Or.inl ⟨c, hc, Or.inl h⟩⟩
    · exact ⟨hne, Or.inr (Or.inl h)⟩
    · exact ⟨hne, Or.inl ⟨c, hc, Or.inr h⟩⟩
    · exact ⟨hne, Or.inr (Or.inr h)⟩
  · rintro ⟨hne, ⟨c, hc, h | h⟩ | h | h⟩
    · exact ⟨hne, Or.inl (Or.inl ⟨c, hc, h⟩)⟩
    · exact ⟨hne, Or.inr (Or.inl ⟨c, hc, h⟩)⟩
    · exact ⟨hne, Or.inl (Or.inr h)⟩
    · exact ⟨hne, Or.inr (Or.inr h)⟩

theorem WellFormed.nodup_of_mem {X : Necklaces N} (hX : X.WellFormed) {c : List (Fin N)}
    (hc : c ∈ X.cycles) : c.Nodup :=
  (List.nodup_flatten.1 hX.1).1 c hc

theorem WellFormed.eq_of_mem {X : Necklaces N} (hX : X.WellFormed) {c c' : List (Fin N)}
    (hc : c ∈ X.cycles) (hc' : c' ∈ X.cycles) {a : Fin N} (ha : a ∈ c) (ha' : a ∈ c') :
    c = c' := by
  by_contra hne
  have : Std.Symm (@List.Disjoint (Fin N)) := ⟨fun _ _ h => h.symm⟩
  exact List.disjoint_left.1 ((List.nodup_flatten.1 hX.1).2.forall hc hc' hne) ha ha'

theorem WellFormed.parent_eq_none_iff {X : Necklaces N} (hX : X.WellFormed) {v : Fin N} :
    X.forest.parent v = none ↔ ∃ c ∈ X.cycles, v ∈ c := by
  rw [hX.2.2.2 v, List.mem_flatten]

theorem WellFormed.cycles_nodup {X : Necklaces N} (hX : X.WellFormed) : X.cycles.Nodup := by
  refine (List.nodup_flatten.1 hX.1).2.imp_of_mem fun {c c'} hc _ hd he => ?_
  subst he
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil c (List.ne_nil_of_length_pos (by
    have := hX.2.1 c hc
    omega))
  exact List.disjoint_left.1 hd ha ha

/-! ### Neighbours on a cycle -/

theorem exists_follows {c : List (Fin N)} {a : Fin N} (ha : a ∈ c) :
    (∃ s, Follows c a s) ∧ ∃ p, Follows c p a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  refine ⟨⟨c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)), i, by simp, by simp⟩,
    c[(i + c.length - 1) % c.length]'(Nat.mod_lt _ (by omega)), (i + c.length - 1) % c.length,
    by simp, ?_⟩
  rw [Nat.mod_add_mod, show i + c.length - 1 + 1 = i + c.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hi]
  simp

theorem follows_ne {c : List (Fin N)} (hc : c.Nodup) (h3 : 3 ≤ c.length) {a s : Fin N}
    (hs : Follows c a s) (hp : Follows c s a) : False := by
  obtain ⟨i, h1, h2⟩ := hs
  obtain ⟨j, h1', h2'⟩ := hp
  have hi : i < c.length := (List.getElem?_eq_some_iff.1 h1).1
  have hj := idx_eq_of_nodup hc h2 h1'
  subst hj
  have e := idx_eq_of_nodup hc h2' h1
  have hj' : (i + 1) % c.length < c.length := Nat.mod_lt _ (by omega)
  rw [succ_mod_eq hj', succ_mod_eq hi] at e
  split_ifs at e <;> omega

theorem follows_irrefl {c : List (Fin N)} (hc : c.Nodup) (h3 : 3 ≤ c.length) {a : Fin N}
    (h : Follows c a a) : False := by
  obtain ⟨i, h1, h2⟩ := h
  have hi : i < c.length := (List.getElem?_eq_some_iff.1 h1).1
  have e := idx_eq_of_nodup hc h2 h1
  rw [succ_mod_eq hi] at e
  split_ifs at e <;> omega

/-! ### The forest is forced by the graph -/

theorem card_desc_lt {F : Forest.RForest N} (hF : F.Acyclic) {v c : Fin N}
    (hc : F.parent c = some v) : #(F.desc c) < #(F.desc v) := by
  refine card_lt_card ⟨fun w hw => ?_, fun h => ?_⟩
  · obtain ⟨k, -, hk⟩ := Forest.RForest.mem_desc.1 hw
    have h1 : F.anc w (k + 1) = some v := by
      rw [Forest.RForest.anc_succ, hk, Option.bind_some, hc]
    refine Forest.RForest.mem_desc.2 ⟨k + 1, mem_range.2 ?_, h1⟩
    by_contra hN
    rw [Forest.RForest.anc_eq_none_of_le (hF w) (by omega)] at h1
    cases h1
  · obtain ⟨k, -, hk⟩ := Forest.RForest.mem_desc.1 (h (Forest.RForest.mem_desc_self v))
    exact Forest.RForest.anc_ne_self hF (k := k + 1) (by omega)
      (by rw [Forest.RForest.anc_succ, hk, Option.bind_some, hc])

theorem parent_eq_of_toMGraph_eq {Z Y : Necklaces N} (hZ : Z.WellFormed) (hY : Y.WellFormed)
    (h : Z.toMGraph.graph = Y.toMGraph.graph) :
    ∀ v, Z.forest.parent v ≠ none → Y.forest.parent v = Z.forest.parent v := by
  have hZF := hZ.2.2.1
  have hYF := hY.2.2.1
  intro v
  induction hv : #(Z.forest.desc v) using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    intro hpv
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hpv
    have hIH : ∀ c, Z.forest.parent c = some v → Y.forest.parent c = some v := fun c hc =>
      (ih _ (hv ▸ card_desc_lt hZF hc) c rfl (by rw [hc]; simp)).trans hc
    have hvZ : ¬ ∃ c ∈ Z.cycles, v ∈ c := fun h' => by
      rw [← hZ.parent_eq_none_iff, hp] at h'
      cases h'
    -- in `Z`, the neighbours of `v` are its parent and its children
    have hnb : ∀ w, Y.toMGraph.graph.Adj v w →
        Z.forest.parent v = some w ∨ Z.forest.parent w = some v := by
      intro w hw
      rw [← h, adj_toMGraph] at hw
      rcases hw.2 with ⟨c, hc, hcw⟩ | h' | h'
      · exact absurd ⟨c, hc, hcw.mem_left⟩ hvZ
      · exact Or.inl h'
      · exact Or.inr h'
    cases hq : Y.forest.parent v with
    | none =>
      exfalso
      obtain ⟨d, hd, hvd⟩ := hY.parent_eq_none_iff.1 hq
      obtain ⟨⟨s, hs⟩, ⟨q, hq'⟩⟩ := exists_follows hvd
      have key : ∀ u, CycAdj d v u → u = p := by
        intro u hu
        have hadj : Y.toMGraph.graph.Adj v u := adj_toMGraph.2 ⟨fun e => by
          subst e
          rcases hu with hu | hu <;>
            exact follows_irrefl (hY.nodup_of_mem hd) (hY.2.1 d hd) hu,
          Or.inl ⟨d, hd, hu⟩⟩
        rcases hnb u hadj with h' | h'
        · rw [hp] at h'
          exact (Option.some.inj h').symm
        · have hu' := hIH u h'
          have hroot : Y.forest.parent u = none := hY.parent_eq_none_iff.2
            ⟨d, hd, hu.elim Follows.mem_right Follows.mem_left⟩
          rw [hroot] at hu'
          cases hu'
      have e1 := key s (Or.inl hs)
      have e2 := key q (Or.inr hq')
      subst e1
      exact follows_ne (hY.nodup_of_mem hd) (hY.2.1 d hd) hs (e2 ▸ hq')
    | some w =>
      have hadj : Y.toMGraph.graph.Adj v w := adj_toMGraph.2 ⟨fun e => by
        subst e
        exact Forest.RForest.anc_ne_self hYF (k := 1) (by omega) hq, Or.inr (Or.inl hq)⟩
      rcases hnb w hadj with h' | h'
      · rw [h']
      · have hw := hIH w h'
        exact absurd (show Y.forest.anc v 2 = some v by
          rw [Forest.RForest.anc_succ, Forest.RForest.anc_one, hq, Option.bind_some, hw])
          (Forest.RForest.anc_ne_self hYF (by omega))

/-- Two well-formed presentations of one marked graph have the same attached forest. -/
theorem forest_eq_of_toMGraph_eq {Z Y : Necklaces N} (hZ : Z.WellFormed) (hY : Y.WellFormed)
    (h : Z.toMGraph = Y.toMGraph) : Z.forest = Y.forest := by
  have hg : Z.toMGraph.graph = Y.toMGraph.graph := by rw [h]
  refine Forest.RForest.ext (funext fun v => ?_) ?_
  · by_cases hz : Z.forest.parent v = none
    · by_cases hy : Y.forest.parent v = none
      · rw [hz, hy]
      · exact parent_eq_of_toMGraph_eq hY hZ hg.symm v hy
    · exact (parent_eq_of_toMGraph_eq hZ hY hg v hz).symm
  · exact congrArg Forest.MGraph.mark h

/-! ### The cycles are forced up to rotations and reflections -/

theorem cycAdj_of_toMGraph_eq {Z Y : Necklaces N} (hZ : Z.WellFormed) (hY : Y.WellFormed)
    (h : Z.toMGraph = Y.toMGraph) {c d : List (Fin N)} (hc : c ∈ Z.cycles) (hd : d ∈ Y.cycles)
    {a b : Fin N} (ha : a ∈ c) (hab : CycAdj d a b) : CycAdj c a b := by
  have hF := forest_eq_of_toMGraph_eq hZ hY h
  have hadj : Y.toMGraph.graph.Adj a b := adj_toMGraph.2 ⟨fun e => by
    subst e
    rcases hab with hu | hu <;> exact follows_irrefl (hY.nodup_of_mem hd) (hY.2.1 d hd) hu,
    Or.inl ⟨d, hd, hab⟩⟩
  rw [← h, adj_toMGraph] at hadj
  have hra : Z.forest.parent a = none := hZ.parent_eq_none_iff.2 ⟨c, hc, ha⟩
  have hrb : Z.forest.parent b = none := by
    rw [hF]
    exact hY.parent_eq_none_iff.2 ⟨d, hd, hab.elim Follows.mem_right Follows.mem_left⟩
  rcases hadj.2 with ⟨c', hc', h'⟩ | h' | h'
  · rwa [hZ.eq_of_mem hc hc' ha h'.mem_left]
  · rw [hra] at h'
    cases h'
  · rw [hrb] at h'
    cases h'

/-- Cycles of two well-formed presentations of one marked graph through a common vertex are
dihedrally equivalent. -/
theorem dihedralEquiv_of_toMGraph_eq {Z Y : Necklaces N} (hZ : Z.WellFormed)
    (hY : Y.WellFormed) (h : Z.toMGraph = Y.toMGraph) {c d : List (Fin N)} (hc : c ∈ Z.cycles)
    (hd : d ∈ Y.cycles) {x : Fin N} (hxc : x ∈ c) (hxd : x ∈ d) : DihedralEquiv c d := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hxc
  obtain ⟨j, hj, hdj⟩ := List.mem_iff_getElem.1 hxd
  have hc3 := hZ.2.1 c hc
  have hd3 := hY.2.1 d hd
  have hcn := hZ.nodup_of_mem hc
  have hdn := hY.nodup_of_mem hd
  set n := c.length
  set c₁ := c.rotate i
  set d₁ := d.rotate j
  have hc₁ : DihedralEquiv c c₁ := ⟨i, Or.inl rfl⟩
  have hd₁ : DihedralEquiv d d₁ := ⟨j, Or.inl rfl⟩
  have hc₁n : c₁.Nodup := (List.nodup_rotate).2 hcn
  have hd₁n : d₁.Nodup := (List.nodup_rotate).2 hdn
  have hc₁l : c₁.length = n := List.length_rotate _ _
  have hd₁l : d₁.length = d.length := List.length_rotate _ _
  have hc₁0 : c₁[0]? = some c[i] := by
    rw [List.getElem?_rotate (by omega), zero_add, Nat.mod_eq_of_lt hi]
    simp
  have hd₁0 : d₁[0]? = some c[i] := by
    rw [List.getElem?_rotate (by omega), zero_add, Nat.mod_eq_of_lt hj, ← hdj]
    simp
  -- transfer of consecutive pairs from `d₁` to any reading of `c`
  have htr : ∀ c₂ : List (Fin N), DihedralEquiv c c₂ →
      ∀ a ∈ c₂, ∀ b, Follows d₁ a b → CycAdj c₂ a b := by
    intro c₂ hc₂ a ha b hab
    rw [cycAdj_of_dihedralEquiv hc₂]
    exact cycAdj_of_toMGraph_eq hZ hY h hc hd ((hc₂.mem_iff).1 ha)
      ((cycAdj_of_dihedralEquiv hd₁).1 (Or.inl hab))
  -- the second element of `d₁` is a neighbour of `x` in `c₁`
  obtain ⟨y, hy⟩ : ∃ y, d₁[1]? = some y := ⟨d₁[1]'(by omega), List.getElem?_eq_getElem _⟩
  have hfy : Follows d₁ c[i] y := ⟨0, hd₁0, by rw [Nat.mod_eq_of_lt (by omega)]; exact hy⟩
  have hs : Follows c₁ c[i] (c₁[1]'(by omega)) :=
    ⟨0, hc₁0, by rw [Nat.mod_eq_of_lt (by omega)]; simp⟩
  have hp : Follows c₁ (c₁[n - 1]'(by omega)) c[i] :=
    ⟨n - 1, by simp, by rw [hc₁l, show n - 1 + 1 = n by omega, Nat.mod_self]; exact hc₁0⟩
  have hmem : c[i] ∈ c₁ := List.mem_rotate.2 (List.getElem_mem _)
  rcases (cycAdj_iff_of_follows hc₁n hs hp).1 (htr c₁ hc₁ _ hmem _ hfy) with e | e
  · have := eq_of_follows hc₁n hd₁n (by omega) (by omega) (by rw [hc₁0, hd₁0])
      (by rw [hy, e]; simp) (htr c₁ hc₁)
    exact hc₁.trans (this ▸ hd₁.symm)
  · set c₂ := c₁.reverse.rotate (n - 1)
    have hc₂ : DihedralEquiv c c₂ := hc₁.trans ⟨n - 1, Or.inr rfl⟩
    have hc₂n : c₂.Nodup := (List.nodup_rotate).2 (List.nodup_reverse.2 hc₁n)
    have hc₂0 : c₂[0]? = some c[i] := by
      rw [List.getElem?_rotate (by simp; omega), List.length_reverse, hc₁l, zero_add,
        Nat.mod_eq_of_lt (by omega), List.getElem?_reverse (by omega), hc₁l,
        show n - 1 - (n - 1) = 0 by omega, hc₁0]
    have hc₂1 : c₂[1]? = c₁[n - 1]? := by
      rw [List.getElem?_rotate (by simp; omega), List.length_reverse, hc₁l,
        show 1 + (n - 1) = n by omega, Nat.mod_self, List.getElem?_reverse (by omega), hc₁l,
        show n - 1 - 0 = n - 1 by omega]
    have := eq_of_follows hc₂n hd₁n (by simp [c₂]; omega) (by omega) (by rw [hc₂0, hd₁0])
      (by rw [hy, e, hc₂1, List.getElem?_eq_getElem]) (htr c₂ hc₂)
    exact hc₂.trans (this ▸ hd₁.symm)

/-- Two well-formed presentations of one marked graph have the same canonical cycle words. -/
theorem codes_eq_of_toMGraph_eq {Z Y : Necklaces N} (hZ : Z.WellFormed) (hY : Y.WellFormed)
    (h : Z.toMGraph = Y.toMGraph) : Z.codes = Y.codes := by
  have hF := forest_eq_of_toMGraph_eq hZ hY h
  have hroot : ∀ v, (∃ c ∈ Z.cycles, v ∈ c) ↔ ∃ d ∈ Y.cycles, v ∈ d := fun v => by
    rw [← hZ.parent_eq_none_iff, ← hY.parent_eq_none_iff, hF]
  have hne : ∀ c ∈ Z.cycles, c ≠ [] := fun c hc =>
    List.ne_nil_of_length_pos (by have := hZ.2.1 c hc; omega)
  have hex : ∀ c (hc : c ∈ Z.cycles), ∃ d ∈ Y.cycles, c.head (hne c hc) ∈ d := fun c hc =>
    (hroot _).1 ⟨c, hc, List.head_mem _⟩
  choose! f hf using hex
  unfold codes
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Multiset.coe_nodup.2 hZ.cycles_nodup)
    (Multiset.coe_nodup.2 hY.cycles_nodup) (fun c _ => f c)
    (fun c hc => Multiset.mem_coe.2 (hf c (Multiset.mem_coe.1 hc)).1) ?_ ?_ ?_
  · intro c₁ h₁ c₂ h₂ he
    have h₁' := Multiset.mem_coe.1 h₁
    have h₂' := Multiset.mem_coe.1 h₂
    have hd₂ := hf c₂ h₂'
    have e₂ := dihedralEquiv_of_toMGraph_eq hZ hY h h₂' hd₂.1 (List.head_mem _) hd₂.2
    have hx : c₁.head (hne c₁ h₁') ∈ c₂ := (e₂.mem_iff).1 (he ▸ (hf c₁ h₁').2)
    exact hZ.eq_of_mem h₁' h₂' (List.head_mem _) hx
  · intro d hd
    have hd' := Multiset.mem_coe.1 hd
    obtain ⟨c, hc, hxc⟩ := (hroot _).2 ⟨d, hd', List.head_mem (List.ne_nil_of_length_pos
      (by have := hY.2.1 d hd'; omega))⟩
    refine ⟨c, Multiset.mem_coe.2 hc, ?_⟩
    have e := dihedralEquiv_of_toMGraph_eq hZ hY h hc (hf c hc).1 (List.head_mem _) (hf c hc).2
    exact hY.eq_of_mem (hf c hc).1 hd' ((e.mem_iff).2 hxc) (List.head_mem _)
  · intro c hc
    have hc' := Multiset.mem_coe.1 hc
    have e := dihedralEquiv_of_toMGraph_eq hZ hY h hc' (hf c hc').1 (List.head_mem _)
      (hf c hc').2
    rw [cycleCode, cycleCode, hF]
    exact (dihedralMin_eq_iff _ _).2 (e.map _)

/-! ### Relabelling -/

/-- The collection relabelled by `σ`. -/
def relabel (σ : Equiv.Perm (Fin N)) (X : Necklaces N) : Necklaces N :=
  ⟨X.cycles.map (List.map σ), σ • X.forest⟩

theorem wellFormed_relabel {X : Necklaces N} (hX : X.WellFormed) (σ : Equiv.Perm (Fin N)) :
    (relabel σ X).WellFormed := by
  have hflat : (relabel σ X).cycles.flatten = X.cycles.flatten.map σ := by
    rw [relabel, List.map_flatten]
  refine ⟨by rw [hflat]; exact hX.1.map σ.injective, fun c hc => ?_,
    (Forest.RForest.acyclic_smul_iff σ _).2 hX.2.2.1, fun v => ?_⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    rw [List.length_map]
    exact hX.2.1 c₀ hc₀
  · obtain ⟨v, rfl⟩ := σ.surjective v
    rw [hflat, relabel, Forest.RForest.parent_smul_apply, Option.map_eq_none_iff,
      List.mem_map_of_injective σ.injective]
    exact hX.2.2.2 v

theorem toMGraph_relabel (σ : Equiv.Perm (Fin N)) (X : Necklaces N) :
    (relabel σ X).toMGraph = σ • X.toMGraph := by
  refine Forest.MGraph.ext ?_ rfl
  ext a b
  obtain ⟨a, rfl⟩ := σ.surjective a
  obtain ⟨b, rfl⟩ := σ.surjective b
  rw [Forest.MGraph.smul_graph, smul_adj_apply, adj_toMGraph, adj_toMGraph]
  simp only [relabel, List.mem_map, Forest.RForest.parent_smul_apply, Option.map_eq_some_iff,
    σ.injective.eq_iff, σ.injective.ne_iff, exists_eq_right]
  refine and_congr Iff.rfl (or_congr ⟨?_, ?_⟩ Iff.rfl)
  · rintro ⟨c', ⟨c, hc, rfl⟩, h⟩
    exact ⟨c, hc, (cycAdj_map_iff σ.injective).1 h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c.map σ, ⟨c, hc, rfl⟩, (cycAdj_map_iff σ.injective).2 h⟩

theorem codes_relabel (σ : Equiv.Perm (Fin N)) (X : Necklaces N) :
    (relabel σ X).codes = X.codes := by
  unfold codes
  rw [relabel, List.map_map]
  congr 2
  funext c
  simp only [Function.comp_apply, cycleCode, List.map_map]
  congr 2
  funext v
  exact Forest.RForest.code_smul σ _ v

/-- Isomorphic marked graphs of well-formed collections have the same canonical cycle words. -/
theorem codes_eq_of_smul_eq {X Y : Necklaces N} (hX : X.WellFormed) (hY : Y.WellFormed)
    {σ : Equiv.Perm (Fin N)} (h : σ • X.toMGraph = Y.toMGraph) : X.codes = Y.codes :=
  (codes_relabel σ X).symm.trans
    (codes_eq_of_toMGraph_eq (wellFormed_relabel hX σ) hY (by rw [toMGraph_relabel, h]))

end GraphLinear.Necklace.Necklaces
