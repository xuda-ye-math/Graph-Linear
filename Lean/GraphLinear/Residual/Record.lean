import GraphLinear.Residual.Output

/-!
# Records of local instances and the inputs read by the completion

Two facts behind records prop::residual. The record of a labelled local instance whose pair
colours are those of a graph (`0` or `1`, symmetric, `0` on the diagonal) determines the
instance (`localRecord_inj`): the order comes first, the vertex colours follow in label order,
and the edges are listed as sorted pairs of labels. The components of the graph induced on the
remaining vertices lie inside the remaining vertices, so the admissible outputs read the colours
of the input only on remaining vertices (`IsOutput.congr_input`).
-/

namespace GraphLinear.Residual

open Finset

variable {n : ℕ}

/-! ### Records -/

/-- The edges of a labelled local instance as sorted pairs of labels, in the order used by its
record. -/
def localEdges {k : ℕ} (Y : Coloured k) : List (List ℕ) :=
  (List.finRange k).flatMap fun a =>
    (List.finRange k).filterMap fun b => if a < b ∧ Y.pc a b = 1 then some [a.val, b.val] else none

theorem localRecord_eq {k : ℕ} (Y : Coloured k) :
    localRecord Y = k :: (localEdges Y).length :: (List.ofFn Y.vc ++ (localEdges Y).flatten) :=
  rfl

theorem mem_localEdges {k : ℕ} (Y : Coloured k) (l : List ℕ) :
    l ∈ localEdges Y ↔ ∃ a b : Fin k, a < b ∧ Y.pc a b = 1 ∧ [a.val, b.val] = l := by
  simp only [localEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨a, b, ⟨hab, h⟩, rfl⟩
    exact ⟨a, b, hab, h, rfl⟩
  · rintro ⟨a, b, hab, h, rfl⟩
    exact ⟨a, b, ⟨hab, h⟩, rfl⟩

theorem pc_eq_one_iff_mem_localEdges {k : ℕ} (Y : Coloured k) {a b : Fin k} (hab : a < b) :
    Y.pc a b = 1 ↔ [a.val, b.val] ∈ localEdges Y := by
  rw [mem_localEdges]
  constructor
  · intro h
    exact ⟨a, b, hab, h, rfl⟩
  · rintro ⟨a', b', -, h, he⟩
    simp only [List.cons.injEq, and_true] at he
    rw [← Fin.ext he.1, ← Fin.ext he.2]
    exact h

theorem map_length_localEdges {k : ℕ} (Y : Coloured k) :
    (localEdges Y).map List.length = List.replicate (localEdges Y).length 2 := by
  rw [List.eq_replicate_iff, List.length_map]
  refine ⟨rfl, fun m hm => ?_⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hm
  obtain ⟨a, b, -, -, rfl⟩ := (mem_localEdges Y l).1 hl
  rfl

/-- Records of graph-like labelled instances determine them. -/
theorem localRecord_inj {k k' : ℕ} (Y : Coloured k) (Y' : Coloured k')
    (hY : ∀ a b, Y.pc a b ≤ 1 ∧ Y.pc a b = Y.pc b a ∧ Y.pc a a = 0)
    (hY' : ∀ a b, Y'.pc a b ≤ 1 ∧ Y'.pc a b = Y'.pc b a ∧ Y'.pc a a = 0) :
    localRecord Y = localRecord Y' ↔ ∃ h : k = k', h ▸ Y = Y' := by
  constructor
  · intro h
    rw [localRecord_eq, localRecord_eq] at h
    obtain ⟨rfl, hlen, happ⟩ : k = k' ∧ _ ∧ _ := by simpa only [List.cons.injEq] using h
    refine ⟨rfl, ?_⟩
    obtain ⟨hvc, hfl⟩ := List.append_inj happ (by simp)
    have hE : localEdges Y = localEdges Y' :=
      List.eq_iff_flatten_eq.2 ⟨hfl, by rw [map_length_localEdges, map_length_localEdges, hlen]⟩
    have hlt : ∀ a b : Fin k, a < b → Y.pc a b = Y'.pc a b := by
      intro a b hab
      have h1 := pc_eq_one_iff_mem_localEdges Y hab
      have h2 := pc_eq_one_iff_mem_localEdges Y' hab
      rw [hE, ← h2] at h1
      have := (hY a b).1
      have := (hY' a b).1
      omega
    ext a
    · exact congrFun (List.ofFn_injective hvc) a
    · rename_i b
      rcases lt_trichotomy a b with hab | rfl | hab
      · exact hlt a b hab
      · rw [(hY a a).2.2, (hY' a a).2.2]
      · rw [(hY a b).2.1, (hY' a b).2.1]
        exact hlt b a hab
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The pair colours of a labelled local instance are those of a graph. -/
theorem localInstance_pc_spec (G : Graph n) [DecidableRel G.Adj] (I : Input n) {k : ℕ}
    (ι : Fin k → Fin n) (ρ : Equiv.Perm (Fin k)) (a b : Fin k) :
    (ρ • localInstance G I ι).pc a b ≤ 1 ∧
      (ρ • localInstance G I ι).pc a b = (ρ • localInstance G I ι).pc b a ∧
      (ρ • localInstance G I ι).pc a a = 0 := by
  simp only [Coloured.smul_pc, localInstance]
  refine ⟨by split_ifs <;> omega, if_congr (G.adj_comm _ _) rfl rfl, by simp⟩

/-! ### Remaining vertices and components -/

theorem mem_rest_iff (I : Input n) (v : Fin n) : v ∈ rest I ↔ v ∉ I.names := by
  simp [rest]

theorem restGraph_adj (G : Graph n) (I : Input n) (a b : Fin n) :
    (restGraph G I).Adj a b ↔ G.Adj a b ∧ a ∉ I.names ∧ b ∉ I.names := by
  rw [restGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
  · intro h
    exact ⟨h.1.ne, Or.inl h⟩

theorem mem_rest_of_reachable {G : Graph n} {I : Input n} {w v : Fin n} (hw : w ∈ rest I)
    (h : (restGraph G I).Reachable w v) : v ∈ rest I := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hw
  | cons hadj _ ih => exact ih ((mem_rest_iff _ _).2 ((restGraph_adj G I _ _).1 hadj).2.2)

theorem mem_compOf_iff (G : Graph n) (I : Input n) (v w : Fin n) :
    w ∈ compOf G I v ↔ (restGraph G I).Reachable v w := by
  simp [compOf]

/-- The components lie inside the remaining vertices. -/
theorem mem_rest_of_mem_components {G : Graph n} {I : Input n} {T : Finset (Fin n)}
    (hT : T ∈ components G I) {v : Fin n} (hv : v ∈ T) : v ∈ rest I := by
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hT
  exact mem_rest_of_reachable hw ((mem_compOf_iff G I w v).1 hv)

/-! ### The inputs read by the completion -/

section Congr

variable {I I' : Input n}

theorem rest_congr (hn : I.names = I'.names) : rest I = rest I' := by
  simp [rest, hn]

theorem restGraph_congr (G : Graph n) (hn : I.names = I'.names) :
    restGraph G I = restGraph G I' := by
  simp [restGraph, hn]

theorem components_congr (G : Graph n) (hn : I.names = I'.names) :
    components G I = components G I' := by
  have h : compOf G I = compOf G I' := by
    funext v
    ext w
    rw [mem_compOf_iff, mem_compOf_iff, restGraph_congr G hn]
  rw [components, components, h, rest_congr hn]

theorem sigRank_congr (G : Graph n) [DecidableRel G.Adj] (hn : I.names = I'.names)
    (hc : ∀ v ∈ rest I, I.col v = I'.col v) {v : Fin n} (hv : v ∈ rest I) :
    sigRank G I v = sigRank G I' v := by
  have hpos : ∀ w, namedPositions G I w = namedPositions G I' w := by
    intro w
    simp only [namedPositions, hn]
  have hsig : ∀ w ∈ rest I, sig G I w = sig G I' w := by
    intro w hw
    rw [sig, sig, hpos, hc w hw]
  rw [sigRank, sigRank, image_congr hsig, rest_congr hn, hsig v hv]

theorem IsOutput.of_congr_input {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    {G : Graph n} [DecidableRel G.Adj] (hn : I.names = I'.names)
    (hc : ∀ v ∈ rest I, I.col v = I'.col v) {π : Equiv.Perm (Fin n)} (h : IsOutput lc G I π) :
    IsOutput lc G I' π := by
  obtain ⟨ps, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hrest : ∀ p ∈ ps, ∀ a, p.enum a ∈ rest I := fun p hp a =>
    mem_rest_of_mem_components ((h3 _).2 (List.mem_map_of_mem hp))
      (mem_image_of_mem _ (mem_univ a))
  have hloc : ∀ p ∈ ps, localInstance G I p.enum = localInstance G I' p.enum := by
    intro p hp
    ext a
    · exact sigRank_congr G hn hc (hrest p hp a)
    · rfl
  refine ⟨ps, h1, h2, fun T => by rw [← components_congr G hn]; exact h3 T,
    fun p hp => by rw [← hloc p hp]; exact h4 p hp, ?_, by rw [← hn]; exact h6,
    by rw [← hn]; exact h7⟩
  convert h5 using 1
  refine List.map_congr_left fun p hp => ?_
  rw [Piece.record, Piece.record, hloc p hp]

/-- The output reads the colours only on the remaining vertices. -/
theorem IsOutput.congr_input {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    {G : Graph n} [DecidableRel G.Adj] {I I' : Input n} (hn : I.names = I'.names)
    (hc : ∀ v ∈ rest I, I.col v = I'.col v) {π : Equiv.Perm (Fin n)} :
    IsOutput lc G I π ↔ IsOutput lc G I' π :=
  ⟨IsOutput.of_congr_input hn hc, IsOutput.of_congr_input hn.symm fun v hv =>
    (hc v (by rwa [rest_congr hn])).symm⟩

end Congr

end GraphLinear.Residual
