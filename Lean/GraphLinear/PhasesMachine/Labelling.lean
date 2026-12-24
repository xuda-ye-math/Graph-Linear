import GraphLinear.PhasesMachine.TransportOrder

/-!
# The labelling after a phase and after the last phase

components def::phases on the machine: the placement of phase `i` writes the positions of an
output of the dense completion on the local instance at the vertices of the removed set, shifted
by the running offset; the earlier entries and the names stay, so the labelling satisfies
`OutAt` for the next phase (`outAt_succ`). After the last phase every unnamed vertex has been
removed, and the labelling is an admissible output of the second procedure (`out_final`).
Together with the facts on the local instance they make up `RecordLinks` (`recordLinks`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Phases Scales Input
open scoped Classical

variable {n : ℕ}

/-- The positions of the phases after the names make up a numbering (the core of
`out_final`, for a coloured matrix whose first active set is the set of unnamed vertices). -/
theorem Labelling.exists_perm {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (hlc : ∀ k (Y : Coloured k), ∃ ρ, lc k Y ρ) {A : Mat n} {s : State n}
    {I : Residual.Input n} (hI : I.names.Nodup) (hact : s.act = Residual.rest I)
    {g : Fin n → ℕ} (hnames : ∀ k (hk : k < I.names.length), g I.names[k] = k)
    (hph : ∀ i < b n, ∃ ρ : Fin n → ℕ, Pieces.IsOrder lc (cutAt A s i) (lastAt A s i)
      (removedAt A s i) ρ ∧
      ∀ v ∈ removedAt A s i, g v = I.names.length + #(s.act \ actAt A s i) + ρ v) :
    ∃ π : Equiv.Perm (Fin n), (∀ i (hi : i < I.names.length), (π I.names[i] : ℕ) = i) ∧
      Phases.IsOrder lc A s I.names.length π ∧ ∀ v, (π v : ℕ) = g v := by
  choose ρ hρ hgv using hph
  have hin : ∀ v ∈ Residual.rest I, ∃ i, ∃ hi : i < b n, v ∈ removedAt A s i := by
    intro v hv
    have hv' : v ∈ s.act := hact ▸ hv
    rw [← biUnion_removedAt A s, mem_biUnion] at hv'
    obtain ⟨i, hi, hvi⟩ := hv'
    exact ⟨i, mem_range.1 hi, hvi⟩
  have hlt : ∀ i (hi : i < b n), ∀ v ∈ removedAt A s i, ρ i hi v < #(removedAt A s i) := by
    intro i hi v hv
    have hm : ρ i hi v ∈ (removedAt A s i).image (ρ i hi) := mem_image_of_mem _ hv
    rw [(hρ i hi).image_eq, mem_range] at hm
    exact hm
  have hoff_mono : ∀ i j, i ≤ j → #(s.act \ actAt A s i) ≤ #(s.act \ actAt A s j) :=
    fun i j hij => card_le_card (sdiff_subset_sdiff (Subset.refl _) (actAt_antitone A s hij))
  have hoff_le : ∀ i, #(s.act \ actAt A s i) ≤ #(Residual.rest I) :=
    fun i => hact ▸ card_le_card sdiff_subset
  obtain ⟨p, hp⟩ : ∃ p : Fin n → ℕ, ∀ v, p v = g v - I.names.length := ⟨_, fun _ => rfl⟩
  have hinj : Set.InjOn p (Residual.rest I : Set (Fin n)) := by
    intro v hv w hw hvw
    rw [hp, hp] at hvw
    obtain ⟨i, hi, hvi⟩ := hin v hv
    obtain ⟨j, hj, hwj⟩ := hin w hw
    have e1 := hgv i hi v hvi
    have l1 := hlt i hi v hvi
    have s1 := card_sdiff_actAt_succ A s i
    have s2 := card_sdiff_actAt_succ A s j
    rcases lt_trichotomy i j with hij | rfl | hij
    · have e2 := hgv j hj w hwj
      have := hoff_mono (i + 1) j hij
      omega
    · have e2 := hgv i hi w hwj
      exact (hρ i hi).injOn hvi hwj (by omega)
    · have e2 := hgv j hj w hwj
      have l2 := hlt j hj w hwj
      have := hoff_mono (j + 1) i hij
      omega
  have hplt : ∀ v ∈ Residual.rest I, p v < #(Residual.rest I) := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := hin v hv
    have e1 := hgv i hi v hvi
    have l1 := hlt i hi v hvi
    have s1 := card_sdiff_actAt_succ A s i
    have := hoff_le (i + 1)
    rw [hp]
    omega
  obtain ⟨π, h1, h2⟩ := exists_perm_of_positions hI hinj hplt
  have hπg : ∀ v, (π v : ℕ) = g v := by
    intro v
    by_cases hv : v ∈ I.names
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
      rw [h1 k hk, hnames k hk]
    · have hv' := (Residual.mem_rest_iff I v).2 hv
      obtain ⟨i, hi, hvi⟩ := hin v hv'
      have e1 := hgv i hi v hvi
      rw [h2 v hv', hp]
      omega
  refine ⟨π, h1, fun i => ?_, hπg⟩
  by_cases hi : i < b n
  · exact ⟨ρ i hi, hρ i hi, fun v hv => by rw [hπg, hgv i hi v hv]⟩
  · obtain ⟨ρ₀, hρ₀⟩ := Pieces.exists_isOrder hlc (cutAt A s i) (lastAt A s i)
      (removedAt A s i)
    refine ⟨ρ₀, hρ₀, fun v hv => absurd hv ?_⟩
    rw [removedAt_eq_empty A s (not_lt.1 hi)]
    exact notMem_empty v

/-- **The labelling after the last phase is an admissible output of the second procedure**:
every unnamed vertex is removed in exactly one phase `i < b n`, where it sits at
`|names| + |V \ S_i| + ρ_i v`; these positions are injective with values below `|V|`
(`Phases.exists_perm_of_positions`), and the phases from `b n` on remove nothing. -/
theorem out_final {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (hlc : ∀ k (Y : Coloured k), ∃ ρ, lc k Y ρ) {X : Graph n} {I : Residual.Input n}
    (hI : I.names.Nodup) {g : Fin n → ℕ} (h : OutAt lc X I (b n) g) :
    ∃ π : Equiv.Perm (Fin n), Phases.IsOutput lc X I π ∧ permWords π = List.ofFn g := by
  obtain ⟨π, h1, h2, h3⟩ := Labelling.exists_perm hlc hI rfl h.1 h.2
  refine ⟨π, ⟨h1, h2⟩, ?_⟩
  rw [permWords]
  congr 1
  funext v
  exact h3 v

/-- **The labelling after the placement of phase `i`**: if the array held `g` with
`OutAt … i g`, and the local run wrote `|names| + |V \ S_i| + π b` at the vertex `embR b` of
every removed point `b` (the other cells unchanged), for an output `π` of the dense completion
on the local instance, then the array holds some `g'` with `OutAt … (i + 1) g'`: the names and
the vertices removed earlier lie outside `R_i`, and `π` is an admissible order of records
lem::pieces on `(E_i, q_i, R_i)` along `embR` (`isOrder_of_isOutputR`,
`isOrder_transport`). -/
theorem outAt_succ (hK : CompactLinks) {C : Relations.GraphCanonizer} {X : Graph n}
    {I : Residual.Input n} {i : ℕ} {g : Fin n → ℕ} {L : List ℕ}
    (hg : OutAt (fun _ Y ρ => ρ = Relations.localCanon C Y) X I i g)
    (π : Equiv.Perm (Fin (rC (matOf X I) (stateOf X I) i)))
    (hπ : Residual.IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y)
      (graphR (matOf X I) (stateOf X I) i) (inputR (matOf X I) (stateOf X I) i) π)
    (hlen : L.length = n)
    (hw : ∀ b, L[(embR (matOf X I) (stateOf X I) i b).val]? =
      some (I.names.length + #((stateOf X I).act \ actAt (matOf X I) (stateOf X I) i) +
        (π b : ℕ)))
    (hk : ∀ x : Fin n, (∀ b, x ≠ embR (matOf X I) (stateOf X I) i b) →
      L[x.val]? = some (g x)) :
    ∃ g', L = List.ofFn g' ∧
      OutAt (fun _ Y ρ => ρ = Relations.localCanon C Y) X I (i + 1) g' := by
  set A := matOf X I
  set s := stateOf X I
  have hx : ∀ x : Fin n, x.val < L.length := fun x => by rw [hlen]; exact x.isLt
  set g' : Fin n → ℕ := fun x => L[x.val]'(hx x) with hg'
  have hget : ∀ (x : Fin n) (y : ℕ), L[x.val]? = some y → g' x = y := by
    intro x y hxy
    rw [List.getElem?_eq_getElem (hx x)] at hxy
    exact Option.some.inj hxy
  have hmemR : ∀ b, embR A s i b ∈ removedAt A s i := by
    intro b
    rw [← Transport.map_embRE hK]
    exact mem_map_of_mem _ (mem_univ b)
  have hsurj : ∀ v ∈ removedAt A s i, ∃ b, v = embR A s i b := by
    intro v hv
    rw [← Transport.map_embRE hK, mem_map] at hv
    obtain ⟨b, -, rfl⟩ := hv
    exact ⟨b, rfl⟩
  have hout : ∀ x, x ∉ removedAt A s i → g' x = g x :=
    fun x hxR => hget x (g x) (hk x fun b hb => hxR (hb ▸ hmemR b))
  refine ⟨g', List.ext_getElem (by simp [hlen]) fun k h1 h2 => by simp [hg'], ?_, ?_⟩
  · intro k hk'
    have hnr : I.names[k] ∉ removedAt A s i := fun hr =>
      (Residual.mem_rest_iff I _).1 (actAt_subset A s i (removedAt_subset A s i hr))
        (List.getElem_mem hk')
    rw [hout _ hnr]
    exact hg.1 k hk'
  · intro i' hi'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | heq
    · obtain ⟨ρ, hρ, hv⟩ := hg.2 i' hlt
      refine ⟨ρ, hρ, fun v hv' => ?_⟩
      have hnr : v ∉ removedAt A s i := fun hr =>
        Finset.disjoint_left.1 (disjoint_removedAt A s hlt) hv' hr
      rw [hout v hnr]
      exact hv v hv'
    · rw [heq]
      obtain ⟨ρ', hρ', hρe⟩ := isOrder_transport hK A s i (isOrder_of_isOutputR A s i hπ)
      refine ⟨ρ', hρ', fun v hv' => ?_⟩
      obtain ⟨b, rfl⟩ := hsurj v hv'
      rw [hget _ _ (hw b), hρe b]

/-- The facts about the records. -/
theorem recordLinks : RecordLinks :=
  ⟨fun hK {_} fc A s₀ i => componentCost_R hK fc A s₀ i, edgeCount_graphR_le, out_final,
    fun hK {_} => outAt_succ hK⟩

end GraphLinear.PhasesMachine
