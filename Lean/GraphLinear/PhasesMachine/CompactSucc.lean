import GraphLinear.PhasesMachine.Compact

/-!
# The compact instance of the next phase

components def::phases, steps 2 and 3, on the compressed instance. A matrix `M'` on `Fin u` that
is read through an embedding `e` onto the active set `S` (`M' a b = M (e a) (e b)`) has the
components of `M` inside `S`, carried by `e` (`map_compAt`, `comps_map`): reachability in the
off-diagonal graph is carried in both directions along `e`. So the compact removed set read
through the enumeration of the active set is the removed set `R_i` of the phase (`map_remC`) and
the compact histogram is `Phases.histAt` (`hist_cutC`). The survivors, read through the same
enumeration, are the next active set (`map_survC`); the enumeration of the next active set is
the composition of the two increasing enumerations (`embC_succ`), which gives the compact
matrix, the compact colours and the active set as words of the next phase (`matC_succ`,
`colC_succ`, `origL_succ`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Components Phases
open scoped Classical

variable {n : ℕ}

namespace CompactSucc

variable {u : ℕ} (e : Fin u ↪ Fin n) {M' : Mat u} {M : Mat n} {S : Finset (Fin n)}

theorem mem_of_map (hS : univ.map e = S) (a : Fin u) : e a ∈ S :=
  hS ▸ mem_map_of_mem e (mem_univ a)

theorem exists_of_mem (hS : univ.map e = S) {x : Fin n} (hx : x ∈ S) : ∃ a, e a = x := by
  rw [← hS, mem_map] at hx
  obtain ⟨a, -, ha⟩ := hx
  exact ⟨a, ha⟩

/-- The embedding is a homomorphism from the off-diagonal graph of `M'` to the off-diagonal graph
of `M` induced on `S`. -/
def hom (hS : univ.map e = S) (hM : ∀ a b, M' a b = M (e a) (e b)) :
    inducedOn (offDiag M') univ →g inducedOn (offDiag M) S where
  toFun := e
  map_rel' := by
    intro a b h
    rw [inducedOn_adj, offDiag_adj] at h ⊢
    refine ⟨⟨e.injective.ne h.1.1, ?_⟩, mem_of_map e hS a, mem_of_map e hS b⟩
    rw [← hM, ← hM]
    exact h.1.2

/-- A walk inside `S` from the image of `a` ends at the image of a point reachable from `a`. -/
theorem exists_reachable_of_walk (hS : univ.map e = S) (hM : ∀ a b, M' a b = M (e a) (e b)) :
    ∀ {x y : Fin n} (_ : (inducedOn (offDiag M) S).Walk x y) (a : Fin u), e a = x →
      ∃ b, e b = y ∧ (inducedOn (offDiag M') univ).Reachable a b := by
  intro x y q
  induction q with
  | nil => exact fun a ha => ⟨a, ha, SimpleGraph.Reachable.refl a⟩
  | @cons x z y h q ih =>
    intro a ha
    rw [inducedOn_adj, offDiag_adj] at h
    obtain ⟨c, hc⟩ := exists_of_mem e hS h.2.2
    obtain ⟨b, hb, hr⟩ := ih c hc
    have hadj : (inducedOn (offDiag M') univ).Adj a c := by
      rw [inducedOn_adj, offDiag_adj, hM, hM, ha, hc]
      exact ⟨⟨fun hac => h.1.1 (by rw [← ha, ← hc, hac]), h.1.2⟩, mem_univ a, mem_univ c⟩
    exact ⟨b, hb, hadj.reachable.trans hr⟩

/-- The component of a point of `Fin u`, carried by `e`, is the component of its image inside
`S`. -/
theorem map_compAt (hS : univ.map e = S) (hM : ∀ a b, M' a b = M (e a) (e b)) (a : Fin u) :
    (compAt (offDiag M') univ a).map e = compAt (offDiag M) S (e a) := by
  ext x
  rw [mem_map, mem_compAt_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (mem_compAt_iff.1 hb).map (hom e hS hM)
  · rintro ⟨q⟩
    obtain ⟨b, hb, hr⟩ := exists_reachable_of_walk e hS hM q a rfl
    exact ⟨b, mem_compAt_iff.2 hr, hb⟩

/-- The components inside `S` are the components of `M'`, carried by `e`. -/
theorem comps_map (hS : univ.map e = S) (hM : ∀ a b, M' a b = M (e a) (e b)) :
    comps (offDiag M) S =
      (comps (offDiag M') univ).map ⟨Finset.map e, Finset.map_injective e⟩ := by
  ext T
  rw [comps, comps, mem_image, mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := exists_of_mem e hS hx
    exact ⟨compAt (offDiag M') univ a, mem_image_of_mem _ (mem_univ a), map_compAt e hS hM a⟩
  · rintro ⟨T', hT', rfl⟩
    obtain ⟨a, -, rfl⟩ := mem_image.1 hT'
    exact ⟨e a, mem_of_map e hS a, (map_compAt e hS hM a).symm⟩

/-- The component order histogram inside `S` is the histogram of `M'`. -/
theorem hist_map (hS : univ.map e = S) (hM : ∀ a b, M' a b = M (e a) (e b)) :
    Pieces.hist M S = Pieces.hist M' univ := by
  rw [Pieces.hist, Pieces.hist, comps_map e hS hM, Finset.map_val, Multiset.map_map]
  congr 1
  funext T
  exact card_map e

/-- The selection of the components by their orders, carried by `e`. -/
theorem small_map (hS : univ.map e = S) (hM : ∀ a b, M' a b = M (e a) (e b)) (m : ℕ) :
    (Pieces.small M' univ m).map e = Pieces.small M S m := by
  ext x
  simp only [Pieces.small, mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨mem_of_map e hS a, ?_⟩
    rw [← map_compAt e hS hM, card_map]
    exact ha
  · rintro ⟨hx, hc⟩
    obtain ⟨a, rfl⟩ := exists_of_mem e hS hx
    refine ⟨a, ?_, rfl⟩
    rw [← card_map e, map_compAt e hS hM]
    exact hc

end CompactSucc

open CompactSucc

/-- The enumeration of the active set maps `Fin u_i` onto `S_i`. -/
theorem map_univ_embC (A : Mat n) (s₀ : State n) (i : ℕ) :
    univ.map (embC A s₀ i).toEmbedding = actAt A s₀ i := by
  rw [map_eq_image, ← actC_eq]
  exact image_orderEmbOfFin_univ _ _

/-- **Link**: the compact removed set, read through the enumeration of the active set, is the
removed set `R_i` of the phase. -/
theorem map_remC (A : Mat n) (s₀ : State n) (i : ℕ) :
    (remC A s₀ i).map (embC A s₀ i).toEmbedding = removedAt A s₀ i :=
  small_map _ (map_univ_embC A s₀ i) (cutC_apply A s₀ i) _

/-- **Link**: the histogram of the compact cut matrix is the histogram of `E_i` on `S_i`. -/
theorem hist_cutC (A : Mat n) (s₀ : State n) (i : ℕ) :
    Pieces.hist (cutC A s₀ i) univ = histAt A s₀ i :=
  (hist_map _ (map_univ_embC A s₀ i) (cutC_apply A s₀ i)).symm

/-- The survivors, read through the enumeration of the active set, are the next active set. -/
theorem map_survC (A : Mat n) (s₀ : State n) (i : ℕ) :
    (survC A s₀ i).map (embC A s₀ i).toEmbedding = actC A s₀ (i + 1) := by
  rw [survC, map_sdiff, map_univ_embC, map_remC, actC_eq, actAt_succ]

/-- **Link**: the survivors number `u_{i+1}`. -/
theorem card_survC (A : Mat n) (s₀ : State n) (i : ℕ) :
    #(survC A s₀ i) = uC A s₀ (i + 1) := by
  rw [← card_map (embC A s₀ i).toEmbedding, map_survC]
  rfl

/-- The enumeration of the next active set is the enumeration of the survivors followed by the
enumeration of the active set. -/
theorem embC_succ (A : Mat n) (s₀ : State n) (i : ℕ) (b : Fin (uC A s₀ (i + 1))) :
    embC A s₀ (i + 1) b =
      embC A s₀ i ((survC A s₀ i).orderEmbOfFin (card_survC A s₀ i) b) := by
  have h := orderEmbOfFin_unique (card_actC A s₀ (i + 1))
    (f := fun b => embC A s₀ i ((survC A s₀ i).orderEmbOfFin (card_survC A s₀ i) b))
    (fun b => by
      rw [← map_survC]
      exact mem_map_of_mem _ (orderEmbOfFin_mem _ _ b))
    ((embC A s₀ i).strictMono.comp ((survC A s₀ i).orderEmbOfFin _).strictMono)
  exact (congrFun h b).symm

/-- **Link**: the compact matrix of the next phase is the compact matrix restricted to the
survivors. -/
theorem matC_succ (A : Mat n) (s₀ : State n) (i : ℕ) :
    matC A s₀ (i + 1) = compressMat (matC A s₀ i) (survC A s₀ i) (card_survC A s₀ i) := by
  funext a b
  show A (embC A s₀ (i + 1) a) (embC A s₀ (i + 1) b) =
    A (embC A s₀ i ((survC A s₀ i).orderEmbOfFin (card_survC A s₀ i) a))
      (embC A s₀ i ((survC A s₀ i).orderEmbOfFin (card_survC A s₀ i) b))
  rw [embC_succ, embC_succ]

/-- The compact last colours are the last colours of the run with compressed colours. -/
theorem lastC_eq (A : Mat n) (s₀ : State n) (i : ℕ) (x : Fin (uC A s₀ i)) :
    lastC A s₀ i x = lastCol A (stateAtC A s₀ i) (2 ^ i) (embC A s₀ i x) :=
  roundsOn_compress A (actC A s₀ i) (card_actC A s₀ i) (stateAtC A s₀ i).col (5 * 2 ^ i + 1) x

/-- **Link**: the compact colours of the next phase are the dense ranks of the compact last
colours among the survivors. -/
theorem colC_succ (A : Mat n) (s₀ : State n) (i : ℕ) (b : Fin (uC A s₀ (i + 1))) :
    colC A s₀ (i + 1) b = Rank.rankIn ((survC A s₀ i).image (lastC A s₀ i))
      (lastC A s₀ i ((survC A s₀ i).orderEmbOfFin (card_survC A s₀ i) b)) := by
  have himg : (survC A s₀ i).image (lastC A s₀ i) =
      (actC A s₀ (i + 1)).image (lastCol A (stateAtC A s₀ i) (2 ^ i)) := by
    rw [← map_survC, map_eq_image, image_image]
    congr 1
    funext x
    exact lastC_eq A s₀ i x
  show Rank.rankIn (((stateAtC A s₀ i).act \ removed A (stateAtC A s₀ i) (2 ^ i)).image
      (lastCol A (stateAtC A s₀ i) (2 ^ i))) (lastCol A (stateAtC A s₀ i) (2 ^ i)
        (embC A s₀ (i + 1) b)) = _
  rw [himg, lastC_eq, embC_succ]
  rfl

/-- The increasing enumeration of a set of `Fin u`, as a list, is the filter of `finRange u`. -/
theorem ofFn_orderEmbOfFin {u k : ℕ} (K : Finset (Fin u)) (h : #K = k) :
    List.ofFn (K.orderEmbOfFin h) = (List.finRange u).filter (· ∈ K) := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ ?_ fun a => ?_
  · exact List.pairwise_ofFn.2 fun _ _ hij => (K.orderEmbOfFin h).strictMono hij
  · exact (List.sortedLT_finRange u).pairwise.filter _
  · rw [List.mem_ofFn, ← Set.mem_range, range_orderEmbOfFin]
    simp

/-- **Link**: the active set of the next phase as words is the active set as words, filtered by
the survivors. -/
theorem origL_succ (A : Mat n) (s₀ : State n) (i : ℕ) :
    origL A s₀ (i + 1) = ((List.finRange (uC A s₀ i)).filter (· ∈ survC A s₀ i)).map
      fun a => (embC A s₀ i a).val := by
  rw [← ofFn_orderEmbOfFin (survC A s₀ i) (card_survC A s₀ i), List.map_ofFn, origL]
  congr 1
  funext b
  rw [Function.comp_apply, embC_succ]

end GraphLinear.PhasesMachine
