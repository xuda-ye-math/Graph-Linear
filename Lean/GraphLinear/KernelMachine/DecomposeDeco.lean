import GraphLinear.Kernel.Deco
import GraphLinear.KernelMachine.Functional
import GraphLinear.Routines.PeelAttach

/-!
# The decomposition on the machine: the decoration forest from the attachments

After peeling to the `2`-core with attachments, the chain of attachments from an exterior
vertex reaches the core exactly when the vertex hangs from the core, and `hangs` with fuel `n`
decides this (`hangs_iff`): attachments point to vertices removed later or to the core. The
parent of a hanging vertex in the decoration forest is its attachment (`decoForest_parent_eq`),
by induction on the distance to the core; so the table of the decoration parents is computed
from the attachments by `dparOf` (`dpar_eq`).
-/

namespace GraphLinear.KernelMachine

open Finset Decomp Kernel Routines Routines.Peel

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ} {d : List ℕ}
  {par : ℕ → ℕ}

namespace Decompose

/-- The removal list has at most `n` entries. -/
theorem length_le_of_isMaxPeel {k : ℕ} (hd : IsMaxPeel n R k d) : d.length ≤ n := by
  have hsub : d.toFinset ⊆ range n := fun x hx => mem_range.2 (hd.lt x (List.mem_toFinset.1 hx))
  have := card_le_card hsub
  rwa [List.toFinset_card_of_nodup hd.nodup, card_range] at this

variable (hG : IsRowsOf G R) (hd : IsMaxPeel n R 2 d) (hp : ParOK R d par)
include hG hd hp

omit hd in
/-- A chain of attachments accepted by `hangs` leads to the core. -/
theorem reaches_of_hangs :
    ∀ (f : ℕ) (v : Fin n), hangs par (ext0 (coreDeg G)) f v.val = true →
      ∃ c ∈ core G, Relation.ReflTransGen (Parent par) v c
  | 0, v, h => by
    simp only [hangs, ext0_val, decide_eq_true_eq] at h
    exact ⟨v, mem_core_of_coreDeg_ne_zero G h, Relation.ReflTransGen.refl⟩
  | f + 1, v, h => by
    simp only [hangs, ext0_val, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h0, h⟩
    · exact ⟨v, mem_core_of_coreDeg_ne_zero G h, Relation.ReflTransGen.refl⟩
    · obtain ⟨u, hu⟩ := exists_parent hG hp h0
      have hu' : par v.val - 1 = u.val := by rw [hu]; rfl
      rw [hu'] at h
      obtain ⟨c, hc, hr⟩ := reaches_of_hangs f u h
      exact ⟨c, hc, Relation.ReflTransGen.head hu hr⟩

/-- A chain of attachments that leads to the core is accepted by `hangs` with enough fuel. -/
theorem hangs_of_reaches {v c : Fin n} (hc : c ∈ core G)
    (h : Relation.ReflTransGen (Parent par) v c) :
    ∀ f, d.length - d.idxOf v.val ≤ f → hangs par (ext0 (coreDeg G)) f v.val = true := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have hcd : ext0 (coreDeg G) c.val ≠ 0 := by
      have := two_le_coreDeg G hc
      rw [ext0_val]; omega
    intro f _
    cases f <;> simp [hangs, hcd]
  | @head v' u hvu _ ih =>
    intro f hf
    obtain ⟨-, -, hlt⟩ := hvu.spec hG hd hp
    have hle : d.idxOf u.val ≤ d.length := List.idxOf_le_length
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hpu : par v'.val - 1 = u.val := by rw [hvu]; rfl
    have := ih f (by omega)
    simp [hangs, hpu, this, show par v'.val ≠ 0 by rw [hvu]; omega]

/-- **`hangs` with fuel `n` decides whether the chain of attachments reaches the core.** -/
theorem hangs_iff (v : Fin n) :
    hangs par (ext0 (coreDeg G)) n v.val = true ↔
      ∃ c ∈ core G, Relation.ReflTransGen (Parent par) v c := by
  refine ⟨reaches_of_hangs hG hp n v, fun ⟨c, hc, hr⟩ => ?_⟩
  exact hangs_of_reaches hG hd hp hc hr n (by have := length_le_of_isMaxPeel hd; omega)

/-- **The parent of a hanging vertex in the decoration forest is its attachment.** -/
theorem decoForest_parent_eq :
    ∀ (v : Fin n), v ∉ core G → (∃ c ∈ core G, Relation.ReflTransGen (Parent par) v c) →
      ∀ u, Parent par v u → (decoForest G).parent v = some u := by
  intro v
  induction hD : Forest.setDist (decoGraph G) (core G) v using Nat.strong_induction_on
    generalizing v with
  | _ D ih =>
    intro hv ⟨c, hc, hr⟩ u hvu
    have hatt : IsAttachedAt G v c := by
      rcases (reaches_iff hG hd hp hc).1 hr with rfl | h
      · exact absurd hc hv
      · exact h
    have hnr : v ∉ (decoForest G).roots := by
      rw [decoForest_roots, mem_union, not_or, mem_freePart]
      exact ⟨hv, fun hf => hf.2 c hatt⟩
    rw [Forest.RForest.mem_roots] at hnr
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hnr
    obtain ⟨-, hadj, hlt⟩ := (decoForest_parent_eq_some_iff G v w).1 hw
    rcases (decoGraph_adj_iff hG hd hp).1 hadj with h | h
    · have e : w.val + 1 = u.val + 1 :=
        (show par v.val = w.val + 1 from h).symm.trans hvu
      have : w = u := Fin.ext (by omega)
      rw [hw, this]
    · exfalso
      have hwc : w ∉ core G := fun hwc => by
        have := par_eq_zero_of_mem_core hG hd hp hwc
        rw [Parent] at h
        omega
      have hw' := ih _ (hD ▸ hlt) w rfl hwc ⟨c, hc, Relation.ReflTransGen.head h hr⟩ v h
      obtain ⟨-, -, hlt'⟩ := (decoForest_parent_eq_some_iff G w v).1 hw'
      omega

end Decompose

open Decompose

variable (G) in
/-- **The attachments of the peeling give the decoration forest.** -/
theorem dpar_eq {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) {d : List ℕ} {par : ℕ → ℕ}
    (hd : Peel.IsMaxPeel n R 2 d) (hp : Peel.ParOK R d par) (v : Fin n) :
    dpar G v = dparOf par (ext0 (coreDeg G)) n v := by
  rw [dpar, dparOf, ext0_val]
  by_cases hv : v ∈ core G
  · have hroot : (decoForest G).parent v = none := by
      rw [← Forest.RForest.mem_roots, decoForest_roots]
      exact mem_union_left _ hv
    have := two_le_coreDeg G hv
    rw [hroot]
    simp only [Option.elim_none]
    split_ifs with hc
    · omega
    · rfl
  · have hz := coreDeg_eq_zero G hv
    by_cases hh : ∃ c ∈ core G, Relation.ReflTransGen (Parent par) v c
    · obtain ⟨c, hc, hr⟩ := hh
      have hne : v ≠ c := fun e => hv (e ▸ hc)
      obtain ⟨u, hvu, -⟩ := (Relation.ReflTransGen.cases_head hr).resolve_left hne
      rw [decoForest_parent_eq hG hd hp v hv ⟨c, hc, hr⟩ u hvu]
      split_ifs with hcond
      · exact hvu.symm
      · exact absurd ⟨hz, (hangs_iff hG hd hp v).2 ⟨c, hc, hr⟩⟩ hcond
    · have hf : IsFreeVertex G v := by
        refine ⟨hv, fun c hatt => hh ⟨c, hatt.2.1, ?_⟩⟩
        exact (reaches_iff hG hd hp hatt.2.1).2 (Or.inr hatt)
      have hroot : (decoForest G).parent v = none := by
        rw [← Forest.RForest.mem_roots, decoForest_roots]
        exact mem_union_right _ ((mem_freePart G).2 hf)
      rw [hroot]
      split_ifs with hcond
      · exact absurd ((hangs_iff hG hd hp v).1 hcond.2) hh
      · rfl

end GraphLinear.KernelMachine
