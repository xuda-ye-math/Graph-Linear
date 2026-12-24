import GraphLinear.KernelMachine.BallLink
import GraphLinear.KernelMachine.BallOne

/-!
# The kernel procedure on the machine: the searches of the balls on the kernel

The facts about the kernel tables that the searches of the stage `balls` use: the kernel
incidence lists are the intervals of the offsets `koff` (`kout_eq_outOf`), the offsets increase
up to the number of arcs, the heads are vertices, the incidence lists have at most `Δ` entries;
when the first test passes, the layers of depth at most `3 r` at a candidate have at most `n`
arcs in all (`length_below_le`); and the table of the bits of the searches at the candidates is
the table of the flags of the retained candidates (`tab_flags_eq`).
-/

namespace GraphLinear.KernelMachine

open Finset Structured Decomp HEGraph Kernel Routines BallSearch BallLink

namespace BallSearch

/-- The layers of depth below `k` have at most `(1 + Δ) ^ k - 1` arcs in all when the layer of
depth `i` has at most `Δ ^ (i + 1)` arcs. -/
theorem length_below_add_one_le {koff hd op : ℕ → ℕ} {x Δ : ℕ}
    (hf : ∀ i, (lay koff hd op x i).length ≤ Δ ^ (i + 1)) :
    ∀ k, (below koff hd op x k).length + 1 ≤ (1 + Δ) ^ k
  | 0 => by simp [below]
  | k + 1 => by
    have ih := length_below_add_one_le hf k
    have hp : Δ ^ k ≤ (1 + Δ) ^ k := Nat.pow_le_pow_left (by omega) k
    have hm := Nat.mul_le_mul_right Δ hp
    have h := hf k
    rw [pow_succ] at h
    rw [below_succ, List.length_append, pow_succ]
    nlinarith

end BallSearch

namespace BallKernel

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

theorem koff_le_succ (v : ℕ) : koff G R v ≤ koff G R (v + 1) := by
  rw [koff_succ]
  omega

theorem koff_mono {u v : ℕ} (h : u ≤ v) : koff G R u ≤ koff G R v := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (koff_le_succ _)

/-- The offsets increase up to the number of kernel arcs. -/
theorem koff_bounds {v : ℕ} (hv : v < n) :
    koff G R v ≤ koff G R (v + 1) ∧ koff G R (v + 1) ≤ (arcs G R).length :=
  ⟨koff_le_succ v, koff_mono (R := R) (show v + 1 ≤ n by omega)⟩

theorem koff_succ_of_ge {v : ℕ} (hv : n ≤ v) : koff G R (v + 1) = koff G R v := by
  rw [koff_succ]
  suffices (R v).filterMap (arc? G v) = [] by simp [this]
  rw [List.filterMap_eq_nil_iff]
  intro w _
  unfold arc?
  split_ifs with h
  · obtain ⟨hv', -⟩ := h
    omega
  · rfl

/-- The heads of the kernel arcs are vertices. -/
theorem hd_lt {j : ℕ} (hj : j < (arcs G R).length) :
    anum G R (fun h => vnum G ((kernel G).head h)) j < n := by
  rw [anum_of_lt G hj]
  exact Fin.isLt _

variable (hG : Peel.IsRowsOf G R)
include hG

/-- **The kernel incidence lists are the intervals of the offsets.** -/
theorem kout_eq_outOf : kout G R = outOf (koff G R) := by
  funext v
  by_cases hv : v < n
  · rw [kout_eq_range' hv]
    rfl
  · rw [outOf, koff_succ_of_ge (by omega), Nat.sub_self, List.range'_zero, kout_eq_map hG]
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
    intro h _ e
    have := h.1.fst.isLt
    omega

/-- The incidence lists given by the offsets have at most `Δ` entries. -/
theorem length_outOf_le (v : ℕ) : (outOf (koff G R) v).length ≤ kernelMaxDegree G := by
  rw [← kout_eq_outOf hG]
  exact length_kout_le hG v

/-- The layers of the unfolding at a kernel vertex. -/
theorem length_lay_le (x : KVert G) (i : ℕ) :
    (lay (koff G R) (anum G R fun h => vnum G ((kernel G).head h))
      (anum G R fun h => arcIdx G R ((kernel G).opp h)) (vnum G x) i).length ≤
        kernelMaxDegree G ^ (i + 1) := by
  rw [lay, ← kout_eq_outOf hG]
  exact layer_length_le G hG x i

/-- **When the first test passes, the layers of depth at most `3 r` at a candidate have at most
`n` arcs in all.** -/
theorem length_below_le {ℓ : ℕ} (hF : FirstTest G ℓ) {x : KVert G} (hx : x ∈ candidates G ℓ) :
    (below (koff G R) (anum G R fun h => vnum G ((kernel G).head h))
      (anum G R fun h => arcIdx G R ((kernel G).opp h)) (vnum G x)
        (3 * seedRadius ℓ + 1)).length ≤ n := by
  have h1 := length_below_add_one_le (length_lay_le hG x) (3 * seedRadius ℓ + 1)
  have h2 : (1 + kernelMaxDegree G) ^ (3 * seedRadius ℓ + 1) ≤
      (1 + kernelMaxDegree G) ^ (3 * seedRadius ℓ + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hN : 1 ≤ numCandidates G ℓ := Finset.card_pos.2 ⟨x, hx⟩
  rw [firstTest_iff, Fintype.card_fin] at hF
  have h3 : (1 + kernelMaxDegree G) ^ (3 * seedRadius ℓ + 2) ≤
      numCandidates G ℓ * (1 + kernelMaxDegree G) ^ (3 * seedRadius ℓ + 2) :=
    Nat.le_mul_of_pos_left _ hN
  omega

omit hG in
/-- With a candidate the maximum degree of the kernel is positive. -/
theorem one_le_maxDegree {ℓ : ℕ} {x : KVert G} (_hx : x ∈ candidates G ℓ) :
    1 ≤ kernelMaxDegree G :=
  le_trans (by have := three_le_kernel_degree G x; omega) (degree_le_maxDegree _ x)

/-- **The bits of the searches at the candidates are the flags of the retained candidates.** -/
theorem tab_flags_eq (ℓ : ℕ) :
    tab n (fun v => if v ∈ klist G (candidates G ℓ) then
      (if treeBall (outOf (koff G R)) (anum G R fun h => vnum G ((kernel G).head h))
        (anum G R fun h => arcIdx G R ((kernel G).opp h)) v (3 * seedRadius ℓ) = true
        then 1 else 0) else 0) = kflags G (retained G ℓ) := by
  classical
  rw [← kout_eq_outOf hG, kflags, ktab, eq_tab (List.length_ofFn (f := fun v : Fin n =>
    (onKernel G (fun x => bit (x ∈ retained G ℓ)) v).getD 0))]
  refine tab_congr fun v hv => ?_
  have e : (List.ofFn fun v : Fin n =>
      (onKernel G (fun x => bit (x ∈ retained G ℓ)) v).getD 0)[v]?.getD 0 =
        (onKernel G (fun x => bit (x ∈ retained G ℓ)) ⟨v, hv⟩).getD 0 := by simp [hv]
  rw [e, onKernel]
  by_cases hk : (coreHE G).Kept (⟨v, hv⟩ : Fin n)
  · simp only [hk, dite_true, Option.getD_some]
    have hmem : v ∈ klist G (candidates G ℓ) ↔ (⟨⟨v, hv⟩, hk⟩ : KVert G) ∈ candidates G ℓ := by
      simp only [klist, List.mem_map, Finset.mem_sort]
      constructor
      · rintro ⟨z, hz, e⟩
        rwa [show z = ⟨⟨v, hv⟩, hk⟩ from vnum_injective G e] at hz
      · intro h
        exact ⟨_, h, rfl⟩
    have htb : treeBall (kout G R) (anum G R fun h => vnum G ((kernel G).head h))
        (anum G R fun h => arcIdx G R ((kernel G).opp h)) v (3 * seedRadius ℓ) = true ↔
          (kernel G).IsTreeBall ⟨⟨v, hv⟩, hk⟩ (3 * seedRadius ℓ) :=
      treeBall_iff G hG ⟨⟨v, hv⟩, hk⟩ _
    by_cases hc : (⟨⟨v, hv⟩, hk⟩ : KVert G) ∈ candidates G ℓ
    · simp only [hmem.2 hc, ↓reduceIte, bit, retained, retainedOf, Finset.mem_filter]
      simp only [candidates] at hc
      simp only [hc, true_and, htb]
    · simp only [mt hmem.1 hc, ↓reduceIte, bit, retained, retainedOf, Finset.mem_filter]
      simp only [candidates] at hc
      simp [hc]
  · simp only [hk, dite_false, Option.getD_none]
    have : v ∉ klist G (candidates G ℓ) := by
      simp only [klist, List.mem_map, not_exists, not_and]
      intro z _ e
      exact hk (by subst e; exact z.2)
    simp [this]

end BallKernel

end GraphLinear.KernelMachine
