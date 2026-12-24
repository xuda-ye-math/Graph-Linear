import GraphLinear.KernelMachine.SmallEvents
import GraphLinear.Routines.LocalSpec

/-!
# The small relation on the machine: the tables of the first half of the stage

The first half of the stage `small` inverts the list of the ambiguous vertices (`pq_tab`), writes
the keys of the events (`k1_tab`, `k2_tab`) and fills the table of the pair colours from the
arcs between ambiguous vertices (`pair_tab`): the pairs without an arc keep the colour `0`,
the rank of the empty record. This module also reads the arrays of the kernel branch as tables
(`atab_eq_tab`, `ktab_eq_tab'`, `klist_eq_tab'`).
-/

namespace GraphLinear.KernelMachine.Small

open Finset Structured Decomp HEGraph Kernel Routines

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ} {ℓ : ℕ}

/-! ### The arrays as tables -/

theorem atab_eq_tab (f : KHalf G → ℕ) : atab G R f = tab (arcs G R).length (anum G R f) :=
  eq_tab (by simp [atab])

theorem ktab_eq_tab' (f : KVert G → ℕ) : ktab G f = tab n (at0 (ktab G f)) :=
  eq_tab (by simp [ktab])

theorem klist_eq_tab' :
    klist G (ambiguousSet G ℓ) = tab (numAmbiguous G ℓ) (qn G ℓ) :=
  eq_tab (by simp [klist, numAmbiguous])

theorem ofFn_eq_tab (f : Fin n → ℕ) : List.ofFn f = tab n (at0 (List.ofFn f)) :=
  eq_tab (by simp)

/-! ### Flags, inverse and keys -/

theorem fl_le (v : ℕ) : fl G ℓ v ≤ 1 := by
  unfold fl at0
  cases h : (kflags G (ambiguousSet G ℓ))[v]? with
  | none => simp
  | some x =>
    have hx := List.mem_of_getElem? h
    simp only [kflags, ktab, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    simp only [Option.getD_some, onKernel]
    split_ifs
    · simp only [Option.getD_some, bit]
      split_ifs <;> simp
    · simp

theorem mem_of_fl_ne {x : KVert G} (h : fl G ℓ (vnum G x) ≠ 0) : x ∈ ambiguousSet G ℓ := by
  rw [fl_eq] at h
  by_contra hx
  exact h (by simp [bit, hx])

theorem pq_qEnum (i : Fin (numAmbiguous G ℓ)) : pq G ℓ (vnum G (qEnum G ℓ i)) = i := by
  rw [← qn_eq i.2, pq_qn i.2]

theorem pq_tab : tab n (fun j => if j ∈ (range (numAmbiguous G ℓ)).image (qn G ℓ)
    then pq G ℓ j else 0) = tab n (pq G ℓ) :=
  tab_congr fun j _ => by unfold pq; split_ifs <;> rfl

theorem k1_tab : tab (numAmbiguous G ℓ + (arcs G R).length) (fun e =>
    if numAmbiguous G ℓ ≤ e ∧ e < numAmbiguous G ℓ + (arcs G R).length then
      (if fl G ℓ (hd G R (e - numAmbiguous G ℓ)) < fl G ℓ (tl G R (e - numAmbiguous G ℓ)) then
        pq G ℓ (tl G R (e - numAmbiguous G ℓ)) else numAmbiguous G ℓ)
    else if e < numAmbiguous G ℓ then e else 0) =
    tab (numAmbiguous G ℓ + (arcs G R).length) (k1 G R ℓ) :=
  tab_congr fun e _ => by unfold k1; split_ifs <;> omega

theorem k2_tab : tab (numAmbiguous G ℓ + (arcs G R).length) (fun e =>
    if numAmbiguous G ℓ ≤ e ∧ e < numAmbiguous G ℓ + (arcs G R).length ∧
      fl G ℓ (hd G R (e - numAmbiguous G ℓ)) < fl G ℓ (tl G R (e - numAmbiguous G ℓ)) then
      np G ℓ (hd G R (e - numAmbiguous G ℓ)) + 1 else 0) =
    tab (numAmbiguous G ℓ + (arcs G R).length) (k2 G R ℓ) :=
  tab_congr fun e _ => by unfold k2; split_ifs <;> omega

/-! ### The pair colours -/

theorem mul_add_lt {p q u : ℕ} (hp : p < u) (hq : q < u) : p * u + q < u * u := by
  have : (p + 1) * u ≤ u * u := Nat.mul_le_mul_right _ hp
  rw [Nat.succ_mul] at this
  omega

/-- An arc whose two ends are flagged joins two ambiguous vertices. -/
theorem pair_idx {j : ℕ} (hj : j < (arcs G R).length)
    (h : fl G ℓ (tl G R j) * fl G ℓ (hd G R j) ≠ 0) :
    ∃ p q : Fin (numAmbiguous G ℓ), qEnum G ℓ p = (kernel G).vtx ((arcs G R)[j]) ∧
      qEnum G ℓ q = (kernel G).head ((arcs G R)[j]) ∧ pq G ℓ (tl G R j) = p ∧
      pq G ℓ (hd G R j) = q := by
  have h1 : fl G ℓ (tl G R j) ≠ 0 := fun e => h (by rw [e, zero_mul])
  have h2 : fl G ℓ (hd G R j) ≠ 0 := fun e => h (by rw [e, mul_zero])
  rw [tl_eq hj] at h1 ⊢
  rw [hd_eq hj] at h2 ⊢
  obtain ⟨p, hp, hpq⟩ := pq_vnum (mem_of_fl_ne h1)
  obtain ⟨q, hq, hqq⟩ := pq_vnum (mem_of_fl_ne h2)
  exact ⟨p, q, hp, hq, hpq, hqq⟩

theorem pair_lt {j : ℕ} (hj : j < (arcs G R).length)
    (h : fl G ℓ (tl G R j) * fl G ℓ (hd G R j) ≠ 0) :
    pq G ℓ (tl G R j) * numAmbiguous G ℓ + pq G ℓ (hd G R j) <
      numAmbiguous G ℓ * numAmbiguous G ℓ := by
  obtain ⟨p, q, -, -, hp, hq⟩ := pair_idx hj h
  rw [hp, hq]
  exact mul_add_lt p.2 q.2

theorem pair_val {j : ℕ} (hj : j < (arcs G R).length)
    (h : fl G ℓ (tl G R j) * fl G ℓ (hd G R j) ≠ 0) :
    pcTab (qInst G ℓ) (pq G ℓ (tl G R j) * numAmbiguous G ℓ + pq G ℓ (hd G R j)) =
      rr G R j := by
  obtain ⟨p, q, hp', hq', hp, hq⟩ := pair_idx hj h
  rw [hp, hq, pcTab_of_lt _ (mul_add_lt p.2 q.2), rr_eq hj, ← hp', ← hq']
  have e1 : ((p : ℕ) * numAmbiguous G ℓ + q) / numAmbiguous G ℓ = p := by
    refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
    rw [Nat.succ_mul]
    have := q.2
    omega
  have e2 : ((p : ℕ) * numAmbiguous G ℓ + q) % numAmbiguous G ℓ = q := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.2]
  change recordRank G (qEnum G ℓ _) (qEnum G ℓ _) = _
  congr 2
  · exact Fin.ext e1
  · exact Fin.ext e2

/-- **The table of the pair colours** filled from the arcs between ambiguous vertices. -/
theorem pair_tab (hR : Peel.IsRowsOf G R) :
    tab (numAmbiguous G ℓ * numAmbiguous G ℓ) (fun k =>
      if k ∈ ((range (arcs G R).length).filter fun j =>
          fl G ℓ (tl G R j) * fl G ℓ (hd G R j) ≠ 0).image
        (fun j => pq G ℓ (tl G R j) * numAmbiguous G ℓ + pq G ℓ (hd G R j))
      then pcTab (qInst G ℓ) k else 0) = pcMat (qInst G ℓ) := by
  unfold pcMat
  refine tab_congr fun k hk => ?_
  split_ifs with hm
  · rfl
  have key : ∀ P Q : Fin (numAmbiguous G ℓ), (P : ℕ) * numAmbiguous G ℓ + Q = k →
      recordRank G (qEnum G ℓ P) (qEnum G ℓ Q) = 0 := by
    intro P Q hk
    rw [recordRank_eq_zero_iff]
    by_contra hne
    obtain ⟨h, hv, hh, -⟩ := (recordList_ne_nil_iff _ _).1 hne
    have hj := arcIdx_lt G hR h
    have hjh : (arcs G R)[arcIdx G R h] = h := List.getElem_idxOf hj
    refine hm (mem_image.2 ⟨arcIdx G R h, mem_filter.2 ⟨mem_range.2 hj, ?_⟩, ?_⟩)
    · rw [tl_eq hj, hd_eq hj, fl_eq, fl_eq, hjh, hv, hh]
      simp [bit, qEnum_mem]
    · rw [tl_eq hj, hd_eq hj, hjh, hv, hh, pq_qEnum, pq_qEnum]
      exact hk
  rw [pcTab_of_lt _ hk]
  exact (key _ _ (Nat.div_add_mod' k _)).symm

end GraphLinear.KernelMachine.Small
