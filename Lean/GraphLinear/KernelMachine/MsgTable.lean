import GraphLinear.HEGraph.MessageRec
import GraphLinear.KernelMachine.Arcs
import GraphLinear.KernelMachine.Functional

/-!
# The kernel procedure on the machine: the equation of the messages determines them

The messages of the kernel arcs are the unique solution of the fixed-point form of the recursion
of `kernel lem::queue` (`HEGraph.msgWalk_unique`). On the numbered arcs this equation is
`IsMsgTable`; any two tables of lengths and names that satisfy it on the arcs of the kernel, with
the tails, heads, opposite arcs and seed names of the kernel, are the lengths and the names of the
messages (`msg_of_isMsgTable`), a missing message being `(0, 0)`.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Decomp HEGraph Kernel Routines

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

namespace MsgTable

variable {R : ℕ → List ℕ}

/-- The value of a function on the arcs at the index of an arc is its value at the arc. -/
theorem anum_arcIdx (hG : Peel.IsRowsOf G R) (f : KHalf G → ℕ) (h : KHalf G) :
    anum G R f (arcIdx G R h) = f h := by
  classical
  unfold anum atab arcIdx
  rw [List.getElem?_map, List.getElem?_idxOf ((arcs_spec G hG).2 h)]
  rfl

/-- Every index below the number of arcs is the index of an arc. -/
theorem exists_arcIdx_eq (hG : Peel.IsRowsOf G R) {j : ℕ} (hj : j < (arcs G R).length) :
    ∃ h, arcIdx G R h = j := by
  classical
  refine ⟨(arcs G R)[j], ?_⟩
  unfold arcIdx
  simp [(arcs_spec G hG).1]

/-- Distinct arcs have distinct indices. -/
theorem arcIdx_inj (hG : Peel.IsRowsOf G R) {h h' : KHalf G}
    (e : arcIdx G R h = arcIdx G R h') : h = h' := by
  classical
  have e1 := List.getElem?_idxOf ((arcs_spec G hG).2 h)
  have e2 := List.getElem?_idxOf ((arcs_spec G hG).2 h')
  unfold arcIdx at e
  rw [e, e2] at e1
  exact (Option.some.inj e1).symm

end MsgTable

open MsgTable in
/-- **The equation determines the messages** (`HEGraph.msgWalk_unique`). -/
theorem msg_of_isMsgTable {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {len nm : ℕ → ℕ}
    (h : IsMsgTable (arcs G R).length (messageRadius ℓ) (anum G R fun h => h.1.fst.val)
      (anum G R fun h => vnum G ((kernel G).head h))
      (anum G R fun h => arcIdx G R ((kernel G).opp h))
      (fun v => (ktab G fun x => bit (x ∈ seeds G ℓ) * (seedName G ℓ x + 1))[v]?.getD 0)
      len nm) (j : ℕ) (hj : j < (arcs G R).length) :
    len j = anum G R (fun h => (msgVal (msg G ℓ h)).1) j ∧
      nm j = anum G R (fun h => (msgVal (msg G ℓ h)).2) j := by
  classical
  have hT := h
  clear h
  have hidx : ∀ h, arcIdx G R h < (arcs G R).length := arcIdx_lt G hG
  have htl : ∀ h, anum G R (fun h => h.1.fst.val) (arcIdx G R h) =
      ((kernel G).vtx h).1.val := fun h => anum_arcIdx G hG _ h
  have hhd : ∀ h, anum G R (fun h => vnum G ((kernel G).head h)) (arcIdx G R h) =
      ((kernel G).head h).1.val := fun h => anum_arcIdx G hG _ h
  have hop : ∀ h, anum G R (fun h => arcIdx G R ((kernel G).opp h)) (arcIdx G R h) =
      arcIdx G R ((kernel G).opp h) := fun h => anum_arcIdx G hG _ h
  have hsn : ∀ h, (ktab G fun x => bit (x ∈ seeds G ℓ) * (seedName G ℓ x + 1))[
      ((kernel G).vtx h).1.val]?.getD 0 =
      bit ((kernel G).vtx h ∈ seeds G ℓ) * (seedName G ℓ ((kernel G).vtx h) + 1) := by
    intro h
    simp only [ktab, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.getD_some, Fin.eta,
      onKernel, ((kernel G).vtx h).2]
  have hhead : ∀ h h', anum G R (fun h => vnum G ((kernel G).head h)) (arcIdx G R h') =
      anum G R (fun h => h.1.fst.val) (arcIdx G R h) ↔ (kernel G).head h' = (kernel G).vtx h := by
    intro h h'
    rw [hhd, htl, ← Fin.ext_iff, Subtype.ext_iff]
  have hopp : ∀ h h', arcIdx G R h' ≠ anum G R (fun h => arcIdx G R ((kernel G).opp h))
      (arcIdx G R h) ↔ h' ≠ (kernel G).opp h := by
    intro h h'
    rw [hop]
    exact not_congr ⟨arcIdx_inj G hG, fun e => e ▸ rfl⟩
  -- a missing message has the name zero
  have hz : ∀ j < (arcs G R).length, len j = 0 → nm j = 0 := by
    intro j hj hl
    have hT' := hT j hj
    split_ifs at hT' with h1 h2
    · omega
    · exact hT'.2
    · obtain ⟨i, -, -, -, -, -, hlj, -⟩ := hT'
      omega
  let f : KHalf G → Msg := fun h => if len (arcIdx G R h) = 0 then ⊤
    else ((toLex (len (arcIdx G R h), nm (arcIdx G R h)) : ℕ ×ₗ ℕ) : Msg)
  have hf : f = msg G ℓ := by
    refine (kernel G).msgWalk_unique (seeds G ℓ) (seedName G ℓ) _
      (by unfold messageRadius; positivity) f fun h => ?_
    have hj := hT (arcIdx G R h) (hidx h)
    rw [htl] at hj
    beta_reduce at hj
    rw [hsn] at hj
    by_cases hs : (kernel G).vtx h ∈ seeds G ℓ
    · simp only [bit, hs, ↓reduceIte, one_mul, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, not_false_eq_true, add_tsub_cancel_right] at hj
      simp [f, hs, hj.1, hj.2]
    · simp only [bit, hs, ↓reduceIte, zero_mul, ne_eq, not_true_eq_false] at hj
      simp only [hs, ↓reduceIte]
      rw [← htl] at hj
      split_ifs at hj with hall
      · have hfh : f h = ⊤ := by simp [f, hj.1]
        rw [hfh]
        symm
        by_contra hne
        obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp hne
        obtain ⟨hp1, hp2⟩ := cap_eq_coe_iff.mp hp.symm
        obtain ⟨h', hh', q, hq, rfl⟩ := inf_bump_eq_coe hp1
        rw [mem_filter] at hh'
        have hq' : len (arcIdx G R h') ≠ 0 ∧
            q = toLex (len (arcIdx G R h'), nm (arcIdx G R h')) := by
          by_cases hl : len (arcIdx G R h') = 0
          · simp [f, hl] at hq
          · simp only [f, hl, ↓reduceIte, WithTop.coe_inj] at hq
            exact ⟨hl, hq.symm⟩
        obtain ⟨hl, rfl⟩ := hq'
        have := hall (arcIdx G R h') (hidx h') ((hhead h h').2 hh'.2.1) ((hopp h h').2 hh'.2.2)
        simp only [ofLex_toLex] at hp2
        omega
      · obtain ⟨i, hiA, hhdi, hiop, hli, hlR, hlj, hnj, hmin⟩ := hj
        obtain ⟨h', rfl⟩ := exists_arcIdx_eq G hG hiA
        have hfh : f h = ((toLex (len (arcIdx G R h') + 1, nm (arcIdx G R h')) : ℕ ×ₗ ℕ) :
            Msg) := by
          simp [f, hlj, hnj]
        have hmem : h' ∈ univ.filter fun h'' => (kernel G).head h'' = (kernel G).vtx h ∧
            h'' ≠ (kernel G).opp h :=
          mem_filter.2 ⟨mem_univ _, (hhead h h').1 hhdi, (hopp h h').1 hiop⟩
        have hfh' : f h' = ((toLex (len (arcIdx G R h'), nm (arcIdx G R h')) : ℕ ×ₗ ℕ) :
            Msg) := by
          simp [f, hli]
        have hinf : ((univ.filter fun h'' => (kernel G).head h'' = (kernel G).vtx h ∧
            h'' ≠ (kernel G).opp h).inf fun h'' => bump (f h'')) =
            ((toLex (len (arcIdx G R h') + 1, nm (arcIdx G R h')) : ℕ ×ₗ ℕ) : Msg) := by
          refine le_antisymm ?_ (Finset.le_inf fun h'' hh'' => ?_)
          · refine (Finset.inf_le hmem).trans ?_
            rw [hfh', bump_coe]
            simp
          · rw [mem_filter] at hh''
            have hd'' := (hhead h h'').2 hh''.2.1
            have ho'' := (hopp h h'').2 hh''.2.2
            by_cases hl : len (arcIdx G R h'') = 0
            · simp [f, hl]
            · simp only [f, hl, ↓reduceIte, bump_coe, ofLex_toLex, WithTop.coe_le_coe,
                Prod.Lex.toLex_le_toLex]
              by_cases hR : len (arcIdx G R h'') < messageRadius ℓ
              · have := hmin (arcIdx G R h'') (hidx h'') hd'' ho'' hl hR
                rw [Prod.Lex.toLex_le_toLex] at this
                omega
              · omega
        rw [hfh, hinf, cap_coe]
        simp only [ofLex_toLex]
        exact (ite_eq_left_iff.2 fun hc => absurd (by omega) hc).symm
  obtain ⟨h0, rfl⟩ := exists_arcIdx_eq G hG hj
  rw [anum_arcIdx G hG, anum_arcIdx G hG, ← hf]
  by_cases hl : len (arcIdx G R h0) = 0
  · simp [f, hl, msgVal, hz _ (hidx h0) hl]
  · simp [f, hl, msgVal]

end GraphLinear.KernelMachine
