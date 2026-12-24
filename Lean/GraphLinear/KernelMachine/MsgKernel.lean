import GraphLinear.KernelMachine.MsgStep
import GraphLinear.KernelMachine.MsgTable
import GraphLinear.Routines.PeelScan

/-!
# The kernel procedure on the machine: the tables of the kernel for the queue of the messages

The tables of the kernel arcs in the order of the rows (tails, heads, opposite arcs, the offsets
`koff` of the kernel incidence lists) and the seed names of the arrays `1005, …, 1013` meet the
structure `MsgQueue.Net` of the breadth-first search of the messages (`net_kernel`): the arcs with
tail `v` are the arcs `koff v, …, koff (v + 1) - 1` (`koff_tl`), the opposite arcs form an
involution that exchanges tails and heads, and the seed names are injective with the names
`0, …, |seeds| - 1`. The number of kernel arcs is at most the number of darts
(`koff_le_ofs`), and with the cap `0` there is no message at all (`msg_zero`).
-/

namespace GraphLinear.KernelMachine

open Finset Structured Decomp HEGraph Kernel Routines

namespace MsgKernel

/-- In a concatenation of blocks indexed by `0, …, N - 1`, the entry `j` lies in the block of its
tail. -/
theorem flatMap_range_block {α : Type*} (blk : ℕ → List α) (tl : α → ℕ)
    (htl : ∀ v, ∀ x ∈ blk v, tl x = v) :
    ∀ (N j : ℕ) (hj : j < ((List.range N).flatMap blk).length),
      tl ((List.range N).flatMap blk)[j] < N ∧
      ((List.range (tl ((List.range N).flatMap blk)[j])).flatMap blk).length ≤ j ∧
      j < ((List.range (tl ((List.range N).flatMap blk)[j] + 1)).flatMap blk).length
  | 0, j, hj => by simp at hj
  | N + 1, j, hj => by
    have e : (List.range (N + 1)).flatMap blk = (List.range N).flatMap blk ++ blk N := by
      simp [List.range_succ, List.flatMap_append]
    have hj' : j < ((List.range N).flatMap blk).length + (blk N).length := by
      rw [e, List.length_append] at hj
      exact hj
    by_cases hlt : j < ((List.range N).flatMap blk).length
    · have hget : ((List.range (N + 1)).flatMap blk)[j] = ((List.range N).flatMap blk)[j] := by
        simp only [e]
        rw [List.getElem_append_left hlt]
      rw [hget]
      obtain ⟨h1, h2, h3⟩ := flatMap_range_block blk tl htl N j hlt
      exact ⟨by omega, h2, h3⟩
    · have hget : ((List.range (N + 1)).flatMap blk)[j] =
          (blk N)[j - ((List.range N).flatMap blk).length] := by
        simp only [e]
        rw [List.getElem_append_right (by omega)]
      have htlN : tl ((List.range (N + 1)).flatMap blk)[j] = N := by
        rw [hget]
        exact htl N _ (List.getElem_mem _)
      rw [htlN, e, List.length_append]
      exact ⟨by omega, by omega, by omega⟩

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] {R : ℕ → List ℕ}

theorem koff_succ (R : ℕ → List ℕ) (v : ℕ) :
    koff G R (v + 1) = koff G R v + ((R v).filterMap (arc? G v)).length := by
  simp [koff, List.range_succ, List.flatMap_append]

theorem koff_mono (R : ℕ → List ℕ) : Monotone (koff G R) := by
  refine monotone_nat_of_le_succ fun v => ?_
  rw [koff_succ]
  exact Nat.le_add_right _ _

theorem koff_n (R : ℕ → List ℕ) : koff G R n = (arcs G R).length := rfl

/-- The number of kernel arcs with tail below `v` is at most the number of darts. -/
theorem koff_le_ofs (R : ℕ → List ℕ) (v : ℕ) : koff G R v ≤ Peel.ofs R v := by
  induction v with
  | zero => simp [koff, Peel.ofs]
  | succ v ih =>
    rw [koff_succ, Peel.ofs_succ]
    have := List.length_filterMap_le (arc? G v) (R v)
    omega

theorem anum_lt {f : KHalf G → ℕ} {j : ℕ} (hj : j < (arcs G R).length) :
    anum G R f j = f (arcs G R)[j] := by
  simp [anum, atab, hj]

/-- The arcs with tail `v` are the arcs `koff v, …, koff (v + 1) - 1`. -/
theorem koff_tl {j : ℕ} (hj : j < (arcs G R).length) :
    anum G R (fun h => h.1.fst.val) j < n ∧
    koff G R (anum G R (fun h => h.1.fst.val) j) ≤ j ∧
      j < koff G R (anum G R (fun h => h.1.fst.val) j + 1) := by
  rw [anum_lt G hj]
  refine ⟨(arcs G R)[j].1.fst.2, ?_⟩
  have := flatMap_range_block (fun v => (R v).filterMap (arc? G v))
    (fun h : KHalf G => h.1.fst.val) (fun v x hx => by
      obtain ⟨w, -, e⟩ := List.mem_filterMap.1 hx
      exact ((arc?_eq_some_iff G).1 e).1) n j hj
  exact ⟨this.2.1, this.2.2⟩

/-- The arrays of the kernel arcs as tables. -/
theorem atab_eq_tab (R : ℕ → List ℕ) (f : KHalf G → ℕ) :
    atab G R f = tab (arcs G R).length (anum G R f) :=
  eq_tab (by simp [atab])

/-- The tables of the kernel vertices as tables. -/
theorem ktab_eq_tab (f : KVert G → ℕ) : ktab G f = tab n fun v => (ktab G f)[v]?.getD 0 :=
  eq_tab (by simp [ktab])

/-- The seed names plus one as a table entry. -/
theorem sn_eq (ℓ : ℕ) {v : ℕ} (hv : v < n) :
    (ktab G fun x => bit (x ∈ seeds G ℓ) * (seedName G ℓ x + 1))[v]?.getD 0 =
      if h : (coreHE G).Kept ⟨v, hv⟩ then
        bit ((⟨⟨v, hv⟩, h⟩ : KVert G) ∈ seeds G ℓ) * (seedName G ℓ ⟨⟨v, hv⟩, h⟩ + 1)
      else 0 := by
  simp only [ktab, List.getElem?_ofFn, hv, ↓reduceDIte, Option.getD_some, onKernel]
  split_ifs <;> rfl

theorem seedName_lt (ℓ : ℕ) {x : KVert G} (hx : x ∈ seeds G ℓ) : seedName G ℓ x < #(seeds G ℓ) := by
  have := seedName_image G ℓ ▸ Finset.mem_image_of_mem (seedName G ℓ) hx
  exact Finset.mem_range.1 this

/-- **The tables of the kernel form a network for the queue of the messages.** -/
theorem net_kernel (hG : Peel.IsRowsOf G R) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    MsgQueue.Net n (arcs G R).length #(seeds G ℓ) (messageRadius ℓ)
      (anum G R fun h => h.1.fst.val) (anum G R fun h => vnum G ((kernel G).head h))
      (anum G R fun h => arcIdx G R ((kernel G).opp h))
      (fun v => (ktab G fun x => bit (x ∈ seeds G ℓ) * (seedName G ℓ x + 1))[v]?.getD 0)
      (koff G R) where
  tl_lt j hj := (koff_tl G hj).1
  ko_tl j hj := (koff_tl G hj).2
  ko_mono := koff_mono G R
  ko_n := koff_n G R
  op_lt j hj := by
    obtain ⟨h, rfl⟩ := MsgTable.exists_arcIdx_eq G hG hj
    rw [MsgTable.anum_arcIdx G hG]
    exact arcIdx_lt G hG _
  op_op j hj := by
    obtain ⟨h, rfl⟩ := MsgTable.exists_arcIdx_eq G hG hj
    rw [MsgTable.anum_arcIdx G hG, MsgTable.anum_arcIdx G hG, (kernel G).opp_opp]
  tl_op j hj := by
    obtain ⟨h, rfl⟩ := MsgTable.exists_arcIdx_eq G hG hj
    rw [MsgTable.anum_arcIdx G hG, MsgTable.anum_arcIdx G hG, MsgTable.anum_arcIdx G hG]
    rfl
  sn_le v hv := by
    rw [sn_eq G ℓ hv]
    split_ifs with h
    · unfold bit
      split_ifs with hs
      · have := seedName_lt G ℓ hs
        omega
      · simp
    · exact Nat.zero_le _
  sn_inj u hu v hv e hne := by
    rw [sn_eq G ℓ hu] at e hne
    rw [sn_eq G ℓ hv] at e
    split_ifs at e hne with h1 h2
    · unfold bit at e hne
      split_ifs at e hne with h3 h4
      · simp only [one_mul, add_left_inj] at e
        have := seedName_injOn G ℓ h3 h4 e
        simpa using congrArg (fun x : KVert G => x.1.val) this
      · simp at e
      · simp at hne
      · simp at hne
    · unfold bit at e hne
      split_ifs at e hne
      simp at hne
    · simp at hne
    · simp at hne
  sn_surj k hk := by
    have hk' : k ∈ (seeds G ℓ).image (seedName G ℓ) := by
      rw [seedName_image]
      exact Finset.mem_range.2 hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk'
    refine ⟨x.1.val, x.1.2, ?_⟩
    rw [sn_eq G ℓ x.1.2, dite_eq_left x.2]
    simp [bit, hx]
  R_pos := by unfold messageRadius; positivity

/-- With the cap `0` no arc has a message. -/
theorem msgWalk_zero {V H : Type*} (X : HEGraph V H) [DecidableEq V] [Fintype H]
    [DecidableEq H] (S : Finset V) (nm : V → ℕ) (h : H) : X.msgWalk S nm 0 h = ⊤ := by
  classical
  unfold msgWalk
  rw [Finset.min_eq_top, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  rintro ⟨t, a⟩ hp ⟨s, -, -, w, hw, -, -, hl⟩
  simp only [Finset.mem_product, Finset.mem_range] at hp
  obtain rfl : t = 0 := by omega
  rw [List.length_eq_zero_iff] at hw
  subst hw
  simp at hl

theorem msg_zero (h : KHalf G) : msg G 0 h = ⊤ :=
  msgWalk_zero (kernel G) (seeds G 0) (seedName G 0) h

end MsgKernel

end GraphLinear.KernelMachine
