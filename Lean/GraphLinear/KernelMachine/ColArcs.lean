import GraphLinear.KernelMachine.ColFacts
import GraphLinear.KernelMachine.MsgKernel
import GraphLinear.KernelMachine.MsgTable

/-!
# The kernel procedure on the machine: the messages arriving at a kernel vertex

On the numbered kernel arcs: the messages have length at most the number of arcs and a name at
most the number of seeds (`msg_len_le`, `msg_name_lt`), a message is missing exactly when its
length is zero (`msg_ne_top_iff`), the arcs with tail `v` are the arcs
`koff v, …, koff (v + 1) - 1` (`range'_koff`), and the finite messages that arrive at a kernel
vertex `x` are those of the opposite arcs of the arcs with tail `x` (`arrivals_eq`, as
multisets of values).
-/

namespace GraphLinear.KernelMachine.ColArcs

open Finset HEGraph Kernel Decomp Routines

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- The lengths of the messages, by index. -/
noncomputable def lenT (R : ℕ → List ℕ) (ℓ : ℕ) : ℕ → ℕ :=
  anum G R fun h => (msgVal (msg G ℓ h)).1

/-- The names of the messages, by index. -/
noncomputable def nmT (R : ℕ → List ℕ) (ℓ : ℕ) : ℕ → ℕ :=
  anum G R fun h => (msgVal (msg G ℓ h)).2

/-- The opposite arcs, by index. -/
noncomputable def opT (R : ℕ → List ℕ) : ℕ → ℕ :=
  anum G R fun h => arcIdx G R ((kernel G).opp h)

/-- The tails, by index. -/
noncomputable def tlT (R : ℕ → List ℕ) : ℕ → ℕ :=
  anum G R fun h => h.1.fst.val

theorem card_kHalf (hG : Peel.IsRowsOf G R) : Fintype.card (KHalf G) = (arcs G R).length := by
  classical
  rw [← List.toFinset_card_of_nodup (arcs_spec G hG).1,
    show (arcs G R).toFinset = univ from
      eq_univ_of_forall fun h => List.mem_toFinset.2 ((arcs_spec G hG).2 h), card_univ]

/-- The lengths of the messages are at most the number of kernel arcs. -/
theorem msg_len_le (hG : Peel.IsRowsOf G R) (ℓ : ℕ) (h : KHalf G) :
    (msgVal (msg G ℓ h)).1 ≤ (arcs G R).length := by
  rw [← card_kHalf G hG]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [MsgKernel.msg_zero]
    simp [msgVal]
  · exact ColFacts.fixed_len_le_card ((kernel G).msgFixed_msgWalk (seeds G ℓ) (seedName G ℓ) _
      (by unfold messageRadius; positivity)) h

/-- A message is missing exactly when its length is zero. -/
theorem msg_ne_top_iff (ℓ : ℕ) (h : KHalf G) : msg G ℓ h ≠ ⊤ ↔ (msgVal (msg G ℓ h)).1 ≠ 0 := by
  constructor
  · intro hm
    obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp hm
    have := (realizes_of_msgWalk_eq (X := kernel G) hp.symm).2.one_le
    rw [← hp]
    simp only [msgVal, WithTop.untopD_coe]
    omega
  · intro h0 hm
    rw [hm] at h0
    simp [msgVal] at h0

/-- The names of the messages are at most the number of seeds. -/
theorem msg_name_lt (ℓ : ℕ) (h : KHalf G) : (msgVal (msg G ℓ h)).2 < #(seeds G ℓ) + 1 := by
  by_cases hm : msg G ℓ h = ⊤
  · rw [hm]
    simp [msgVal]
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp hm
  obtain ⟨-, s, hs, hsn, -⟩ := realizes_of_msgWalk_eq (X := kernel G) hp.symm
  have := MsgKernel.seedName_lt G ℓ hs
  rw [← hp]
  simp only [msgVal, WithTop.untopD_coe]
  omega

/-- The arcs with tail `v` are the arcs `koff v, …, koff (v + 1) - 1`. -/
theorem range'_koff {v : ℕ} (hv : v < n) :
    List.range' (koff G R v) (koff G R (v + 1) - koff G R v) =
      (List.range (arcs G R).length).filter fun j => tlT G R j = v := by
  have hmono := MsgKernel.koff_mono G R
  have hA : koff G R (v + 1) ≤ (arcs G R).length := by
    rw [← MsgKernel.koff_n]
    exact hmono (by omega)
  have hmem : ∀ j, j ∈ List.range' (koff G R v) (koff G R (v + 1) - koff G R v) ↔
      j < (arcs G R).length ∧ tlT G R j = v := by
    intro j
    rw [List.mem_range'_1]
    constructor
    · rintro ⟨h1, h2⟩
      have hj : j < (arcs G R).length := by omega
      refine ⟨hj, ?_⟩
      obtain ⟨-, h3, h4⟩ := MsgKernel.koff_tl G hj
      unfold tlT
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := hmono (show anum G R (fun h => h.1.fst.val) j + 1 ≤ v by omega)
        omega
      · have := hmono (show v + 1 ≤ anum G R (fun h => h.1.fst.val) j by omega)
        omega
    · rintro ⟨hj, rfl⟩
      obtain ⟨-, h3, h4⟩ := MsgKernel.koff_tl G hj
      exact ⟨h3, by unfold tlT; omega⟩
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    ((List.pairwise_lt_range' ..).imp le_of_lt)
    (((List.pairwise_lt_range).filter _).imp le_of_lt) ?_
  refine (List.perm_ext_iff_of_nodup (List.nodup_range') (List.nodup_range.filter _)).2
    fun j => ?_
  rw [hmem, List.mem_filter, List.mem_range, decide_eq_true_eq]

/-- **The finite messages arriving at a kernel vertex** are those of the opposite arcs of the
arcs at it, with their values mapped by `g`. -/
theorem arrivals_eq (hG : Peel.IsRowsOf G R) (ℓ : ℕ) (g : ℕ × ℕ → ℕ) (x : KVert G) :
    (((List.range' (koff G R x.1.val) (koff G R (x.1.val + 1) - koff G R x.1.val)).filter
        fun j => lenT G R ℓ (opT G R j) ≠ 0).map
        (fun j => g (lenT G R ℓ (opT G R j), nmT G R ℓ (opT G R j))) : Multiset ℕ) =
      ((kernel G).inMsgs (seeds G ℓ) (seedName G ℓ) (messageRadius ℓ) x).map (g ∘ msgVal) := by
  classical
  have hidx := arcIdx_lt G hG
  have htl : ∀ h, tlT G R (arcIdx G R h) = ((kernel G).vtx h).1.val := fun h =>
    MsgTable.anum_arcIdx G hG _ h
  have hop : ∀ h, opT G R (arcIdx G R h) = arcIdx G R ((kernel G).opp h) := fun h =>
    MsgTable.anum_arcIdx G hG _ h
  have hlen : ∀ h, lenT G R ℓ (arcIdx G R h) = (msgVal (msg G ℓ h)).1 := fun h =>
    MsgTable.anum_arcIdx G hG _ h
  have hnm : ∀ h, nmT G R ℓ (arcIdx G R h) = (msgVal (msg G ℓ h)).2 := fun h =>
    MsgTable.anum_arcIdx G hG _ h
  let e : KHalf G ↪ ℕ := ⟨fun h => arcIdx G R ((kernel G).opp h), fun h h' hh =>
    (kernel G).opp_injective (MsgTable.arcIdx_inj G hG hh)⟩
  have hset : (univ.filter fun h => (kernel G).head h = x ∧ msg G ℓ h ≠ ⊤).map e =
      (range (arcs G R).length).filter fun j => tlT G R j = x.1.val ∧
        lenT G R ℓ (opT G R j) ≠ 0 := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨h, ⟨hh, hm⟩, rfl⟩
      refine ⟨hidx _, ?_, ?_⟩
      · change tlT G R (arcIdx G R ((kernel G).opp h)) = x.1.val
        rw [htl, ← hh]
        rfl
      · change lenT G R ℓ (opT G R (arcIdx G R ((kernel G).opp h))) ≠ 0
        rw [hop, (kernel G).opp_opp, hlen]
        exact (msg_ne_top_iff G ℓ h).1 hm
    · rintro ⟨hj, ht, hl⟩
      obtain ⟨h', rfl⟩ := MsgTable.exists_arcIdx_eq G hG hj
      refine ⟨(kernel G).opp h', ⟨?_, ?_⟩, by
        change arcIdx G R ((kernel G).opp ((kernel G).opp h')) = _
        rw [(kernel G).opp_opp]⟩
      · rw [htl] at ht
        rw [(kernel G).head_opp]
        exact Subtype.ext (Fin.ext ht)
      · rw [hop, hlen] at hl
        exact (msg_ne_top_iff G ℓ _).2 hl
  have e2 : (List.range (arcs G R).length).filter (fun j =>
      decide (lenT G R ℓ (opT G R j) ≠ 0) && decide (tlT G R j = x.1.val)) =
      (List.range (arcs G R).length).filter fun j => decide (tlT G R j = x.1.val ∧
        lenT G R ℓ (opT G R j) ≠ 0) :=
    List.filter_congr fun j _ => by simp [and_comm]
  rw [range'_koff G x.1.2, List.filter_filter, e2, ← Multiset.map_coe, ← Multiset.filter_coe,
    ← Multiset.range, ← Finset.range_val, ← Finset.filter_val]
  rw [← hset, Finset.map_val, Multiset.map_map]
  unfold inMsgs
  rw [Multiset.filter_map, Multiset.map_map, ← Finset.filter_val, Finset.filter_filter]
  refine Multiset.map_congr (congrArg Finset.val (Finset.filter_congr fun h _ => Iff.rfl))
    fun h _ => ?_
  change g (lenT G R ℓ (opT G R (arcIdx G R ((kernel G).opp h))),
    nmT G R ℓ (opT G R (arcIdx G R ((kernel G).opp h)))) = g (msgVal (msg G ℓ h))
  rw [hop, (kernel G).opp_opp, hlen, hnm]

end GraphLinear.KernelMachine.ColArcs
