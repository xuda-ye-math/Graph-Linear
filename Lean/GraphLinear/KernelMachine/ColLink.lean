import GraphLinear.KernelMachine.ColMachine
import GraphLinear.KernelMachine.ColRank
import GraphLinear.KernelMachine.ColNamed

/-!
# The kernel procedure on the machine: the tables of the stage of the colours are the kernel's

For the tables of the kernel of a graph (`tabs`: branch flags, offsets, opposite arcs, lengths
and names of the messages, seed names), the numbers computed by the stage of the colours are the
values of the kernel specification: the ranks of the keys at the kernel vertices are `chiRank`
(`ch_eq`), the counts of the ranks are the sizes of the colour classes (`cnt_eq`), the flags,
the ranks and the positions at the vertices are `kflags Q`, `ktab chiRank`, `ktab namedPos`
(`fl_tab`, `cv_tab`, `np_tab`), the number of flagged vertices is `u` (`u_eq`), the flagged
vertices in increasing order are `klist Q` (`flagged_eq`), and the named list has the properties
that `ColPasses.fill19_wp` needs.
-/

namespace GraphLinear.KernelMachine.ColLink

open Finset Structured Decomp HEGraph Kernel Routines ColPasses ColKey ColArcs ColNamed

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) (ℓ : ℕ)

/-- The tables of the kernel read by the stage of the colours. -/
noncomputable def tabs : Tabs where
  n := n
  A := (arcs G R).length
  S := #(seeds G ℓ)
  br := fun v => (List.ofFn fun v : Fin n => bit (v ∈ branchSet G))[v]?.getD 0
  ko := koff G R
  op := opT G R
  len := lenT G R ℓ
  nm := nmT G R ℓ
  sn := fun v => (ktab G fun x => bit (x ∈ seeds G ℓ) * (seedName G ℓ x + 1))[v]?.getD 0

variable {G R ℓ}

theorem br_ne_zero_iff (v : ℕ) : (tabs G R ℓ).br v ≠ 0 ↔ ∃ x : KVert G, x.1.val = v := by
  simp only [tabs]
  by_cases hv : v < n
  · simp only [List.getElem?_ofFn, hv, ↓reduceDIte, Option.getD_some, bit]
    constructor
    · intro h
      refine ⟨⟨⟨v, hv⟩, (kept_iff_mem_branchSet G _).2 ?_⟩, rfl⟩
      by_contra hb
      simp [hb] at h
    · rintro ⟨x, rfl⟩
      simp [(kept_iff_mem_branchSet G x.1).1 x.2]
  · simp only [List.getElem?_ofFn, hv, ↓reduceDIte, Option.getD_none, ne_eq,
      not_true_eq_false, false_iff, not_exists]
    intro x hx
    exact hv (hx ▸ x.1.2)

theorem sn_eq (x : KVert G) :
    (tabs G R ℓ).sn x.1.val = bit (x ∈ seeds G ℓ) * (seedName G ℓ x + 1) := by
  simp only [tabs]
  rw [MsgKernel.sn_eq G ℓ x.1.2]
  simp [x.2]

theorem ch_eq (hG : Peel.IsRowsOf G R) (x : KVert G) : (tabs G R ℓ).ch x.1.val = chiRank G ℓ x :=
  rankBy_key_eq_chiRank hG br_ne_zero_iff sn_eq x

theorem cnt_eq (hG : Peel.IsRowsOf G R) (r : ℕ) : (tabs G R ℓ).cnt r = ColNamed.cnt G ℓ r := by
  classical
  unfold Tabs.cnt cntK ColNamed.cnt
  refine card_filter_vnum G _ _ fun v hv => ?_
  constructor
  · rintro ⟨hb, hc⟩
    obtain ⟨x, rfl⟩ := (br_ne_zero_iff v).1 hb
    exact ⟨x, by simp [← ch_eq hG x, hc], rfl⟩
  · rintro ⟨x, hx, rfl⟩
    simp only [mem_filter, mem_univ, true_and] at hx
    exact ⟨(br_ne_zero_iff _).2 ⟨x, rfl⟩, by rw [ch_eq hG x, hx]⟩

theorem pc_eq (hG : Peel.IsRowsOf G R) (r : ℕ) :
    pc (tabs G R ℓ).cnt r = #((range r).filter fun s => ColNamed.cnt G ℓ s = 1) := by
  unfold pc
  congr 1
  exact filter_congr fun s _ => by rw [cnt_eq hG]

theorem kernel_cond (x : KVert G) :
    x.1.val < (tabs G R ℓ).n ∧ (tabs G R ℓ).br x.1.val ≠ 0 :=
  ⟨x.1.2, (br_ne_zero_iff _).2 ⟨x, rfl⟩⟩

theorem cv_eq (hG : Peel.IsRowsOf G R) (x : KVert G) : (tabs G R ℓ).cv x.1.val = chiRank G ℓ x := by
  rw [Tabs.cv, ite_eq_left (kernel_cond x)]
  exact ch_eq hG x

theorem fl_eq (hG : Peel.IsRowsOf G R) (x : KVert G) :
    (tabs G R ℓ).fl x.1.val = bit (x ∈ ambiguousSet G ℓ) := by
  rw [Tabs.fl, ite_eq_left (kernel_cond x), flagOf, ch_eq hG x, cnt_eq hG]
  have h := mem_ambiguousSet_iff_cnt (G := G) (ℓ := ℓ) x
  by_cases hq : x ∈ ambiguousSet G ℓ
  · rw [ite_eq_left (h.1 hq)]
    simp [bit, hq]
  · rw [ite_eq_right fun h' => hq (h.2 h')]
    simp [bit, hq]

theorem np_eq (hG : Peel.IsRowsOf G R) (x : KVert G) :
    (tabs G R ℓ).np x.1.val = namedPos G ℓ x := by
  rw [Tabs.np, ite_eq_left (kernel_cond x), ch_eq hG x, pc_eq hG,
    namedPos_eq_card]

theorem off_kernel {v : ℕ} (hv : ¬ ∃ x : KVert G, x.1.val = v) :
    (tabs G R ℓ).cv v = 0 ∧ (tabs G R ℓ).fl v = 0 ∧ (tabs G R ℓ).np v = 0 := by
  have hb : ¬ (tabs G R ℓ).br v ≠ 0 := fun h => hv ((br_ne_zero_iff v).1 h)
  simp [Tabs.cv, Tabs.fl, Tabs.np, hb]

variable (G) in
theorem tab_eq_ktab {f : KVert G → ℕ} {g : ℕ → ℕ} (hk : ∀ x : KVert G, g x.1.val = f x)
    (h0 : ∀ v, (¬ ∃ x : KVert G, x.1.val = v) → g v = 0) : tab n g = ktab G f := by
  rw [MsgKernel.ktab_eq_tab]
  refine tab_congr fun v hv => ?_
  simp only [ktab, List.getElem?_ofFn, hv, ↓reduceDIte, Option.getD_some, onKernel]
  split_ifs with hK
  · exact hk ⟨⟨v, hv⟩, hK⟩
  · exact h0 v fun ⟨x, hx⟩ => hK (by subst hx; exact x.2)

theorem cv_tab (hG : Peel.IsRowsOf G R) : tab n (tabs G R ℓ).cv = ktab G (chiRank G ℓ) :=
  tab_eq_ktab G (cv_eq hG) fun _ hv => (off_kernel hv).1

theorem fl_tab (hG : Peel.IsRowsOf G R) :
    tab n (tabs G R ℓ).fl = kflags G (ambiguousSet G ℓ) :=
  tab_eq_ktab G (fl_eq hG) fun _ hv => (off_kernel hv).2.1

theorem np_tab (hG : Peel.IsRowsOf G R) : tab n (tabs G R ℓ).np = ktab G (namedPos G ℓ) :=
  tab_eq_ktab G (np_eq hG) fun _ hv => (off_kernel hv).2.2

theorem fl_ne_zero_iff (hG : Peel.IsRowsOf G R) {v : ℕ} (hv : v < n) :
    (tabs G R ℓ).fl v ≠ 0 ↔ ∃ x ∈ ambiguousSet G ℓ, x.1.val = v := by
  constructor
  · intro h
    by_cases hk : ∃ x : KVert G, x.1.val = v
    · obtain ⟨x, rfl⟩ := hk
      rw [fl_eq hG] at h
      refine ⟨x, ?_, rfl⟩
      by_contra hx
      simp [bit, hx] at h
    · exact absurd (off_kernel hk).2.1 h
  · rintro ⟨x, hx, rfl⟩
    rw [fl_eq hG]
    simp [bit, hx]

/-- The number of flagged vertices is `u`. -/
theorem u_eq (hG : Peel.IsRowsOf G R) : (tabs G R ℓ).u = numAmbiguous G ℓ := by
  classical
  unfold Tabs.u numF numAmbiguous
  refine card_filter_vnum G _ _ fun v hv => ?_
  rw [← fl_ne_zero_iff hG hv]
  simp only [Tabs.fl, flagOf, show v < (tabs G R ℓ).n from hv, true_and]
  constructor
  · rintro ⟨hb, hc⟩
    simp [hb, hc]
  · intro h
    by_cases hb : (tabs G R ℓ).br v = 0
    · simp [hb] at h
    · refine ⟨hb, ?_⟩
      by_contra hc
      simp [hb, hc] at h

/-- The flagged vertices in increasing order are the sorted list of `Q`. -/
theorem flagged_eq (hG : Peel.IsRowsOf G R) :
    flagged (tabs G R ℓ).fl n = klist G (ambiguousSet G ℓ) := by
  classical
  rw [klist_eq G (ambiguousSet G ℓ) (fun v => (tabs G R ℓ).fl v ≠ 0)
    fun v hv => fl_ne_zero_iff hG hv]
  rfl

theorem length_klist (S : Finset (KVert G)) : (klist G S).length = #S := by
  simp [klist]

/-- The named list as numbers. -/
noncomputable def numsL (G : Graph n) [DecidableRel G.Adj] (ℓ : ℕ) : List ℕ :=
  (namedList G ℓ).map (vnum G)

theorem length_numsL (hG : Peel.IsRowsOf G R) :
    (numsL G ℓ).length = pc (tabs G R ℓ).cnt n := by
  rw [numsL, List.length_map, length_namedList (isNamedList_namedList G ℓ), pc_eq hG]

theorem getD_numsL {i : ℕ} (hi : i < (namedList G ℓ).length) :
    (numsL G ℓ).getD i 0 = ((namedList G ℓ)[i]).1.val := by
  simp [numsL, List.getD_eq_getElem?_getD, hi, vnum]

theorem named_props (hG : Peel.IsRowsOf G R) :
    (∀ v < n, (tabs G R ℓ).br v ≠ 0 → (tabs G R ℓ).fl v = 0 →
      (tabs G R ℓ).np v < (numsL G ℓ).length ∧ (numsL G ℓ).getD ((tabs G R ℓ).np v) 0 = v) ∧
    (∀ i < (numsL G ℓ).length, (numsL G ℓ).getD i 0 < n ∧
      (tabs G R ℓ).br ((numsL G ℓ).getD i 0) ≠ 0 ∧ (tabs G R ℓ).fl ((numsL G ℓ).getD i 0) = 0) ∧
    (numsL G ℓ).Nodup := by
  have hN := isNamedList_namedList G ℓ
  refine ⟨fun v _ hb hf => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (br_ne_zero_iff v).1 hb
    have hx : x ∈ named G ℓ := by
      rw [mem_named]
      intro hq
      rw [fl_eq hG] at hf
      simp [bit, hq] at hf
    obtain ⟨hp, he⟩ := getElem_namedPos hN hx
    rw [np_eq hG]
    refine ⟨by simpa [numsL] using hp, ?_⟩
    rw [getD_numsL hp, he]
  · have hi' : i < (namedList G ℓ).length := by simpa [numsL] using hi
    rw [getD_numsL hi']
    set x := (namedList G ℓ)[i]
    have hx : x ∈ named G ℓ := (hN.2.1 x).1 (List.getElem_mem hi')
    refine ⟨x.1.2, (br_ne_zero_iff _).2 ⟨x, rfl⟩, ?_⟩
    rw [fl_eq hG]
    have := (mem_named G).1 hx
    simp [bit, this]
  · exact List.Nodup.map (fun x y e => Subtype.ext (Fin.ext e)) hN.1

/-- The bit of the second test. -/
theorem test_eq (hG : Peel.IsRowsOf G R) :
    (if (tabs G R ℓ).u ≤ 2 ^ ℓ ^ 10 then 1 else 0) = bit (SecondTest G ℓ) := by
  rw [u_eq hG]
  by_cases h : numAmbiguous G ℓ ≤ 2 ^ ℓ ^ 10 <;> simp [bit, SecondTest, ambiguityCap, h]

end GraphLinear.KernelMachine.ColLink
