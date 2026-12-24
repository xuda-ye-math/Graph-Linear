import GraphLinear.KernelMachine.CycData
import GraphLinear.KernelMachine.CycKeys
import GraphLinear.Routines.ListRank

/-!
# The order of the readings and the output of the block

`cycTail t a` runs after the rotated readings and their candidate words are stored: it ranks the
candidate words (`listRankBody`), computes the flags and keys of the readings (`keysProg`), sorts
the readings by their keys (`sortIdxProg`) and writes the chosen readings with their traversals
into the output array `a + 1035` (`outProg`). The output is the output of the readings in the
order of their keys (`cycTail_wp`).
-/

namespace GraphLinear.KernelMachine

open Finset Structured Routines

/-- **The order of the readings and the output of the block.** -/
def cycTail (t a : ℕ) : Stmt :=
  .scope (a + 1114) (t + 2971) <|
  .seq (listRankBody (t + 3000) (t + 2971) (t + 2970) t (a + 1113) (a + 1112) (a + 1200)
    (a + 1114)) <|
  .scope (a + 1115) (t + 2949) <| .scope (a + 1116) (t + 2949) <|
  .seq (keysProg (t + 3020) (t + 2949) (t + 4) (a + 1114) (a + 1115) (a + 1116)) <|
  sortIdxProg (t + 3030) (t + 2949) (t + 2971) (a + 1116) (a + 1130) (a + 1131) (a + 1132) <|
    outProg (t + 3040) (t + 2949) (t + 3060) (t + 4) (a + 1132) (a + 1109) (a + 1115) (a + 1110)
      (a + 1111) (a + 1104) (a + 1103) (a + 1105) (a + 1035)

variable {w : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The contract of the end of the block.** -/
theorem cycTail_wp {t a n : ℕ} {cs : List (List ℕ)} {rk : ℕ → ℕ} {K Tr : ℕ → List ℕ}
    {D : ℕ → Prop} {L E : List ℕ} {ρ : HState}
    (hcs : ∀ c ∈ cs, c ≠ [] ∧ ∀ v ∈ c, v < n ∧ rk v < n ∧ D v)
    (hP : cs.flatten.length ≤ n) (hC : cs.length ≤ n)
    (hK : ChildTab K L E D) (hTr : ∀ v, D v → Tr v = v :: (K v).flatMap Tr)
    (hTrl : ∀ c ∈ cs, ∀ v ∈ c, (Tr v).length ≤ n)
    (hn : ρ.var t = n) (h1 : ρ.var (t + 4) = 1) (hNC : ρ.var (t + 2949) = cs.length)
    (h70 : ρ.var (t + 2970) = 2 * cs.flatten.length) (h71 : ρ.var (t + 2971) = 2 * cs.length)
    (aWW : ρ.arr (a + 1112) = (wfam rk cs).flatten)
    (aWO : ρ.arr (a + 1113) = tab (2 * cs.length + 1) (offs (wfam rk cs)))
    (aCO : (ρ.arr (a + 1109)).take (cs.length + 1) = tab (cs.length + 1) (offs cs))
    (aCOl : (ρ.arr (a + 1109)).length = n + 1)
    (aR1 : ρ.arr (a + 1110) = (cs.map (rotR rk)).flatten)
    (aR2 : ρ.arr (a + 1111) = (cs.map fun c => rotR rk c.reverse).flatten)
    (aCH : ρ.arr (a + 1104) = L) (aEN : ρ.arr (a + 1103) = E)
    (aSTK : (ρ.arr (a + 1105)).length = n) (hSl : a + 1105 ∈ ρ.live)
    (aOUTn : (ρ.arr (a + 1035)).length ≤ n)
    (aOUT : (ρ.arr (a + 1035)).length =
      (outPref (pickOf rk cs) (cs.map (rotR rk)) (cs.map fun c => rotR rk c.reverse) Tr
        (cycOrder (chosenWords rk cs)) cs.length).length)
    (hLE : L.length + E.length ≤ 2 * n + 1)
    (hl : ∀ i, 1114 ≤ i → i ≤ 1219 → a + i ∉ ρ.live)
    (hcap : ρ.used + 200 * n + 200 < 2 ^ w) (hw : 8 * n + 10 < 2 ^ w) :
    WP w (cycTail t a) (fun c τ => c ≤ 1000 * n + 1000 ∧
      τ.arr (a + 1035) = outPref (pickOf rk cs) (cs.map (rotR rk))
        (cs.map fun c => rotR rk c.reverse) Tr (cycOrder (chosenWords rk cs)) cs.length) ρ := by
  set F := wfam rk cs with hF
  set C := cs.length with hCdef
  set P := cs.flatten.length with hPdef
  have hFl : F.length = 2 * C := CycPick.length_wfam
  have hFf : F.flatten.length = 2 * P := by
    rw [← offs_length, hFl, CycWords.offs_wfam_even rk le_rfl, offs_length]
  have hM : ∀ l ∈ F, ∀ x ∈ l, x < n := by
    intro l hl x hx
    simp only [hF, wfam, List.mem_flatMap, wpair, List.mem_cons, List.not_mem_nil, or_false] at hl
    obtain ⟨c, hc, rfl | rfl⟩ := hl <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx <;>
      simp only [rotR, List.mem_rotate, List.mem_reverse] at hv <;> exact ((hcs c hc).2 v hv).2.1
  rw [cycTail, wp_scope]
  refine ⟨hl 1114 le_rfl (by omega), by rw [h71]; omega, ?_⟩
  set ρ1 := ρ.alloc (a + 1114) (ρ.var (t + 2971)) with hρ1
  rw [wp_seq]
  refine (listRankBody_wp (ls := F) (M := n) hM (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (fun B hB hB' => by
      simp only [hρ1, HState.alloc_live, List.mem_cons, not_or]
      exact ⟨by omega, hl (B - a) (by omega) (by omega) |> fun h => by
        rwa [show a + (B - a) = B by omega] at h⟩)
    (by simp only [hρ1, HState.used_alloc _ (hl 1114 le_rfl (by omega)), h71, hFl, hFf]; omega)
    (by simp [hρ1, h71, hFl]) (by simp [hρ1, h70, hFf]) (by simp [hρ1, hn])
    (by simp [hρ1, aWO, hFl]) (by simp [hρ1, aWW]) (by simp [hρ1, h71, hFl])).mono ?_
  rintro c1 τ1 ⟨hc1, hRES, hK1, hl1, hu1⟩
  have hlive : ∀ i, 1115 ≤ i → i ≤ 1199 → a + i ∉ τ1.live := fun i h h' => by
    rw [hl1]; simp only [hρ1, HState.alloc_live, List.mem_cons, not_or]
    exact ⟨by omega, hl i (by omega) (by omega)⟩
  have v1 : ∀ x, ¬ (t + 3000 ≤ x ∧ x ≤ t + 3000 + 19) → τ1.var x = ρ.var x := fun x hx => by
    rw [hK1.var x hx]; simp [hρ1]
  have r1 : ∀ X, X ≠ a + 1114 → ¬ (a + 1200 ≤ X ∧ X ≤ a + 1200 + 19) → τ1.arr X = ρ.arr X :=
    fun X h h' => by
      rw [hK1.arr X (by rintro (h'' | h'') <;> contradiction)]; simp [hρ1, h]
  have hu1' : τ1.used = ρ.used + 2 * C := by
    rw [hu1, hρ1, HState.used_alloc _ (hl 1114 le_rfl (by omega)), h71]
  have hτC : τ1.var (t + 2949) = C := by rw [v1 _ (by omega), hNC]
  have hτ4 : τ1.var (t + 4) = 1 := by rw [v1 _ (by omega), h1]
  have hτ71 : τ1.var (t + 2971) = 2 * C := by rw [v1 _ (by omega), h71]
  rw [wp_scope, wp_scope]
  refine ⟨hlive 1115 le_rfl (by omega), by rw [hu1', hτC]; omega, ?_, ?_, ?_⟩
  · simp only [HState.alloc_live, List.mem_cons, not_or]
    exact ⟨by omega, hlive 1116 (by omega) (by omega)⟩
  · rw [HState.used_alloc _ (hlive 1115 le_rfl (by omega))]; simp only [HState.alloc_var, hτC]
    omega
  set ρ2 := (τ1.alloc (a + 1115) (τ1.var (t + 2949))).alloc (a + 1116)
    ((τ1.alloc (a + 1115) (τ1.var (t + 2949))).var (t + 2949)) with hρ2
  rw [wp_seq]
  refine (keysProg_wp (C := C) (g := lsRank F) (σ := ρ2) (by simp) (by simp [hρ2, hRES, hFl])
    (by simp [hρ2, hτC]) (by simp [hρ2, hτC]) (fun i hi => by
      have := rankBy_lt_length (key := fun j => Lists.shortlexKey (F.getD j []))
        (l := List.range F.length) (List.mem_range.2 (hFl ▸ hi))
      simp only [lsRank, List.length_range] at this ⊢
      omega) (by simp [hρ2, hτC]) (by simp [hρ2, hτ4])
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega) (by omega)).mono ?_
  rintro c2 τ2 ⟨hc2, hPK, hKY, hK2, hl2, hu2⟩
  have v2 : ∀ x, ¬ (t + 3020 ≤ x ∧ x ≤ t + 3020 + 8) → τ2.var x = τ1.var x := fun x hx => by
    rw [hK2.var x hx]; simp [hρ2]
  have hl2' : τ2.live = (a + 1116) :: (a + 1115) :: τ1.live := by rw [hl2]; simp [hρ2]
  have hn16 : a + 1116 ∉ (τ1.alloc (a + 1115) (τ1.var (t + 2949))).live := by
    simp only [HState.alloc_live, List.mem_cons, not_or]
    exact ⟨by omega, hlive 1116 (by omega) (by omega)⟩
  have hu2' : τ2.used = ρ.used + 4 * C := by
    rw [hu2, hρ2, HState.used_alloc _ hn16, HState.used_alloc _ (hlive 1115 le_rfl (by omega))]
    simp only [HState.alloc_var, hτC, hu1']
    omega
  have hkl : ∀ i < C, i < C ∧ keyOf rk cs i < 2 * C := fun i hi => ⟨hi, CycPick.keyOf_lt hi⟩
  have hlv3 : ∀ i, 1130 ≤ i → i ≤ 1132 → a + i ∉ τ2.live := fun i h h' => by
    rw [hl2']; simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, hlive i (by omega) (by omega)⟩
  refine sortIdxProg_wp (m := C) (N := C) (K := 2 * C) (key := keyOf rk cs) hkl (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [hu2']; omega) (hlv3 1130 le_rfl (by omega)) (hlv3 1132 (by omega) le_rfl)
    (hlv3 1131 (by omega) (by omega)) (by rw [v2 _ (by omega), hτC])
    (by rw [v2 _ (by omega), hτ71]) (by rw [hKY]; rfl) fun τ3 h3 => ?_
  have ar : ∀ i, i < 1114 → τ3.arr (a + i) = ρ.arr (a + i) := fun i hi => by
    rw [h3.keeps.arr _ (by rintro (h | h | h) <;> omega),
      hK2.arr _ (by rintro (h | h) <;> omega), hρ2]
    simp only [HState.alloc_arr, show a + i ≠ a + 1116 by omega,
      show a + i ≠ a + 1115 by omega, ↓reduceIte]
    exact r1 _ (by omega) (by omega)
  have v3 : ∀ x, x < t + 2990 → τ3.var x = ρ.var x := fun x hx => by
    rw [h3.keeps.var x (by unfold Scratch; omega), v2 x (by omega), v1 x (by omega)]
  have hl3 : ∀ X, X ∈ ρ.live → X ∈ τ3.live := fun X hX => by
    rw [h3.live, hl2']; simp [hl1, hρ1, hX]
  have hord := cycOrder_perm (rk := rk) (cs := cs)
  have hORD : τ3.arr (a + 1132) = cycOrder (chosenWords rk cs) := by
    rw [h3.out, CycPick.sortIdx_keyOf]
  have hPICK : τ3.arr (a + 1115) = tab C fun i => if pickOf rk cs i then 1 else 0 := by
    rw [h3.keeps.arr _ (by rintro (h | h | h) <;> omega), hPK]
    exact tab_congr fun i _ => by simp only [pickOf, decide_eq_true_eq]; rfl
  have hrl : ∀ c, (rotR rk c).length = c.length := fun c => by simp [rotR]
  have hrl' : ∀ c : List ℕ, (rotR rk c.reverse).length = c.length := fun c => by simp [rotR]
  have hX1 : ∀ i < C, (cs.map (rotR rk)).getD i [] = rotR rk (cs.getD i []) := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi]
  have hX2 : ∀ i < C, (cs.map fun c => rotR rk c.reverse).getD i [] =
      rotR rk (cs.getD i []).reverse := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi]
  have hmem : ∀ i < C, ∀ v ∈ outSel (pickOf rk cs) (cs.map (rotR rk))
      (cs.map fun c => rotR rk c.reverse) i, v ∈ cs.getD i [] := fun i hi v hv => by
    rw [outSel, hX1 i hi, hX2 i hi] at hv
    split_ifs at hv <;> simpa [rotR] using hv
  have hci : ∀ i < C, cs.getD i [] ∈ cs := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hRDl : ((cs.map (rotR rk)).flatten).length = P ∧
      ((cs.map fun c => rotR rk c.reverse).flatten).length = P := by
    simp [P, List.length_flatten, List.map_map, Function.comp_def, rotR]
  have hofs : ∀ i, offs cs i ≤ P := fun i => by
    have := List.sum_take_add_sum_drop (cs.map List.length) i
    rw [offs, hPdef, List.length_flatten]
    omega
  have hCOFF : ∀ i ≤ C, i < (τ3.arr (a + 1109)).length ∧
      (τ3.arr (a + 1109))[i]?.getD 0 = offs cs i := fun i hi => by
    rw [ar 1109 (by omega)]
    refine ⟨by omega, ?_⟩
    rw [← List.getElem?_take_of_lt (show i < C + 1 by omega), aCO, getD_tab _ (by omega)]
  refine (outProg_wp (V := t + 3040) (NC := t + 2949) (T := t + 3060) (one := t + 4)
    (ORD := a + 1132) (COFF := a + 1109) (PICK := a + 1115) (RD1 := a + 1110) (RD2 := a + 1111)
    (CH := a + 1104) (EN := a + 1103) (STK := a + 1105) (OUT := a + 1035) (C := C) (K := K)
    (Tr := Tr) (D := D) (L := L) (E := E) (ord := cycOrder (chosenWords rk cs))
    (pk := pickOf rk cs) (X1 := cs.map (rotR rk)) (X2 := cs.map fun c => rotR rk c.reverse)
    (of := offs cs) (σ := τ3) (by simp) hK (by rw [ar 1104 (by omega), aCH])
    (by rw [ar 1103 (by omega), aEN]) hTr hORD (by rw [hord.length_eq, List.length_range])
    (fun i hi => List.mem_range.1 (hord.mem_iff.1 hi)) hCOFF hPICK ?_
    (fun i hi v hv => ((hcs _ (hci i hi)).2 v (hmem i hi v hv)).2.2)
    (by rw [ar 1035 (by omega), aOUT])
    (fun i hi v hv => by rw [ar 1105 (by omega), aSTK]; exact hTrl _ (hci i hi) v (hmem i hi v hv))
    (by rw [ar 1035 (by omega), ar 1105 (by omega), aSTK]; omega)
    (by rw [ar 1110 (by omega), ar 1111 (by omega), aR1, aR2, hRDl.1, hRDl.2]; omega)
    (fun i _ => by have := hofs i; omega) (hl3 _ hSl) (by rw [v3 _ (by omega), h1])
    (by rw [v3 _ (by omega), hNC]) (by simp only [outWin]; omega) (by simp only [outWin]; omega)
    (by omega)).mono ?_
  · intro i hi
    rw [outSel]
    by_cases hp : pickOf rk cs i = true
    · simp only [hp, ↓reduceIte, hX1 i hi]
      rw [ar 1110 (by omega), aR1]
      exact CycData.blk_flatten hrl hi
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, hX2 i hi]
      rw [ar 1111 (by omega), aR2]
      exact CycData.blk_flatten (f := fun c => rotR rk c.reverse) hrl' hi
  · rintro c τ4 ⟨hc, hO⟩
    have hOl : (τ4.arr (a + 1035)).length = (outPref (pickOf rk cs) (cs.map (rotR rk))
        (cs.map fun c => rotR rk c.reverse) Tr (cycOrder (chosenWords rk cs)) C).length := by
      rw [hO.outl, ar 1035 (by omega), aOUT]
    have hflat : ((cycOrder (chosenWords rk cs)).map (outSel (pickOf rk cs) (cs.map (rotR rk))
        (cs.map fun c => rotR rk c.reverse))).flatten.length ≤ n := by
      refine le_trans (CycDfs.length_le_flatMap (Tr := Tr) _ fun v hv => ?_) ?_
      · obtain ⟨l, hl', hv'⟩ := List.mem_flatten.1 hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl'
        have hi' := List.mem_range.1 (hord.mem_iff.1 hi)
        rw [hTr v ((hcs _ (hci i hi')).2 v (hmem i hi' v hv')).2.2]
        simp
      · have h' : (τ4.arr (a + 1035)).length ≤ n := by
          rw [hO.outl, ar 1035 (by omega)]; exact aOUTn
        rw [outPref, List.take_of_length_le (by rw [hord.length_eq, List.length_range])] at hOl
        omega
    refine ⟨?_, ?_⟩
    · simp only [HState.alloc_var, hτC, h71]
      have := aOUTn
      rw [aOUT] at this
      omega
    · simp only [HState.free_arr, show a + 1035 ≠ a + 1131 by omega,
        show a + 1035 ≠ a + 1132 by omega, show a + 1035 ≠ a + 1130 by omega,
        show a + 1035 ≠ a + 1116 by omega, show a + 1035 ≠ a + 1115 by omega,
        show a + 1035 ≠ a + 1114 by omega, ↓reduceIte]
      rw [← hO.out, List.take_of_length_le (le_of_eq hOl)]

end GraphLinear.KernelMachine
