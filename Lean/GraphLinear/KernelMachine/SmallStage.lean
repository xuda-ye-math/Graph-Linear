import GraphLinear.KernelMachine.Cells
import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.SmallWork

/-!
# The kernel procedure on the machine: the small relation

The stage `small` (`kernel prop::completion` step 3). Its program `smallP` allocates the array
`1027` of the vertex colours (`u` cells) and the array `1028` of the pair colours (`u²` cells,
initially `0`), then runs in scratch arrays (`smallWork_wp`): the inverse `1100` of the list of
the ambiguous vertices, the keys of the events, the pair colours, the radix sort of the events
and the list ranks of the lists of the ambiguous vertices (`keysPart_wp`). It spends at most
`1300 (n + m + 1) + u² + 2 u + 3` operations (`small_spec`).
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input Structured Decomp HEGraph Kernel Routines Scatter

namespace Small

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ} {ℓ : ℕ}

/-- The scratch part of the stage `small`: the constants `0`, `1`, `u + A`, `u + 1` and
`#named + 1` into `2591, 2596, 2592, 2593, 2594`, the inverse `1100` of the list `1020`, the
keys `1101`, `1102`, then `keysPart`. -/
def smallWork (t a : ℕ) : Stmt :=
  .seq (.const (t + 2591) 0) <| .seq (.const (t + 2596) 1) <|
  .seq (.alu .add (t + 2592) (t + 1800) (t + 1000)) <|
  .seq (.alu .add (t + 2593) (t + 1800) (t + 2596)) <|
  .seq (.alu .add (t + 2594) (t + 1802) (t + 2596)) <|
  .scope (a + 1100) t <|
  .seq (forLoop (t + 2520) (t + 1800) (t + 2521) (t + 2596)
    (invertBody (t + 2520) (t + 2522) (a + 1020) (a + 1100))) <|
  .scope (a + 1101) (t + 2592) <| .scope (a + 1102) (t + 2592) <| keysPart t a

/-- **The scratch part of the stage `small`**, in at most `800 n + 620 A + 600` operations for
`A` kernel arcs. -/
theorem smallWork_wp (hR : Peel.IsRowsOf G R) {t a w : ℕ} {σ : HState}
    (vn : σ.var t = n) (v4 : σ.var (t + 4) = 1) (vA : σ.var (t + 1000) = (arcs G R).length)
    (vq : σ.var (t + 1800) = numAmbiguous G ℓ)
    (vnn : σ.var (t + 1802) = (namedList G ℓ).length)
    (h05 : σ.arr (a + 1005) = tab (arcs G R).length (tl G R))
    (h06 : σ.arr (a + 1006) = tab (arcs G R).length (hd G R))
    (h16 : σ.arr (a + 1016) = tab n (ch G ℓ)) (h17 : σ.arr (a + 1017) = tab n (fl G ℓ))
    (h18 : σ.arr (a + 1018) = tab n (np G ℓ))
    (h20 : σ.arr (a + 1020) = tab (numAmbiguous G ℓ) (qn G ℓ))
    (h22 : σ.arr (a + 1022) = tab n (cr G))
    (h26 : σ.arr (a + 1026) = tab (arcs G R).length (rr G R))
    (h27 : (σ.arr (a + 1027)).length = numAmbiguous G ℓ)
    (h28 : σ.arr (a + 1028) = tab (numAmbiguous G ℓ * numAmbiguous G ℓ) fun _ => 0)
    (hdead : ∀ B, a + 1100 ≤ B → B < a + 1140 → B ∉ σ.live)
    (hcap : σ.used + 130 * (n + (arcs G R).length + 1) < 2 ^ w)
    (hw : 8 * (n + (arcs G R).length + 1) < 2 ^ w)
    (huu : numAmbiguous G ℓ * numAmbiguous G ℓ < 2 ^ w) :
    WP w (smallWork t a) (fun c τ => c ≤ 800 * n + 620 * (arcs G R).length + 600 ∧
      τ.arr (a + 1027) = List.ofFn (qInst G ℓ).vc ∧ τ.arr (a + 1028) = pcMat (qInst G ℓ) ∧
      Keeps (fun x => t + 2500 ≤ x ∧ x < t + 2600)
        (fun B => B = a + 1027 ∨ B = a + 1028 ∨ a + 1100 ≤ B ∧ B < a + 1140) σ τ ∧
      τ.live = σ.live) σ := by
  have hun : numAmbiguous G ℓ ≤ n := numAmbiguous_le G ℓ
  have hnn : (namedList G ℓ).length ≤ n := namedList_length_le
  have d0 := hdead (a + 1100) le_rfl (by omega)
  unfold smallWork
  wp_simp [vq, vA, vnn, vn, d0]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  refine (invertLoop_wp (i := t + 2520) (lim := t + 1800) (fl := t + 2521) (one := t + 2596)
    (x := t + 2522) (S := a + 1020) (D := a + 1100) (N := numAmbiguous G ℓ) (B := n)
    (s := qn G ℓ) (g := fun _ => 0) (h := pq G ℓ) (by simp) (by omega) (by simp [vq]) (by simp)
    (by simp [h20]) (by simp [replicate_eq_tab]) (fun k hk => by rw [qn_eq hk]; exact Fin.is_lt _)
    (fun k hk => pq_qn hk) (by omega)).mono fun c1 ρ1 ⟨hc1, hD1, kp1, hl1, hu1⟩ => ?_
  have hPQ : ρ1.arr (a + 1100) = tab n (pq G ℓ) := hD1.trans pq_tab
  have K1 : Keeps (fun x => t + 2500 ≤ x ∧ x < t + 2600) (fun B => B = a + 1100) σ ρ1 :=
    ((((((((Keeps.refl (V := fun x => t + 2500 ≤ x ∧ x < t + 2600)
      (A := fun B => B = a + 1100) σ).setVar (x := t + 2591) ⟨by omega, by omega⟩ _).setVar
      (x := t + 2596) ⟨by omega, by omega⟩ _).setVar (x := t + 2592) ⟨by omega, by omega⟩ _).setVar
      (x := t + 2593) ⟨by omega, by omega⟩ _).setVar (x := t + 2594) ⟨by omega, by omega⟩ _).alloc
      (B := a + 1100) rfl _).trans (kp1.mono (fun x h => by omega) fun B h => h))
  have c0 : ρ1.var (t + 2591) = 0 := by
    rw [kp1.var _ (by omega)]
    simp
  have cc1 : ρ1.var (t + 2596) = 1 := by
    rw [kp1.var _ (by omega)]
    simp
  have cN : ρ1.var (t + 2592) = numAmbiguous G ℓ + (arcs G R).length := by
    rw [kp1.var _ (by omega)]
    simp
  have cU : ρ1.var (t + 2593) = numAmbiguous G ℓ + 1 := by
    rw [kp1.var _ (by omega)]
    simp
  have cK : ρ1.var (t + 2594) = (namedList G ℓ).length + 1 := by
    rw [kp1.var _ (by omega)]
    simp
  have hl1' : ρ1.live = (a + 1100) :: σ.live := by simp [hl1]
  have hu1' : ρ1.used = σ.used + n := by
    rw [hu1, HState.used_alloc _ (by simpa using d0)]
    simp
  have d1 : a + 1101 ∉ ρ1.live := by
    rw [hl1']
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, hdead _ (by omega) (by omega)⟩
  have d2 : a + 1102 ∉ ρ1.live := by
    rw [hl1']
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, hdead _ (by omega) (by omega)⟩
  rw [cN, HState.used_alloc _ d1, hu1']
  refine ⟨d1, by omega, by simp [d2], by omega, ?_⟩
  have ka : ∀ B, B ≠ a + 1100 → ρ1.arr B = σ.arr B := fun B h => K1.arr B h
  refine (keysPart_wp hR (t := t) (a := a) (by simpa using c0) (by simpa using cc1)
    (by simpa using cN) (by simpa using cU) (by simpa using cK)
    (by simpa [K1.var t (by omega)] using vn) (by simpa [K1.var (t + 4) (by omega)] using v4)
    (by simpa [K1.var (t + 1000) (by omega)] using vA)
    (by simpa [K1.var (t + 1800) (by omega)] using vq)
    (by simp [ka _ (by omega : a + 1005 ≠ a + 1100), h05])
    (by simp [ka _ (by omega : a + 1006 ≠ a + 1100), h06])
    (by simp [ka _ (by omega : a + 1016 ≠ a + 1100), h16])
    (by simp [ka _ (by omega : a + 1017 ≠ a + 1100), h17])
    (by simp [ka _ (by omega : a + 1018 ≠ a + 1100), h18])
    (by simp [ka _ (by omega : a + 1020 ≠ a + 1100), h20])
    (by simp [ka _ (by omega : a + 1022 ≠ a + 1100), h22])
    (by simp [ka _ (by omega : a + 1026 ≠ a + 1100), h26])
    (by simp [ka _ (by omega : a + 1027 ≠ a + 1100), h27])
    (by simp [ka _ (by omega : a + 1028 ≠ a + 1100), h28]) (by simp [hPQ])
    (by simp [replicate_eq_tab]) (by simp [replicate_eq_tab])
    (fun B h1 h2 => by
      simp only [HState.alloc_live, hl1', List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, hdead B (by omega) h2⟩)
    (by rw [HState.used_alloc _ (by simp [d2]), HState.used_alloc _ d1, hu1']; omega) hw
    huu).mono fun c τ ⟨hc, h27', h28', kτ, hlτ⟩ => ?_
  have K : Keeps (fun x => t + 2500 ≤ x ∧ x < t + 2600)
      (fun B => B = a + 1027 ∨ B = a + 1028 ∨ a + 1100 ≤ B ∧ B < a + 1140) σ τ :=
    (((K1.mono (fun x h => h) fun B h => by omega).alloc (B := a + 1101) (by omega) _).alloc
      (B := a + 1102) (by omega) _).trans (kτ.mono (fun x h => h) fun B h => by omega)
  refine ⟨by omega, by simp [h27'], by simp [h28'],
    ((K.free (B := a + 1102) (by omega)).free (B := a + 1101) (by omega)).free (B := a + 1100)
      (by omega), by simp [hlτ, hl1']⟩
end Small

open GraphLinear.KernelMachine.Small

/-- The program of the stage `small`: the variable `2590` receives `u²`, the arrays `1027`
(`u` cells) and `1028` (`u²` cells) are allocated, and the scratch part `smallWork` fills
them. -/
def smallP (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.alu .mul (t + 2590) (t + 1800) (t + 1800)) <|
  .scope (a + 1027) (t + 1800) <| .scope (a + 1028) (t + 2590) <|
  .seq (smallWork t a) k

/-- The contract of the stage `small`. -/
theorem small_spec (R : Procs) (hR : R.small = smallP) :
    StageSpec (fun G _ es ℓ _ t a => small G es ℓ R t a) fun G _ ℓ => KernelAccepts G ℓ := by
  intro n G _ es ℓ U loc t a w hes _ hw _ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, -⟩ := hp
  have hG : Peel.IsRowsOf G (rows es) := Peel.isRowsOf_row_half hes
  have hA2 := Cells.arcs_length_le_two_mul G es
  have hun := numAmbiguous_le G ℓ
  have h05 : σ.arr (a + 1005) = tab (arcs G (rows es)).length (tl G (rows es)) :=
    (hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [small, smallShape])).trans
      (atab_eq_tab _)
  have h06 : σ.arr (a + 1006) = tab (arcs G (rows es)).length (hd G (rows es)) :=
    (hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [small, smallShape])).trans
      (atab_eq_tab _)
  have h16 : σ.arr (a + 1016) = tab n (ch G ℓ) :=
    (hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [small, smallShape])).trans
      (ktab_eq_tab' _)
  have h17 : σ.arr (a + 1017) = tab n (fl G ℓ) :=
    (hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [small, smallShape])).trans
      (ktab_eq_tab' _)
  have h18 : σ.arr (a + 1018) = tab n (np G ℓ) :=
    (hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [small, smallShape])).trans
      (ktab_eq_tab' _)
  have h20 : σ.arr (a + 1020) = tab (numAmbiguous G ℓ) (qn G ℓ) :=
    (hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [small, smallShape])).trans
      klist_eq_tab'
  have h22 : σ.arr (a + 1022) = tab n (cr G) :=
    (hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [small, smallShape])).trans
      (ofFn_eq_tab _)
  have h26 : σ.arr (a + 1026) = tab (arcs G (rows es)).length (rr G (rows es)) :=
    (hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [small, smallShape])).trans
      (atab_eq_tab _)
  have hn : σ.var t = n :=
    hH.var_eq (x := 0) (by unfold VL; mem_tac) (by simp [small, smallShape])
  have h1 : σ.var (t + 4) = 1 :=
    hH.var_eq (x := 4) (by unfold VL; mem_tac) (by simp [small, smallShape])
  have hAv : σ.var (t + 1000) = (arcs G (rows es)).length :=
    hH.var_eq (x := 1000) (by unfold VL; mem_tac) (by simp [small, smallShape])
  have hu : σ.var (t + 1800) = numAmbiguous G ℓ :=
    hH.var_eq (x := 1800) (by unfold VL; mem_tac) (by simp [small, smallShape])
  have hnn : σ.var (t + 1802) = (namedList G ℓ).length :=
    hH.var_eq (x := 1802) (by unfold VL; mem_tac) (by simp [small, smallShape])
  have d27 : a + 1027 ∉ σ.live :=
    hdead _ ⟨1027, Or.inr (by simp [small, smallShape]), rfl⟩
  have d28 : a + 1028 ∉ σ.live :=
    hdead _ ⟨1028, Or.inr (by simp [small, smallShape]), rfl⟩
  have dsc : ∀ B, a + 1100 ≤ B → B < a + 1140 → B ∉ σ.live := fun B h1 h2 =>
    hdead _ ⟨B - a, Or.inl (by simp [small, smallShape, sc]; omega), by omega⟩
  have hcap' : σ.used + (512 * (n + es.length + 1) + 2 * (numAmbiguous G ℓ + 1) ^ 2) <
      2 ^ w := hcap
  have hsq : (numAmbiguous G ℓ + 1) ^ 2 = numAmbiguous G ℓ * numAmbiguous G ℓ +
      2 * numAmbiguous G ℓ + 1 := by ring
  change WP w (R.small t a k) _ σ
  rw [hR, smallP]
  wp_simp [hu, d27]
  rw [HState.used_alloc _ (by simpa using d27)]
  refine ⟨by nlinarith, by omega, d28, by simp; nlinarith, ?_⟩
  refine (smallWork_wp hG (ℓ := ℓ) (t := t) (a := a) (by simpa using hn) (by simpa using h1)
    (by simpa using hAv) (by simpa using hu) (by simpa using hnn) (by simpa using h05)
    (by simpa using h06) (by simpa using h16) (by simpa using h17) (by simpa using h18)
    (by simpa using h20) (by simpa using h22) (by simpa using h26) (by simp)
    (by simp [replicate_eq_tab])
    (fun B h1 h2 => by
      simp only [HState.alloc_live, HState.setVar_live, List.mem_cons, not_or]
      exact ⟨by omega, by omega, dsc B h1 h2⟩)
    (by
      rw [HState.used_alloc _ (by simpa using d28), HState.used_alloc _ (by simpa using d27)]
      simp only [HState.used_setVar]
      nlinarith)
    (by omega) (by nlinarith)).mono fun c ρ ⟨hc, h27', h28', kρ, hlρ⟩ => ?_
  have hA : ∀ B, B = a + 1027 ∨ B = a + 1028 ∨ a + 1100 ≤ B ∧ B < a + 1140 →
      (small G es ℓ R t a).arrs a B := by
    rintro B (rfl | rfl | ⟨h1, h2⟩)
    · exact ⟨1027, Or.inr (by simp [small, smallShape]), rfl⟩
    · exact ⟨1028, Or.inr (by simp [small, smallShape]), rfl⟩
    · exact ⟨B - a, Or.inl (by simp [small, smallShape, sc]; omega), by omega⟩
  have ka : ∀ B, ¬ (small G es ℓ R t a).arrs a B → ρ.arr B = σ.arr B := fun B hB => by
    have e27 : B ≠ a + 1027 := fun h => hB (hA B (Or.inl h))
    have e28 : B ≠ a + 1028 := fun h => hB (hA B (Or.inr (Or.inl h)))
    rw [kρ.arr B (fun h => hB (hA B h))]
    simp [e27, e28]
  have kv : ∀ x, ¬ win t 2500 2600 x → ρ.var x = σ.var x := fun x hx => by
    rw [kρ.var x hx]
    simp only [win] at hx
    simp [show x ≠ t + 2590 by omega]
  have hlρ' : ρ.live = (a + 1028) :: (a + 1027) :: σ.live := by simp [hlρ]
  have hus : ρ.used = σ.used + (numAmbiguous G ℓ + numAmbiguous G ℓ * numAmbiguous G ℓ) := by
    simp only [HState.used, hlρ', usedOf_cons, h27', h28', List.length_ofFn, pcMat, length_tab]
    rw [usedOf_congr fun B hB => by rw [ka B fun h => hdead B h hB]]
    omega
  refine (hk (fun h => h) ρ ⟨⟨fun p hp hi => ?_, fun p hp hx => ?_⟩, ?_, ?_⟩).mono
    fun c' τ' hq => hQ _ _ _ ?_ (by simpa using hq)
  · have hi' : p.1 = 1027 ∨ p.1 = 1028 := by simpa [small, smallShape] using hi
    rcases hi' with hi' | hi'
    · have hq : is 1027 (List.ofFn (qInst G ℓ).vc) ∈ FL G es ℓ loc :=
        mem_FLK (by unfold FLK; mem_tac)
      obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp hq hi'
      exact h27'
    · have hq : is 1028 (pcMat (qInst G ℓ)) ∈ FL G es ℓ loc :=
        mem_FLK (by unfold FLK; mem_tac)
      obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp hq hi'
      exact h28'
  · simp [small, smallShape] at hx
  · rw [kρ.inp]
    simp
  · refine ⟨kv, ka, by simp [hlρ, small, smallShape, Shape.new], hus, ?_, ?_, ?_⟩
    · rw [kρ.out]
      simp
    · rw [kρ.tape]
      simp
    · rw [kρ.head]
      simp
  · change _ ≤ 3000 * (n + es.length + 1) + 20 * (numAmbiguous G ℓ + 1) ^ 2 + c'
    omega
end GraphLinear.KernelMachine
