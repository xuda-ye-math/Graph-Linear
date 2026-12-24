import GraphLinear.KernelMachine.SmallPairs
import GraphLinear.KernelMachine.SmallRank
import GraphLinear.Routines.Radix

/-!
# The small relation on the machine: the keys, the pair colours and the sort

The middle of the stage `small` (`keysPart_wp`), on the inverse `1100` of the list of the
ambiguous vertices: the keys `1101`, `1102` of the events (`iotaLoop_wp`, `arcKeyLoop_wp`), the
pair colours `1028` (`pairLoop_wp`), the radix sort of the events by their keys
(`radix2Prog_wp`) and, on the sorted events, the vertex colours (`rankPart_wp`).
-/

namespace GraphLinear.KernelMachine.Small

open Finset Machine Structured Decomp HEGraph Kernel Routines SmallList Scatter

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ} {ℓ : ℕ}

theorem np_le (v : ℕ) : np G ℓ v ≤ n := by
  unfold np at0
  cases h : (ktab G (namedPos G ℓ))[v]? with
  | none => simp
  | some x =>
    have hx := List.mem_of_getElem? h
    simp only [ktab, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    simp only [Option.getD_some, onKernel]
    split_ifs
    · simp only [Option.getD_some, namedPos, Rank.rankIn]
      exact (card_filter_le _ _).trans (card_image_le.trans ((card_le_univ _).trans
        card_kVert_le_n))
    · simp

theorem tl_lt {j : ℕ} (hj : j < (arcs G R).length) : tl G R j < n := by
  rw [tl_eq hj]
  exact Fin.is_lt _

theorem hd_lt {j : ℕ} (hj : j < (arcs G R).length) : hd G R j < n := by
  rw [hd_eq hj]
  exact Fin.is_lt _

theorem namedList_length_le : (namedList G ℓ).length ≤ n := by
  rw [← card_named]
  exact (card_le_univ _).trans card_kVert_le_n

/-- The constant `1` into `2502`, the number in `N` into `2503` and the number of ambiguous
vertices into `2504`, the variables of the loops. -/
def setW (t N : ℕ) : Stmt :=
  .seq (.alu .add (t + 2502) (t + 2596) (t + 2591)) <|
  .seq (.alu .add (t + 2503) N (t + 2591)) (.alu .add (t + 2504) (t + 1800) (t + 2591))

/-- The keys of the events, the pair colours, the radix sort and the vertex colours. -/
def keysPart (t a : ℕ) : Stmt :=
  .seq (setW t (t + 1800)) <|
  .seq (forLoop (t + 2500) (t + 2503) (t + 2501) (t + 2502) (iotaBody (t + 2500) (a + 1101))) <|
  .seq (setW t (t + 1000)) <|
  .seq (forLoop (t + 2500) (t + 2503) (t + 2501) (t + 2502)
    (arcKeyBody (t + 2500) (a + 1005) (a + 1006) (a + 1017) (a + 1100) (a + 1018) (a + 1101)
      (a + 1102))) <|
  .seq (setW t (t + 1000)) <|
  .seq (forLoop (t + 2500) (t + 2503) (t + 2501) (t + 2502)
    (pairBody (t + 2500) (a + 1005) (a + 1006) (a + 1017) (a + 1100) (a + 1026) (a + 1028))) <|
  .seq (setW t (t + 1000)) <|
  radix2Prog (t + 2540) (t + 2592) (t + 2593) (t + 2594) (a + 1101) (a + 1102) (a + 1103)
    (a + 1104) (a + 1105) (a + 1106) (a + 1107) (rankPart t a)

/-- **The middle of the stage `small`**, in at most `760 n + 600 A + 500` operations for `A`
kernel arcs. -/
theorem keysPart_wp (hR : Peel.IsRowsOf G R) {t a w : ℕ} {σ : HState}
    (v0 : σ.var (t + 2591) = 0) (v1 : σ.var (t + 2596) = 1)
    (vN : σ.var (t + 2592) = numAmbiguous G ℓ + (arcs G R).length)
    (vU : σ.var (t + 2593) = numAmbiguous G ℓ + 1)
    (vK : σ.var (t + 2594) = (namedList G ℓ).length + 1) (vn : σ.var t = n)
    (v4 : σ.var (t + 4) = 1) (vA : σ.var (t + 1000) = (arcs G R).length)
    (vq : σ.var (t + 1800) = numAmbiguous G ℓ)
    (h05 : σ.arr (a + 1005) = tab (arcs G R).length (tl G R))
    (h06 : σ.arr (a + 1006) = tab (arcs G R).length (hd G R))
    (h16 : σ.arr (a + 1016) = tab n (ch G ℓ)) (h17 : σ.arr (a + 1017) = tab n (fl G ℓ))
    (h18 : σ.arr (a + 1018) = tab n (np G ℓ))
    (h20 : σ.arr (a + 1020) = tab (numAmbiguous G ℓ) (qn G ℓ))
    (h22 : σ.arr (a + 1022) = tab n (cr G))
    (h26 : σ.arr (a + 1026) = tab (arcs G R).length (rr G R))
    (h27 : (σ.arr (a + 1027)).length = numAmbiguous G ℓ)
    (h28 : σ.arr (a + 1028) = tab (numAmbiguous G ℓ * numAmbiguous G ℓ) fun _ => 0)
    (hPQ : σ.arr (a + 1100) = tab n (pq G ℓ))
    (hK1 : σ.arr (a + 1101) = tab (numAmbiguous G ℓ + (arcs G R).length) fun _ => 0)
    (hK2 : σ.arr (a + 1102) = tab (numAmbiguous G ℓ + (arcs G R).length) fun _ => 0)
    (hdead : ∀ B, a + 1103 ≤ B → B < a + 1140 → B ∉ σ.live)
    (hcap : σ.used + 120 * (n + (arcs G R).length + 1) < 2 ^ w)
    (hw : 8 * (n + (arcs G R).length + 1) < 2 ^ w)
    (huu : numAmbiguous G ℓ * numAmbiguous G ℓ < 2 ^ w) :
    WP w (keysPart t a) (fun c τ => c ≤ 760 * n + 600 * (arcs G R).length + 500 ∧
      τ.arr (a + 1027) = List.ofFn (qInst G ℓ).vc ∧ τ.arr (a + 1028) = pcMat (qInst G ℓ) ∧
      Keeps (fun x => t + 2500 ≤ x ∧ x < t + 2600)
        (fun B => B = a + 1027 ∨ B = a + 1028 ∨ a + 1101 ≤ B ∧ B < a + 1140) σ τ ∧
      τ.live = σ.live) σ := by
  have hun : numAmbiguous G ℓ ≤ n := numAmbiguous_le G ℓ
  have hnn : (namedList G ℓ).length ≤ n := namedList_length_le
  unfold keysPart setW
  wp_simp [v0, v1, vq]
  refine ⟨by omega, by omega, by omega, ?_⟩
  -- the keys of the vertex events
  refine (iotaLoop_wp (b := t + 2500) (K := a + 1101) (N := numAmbiguous G ℓ)
    (M := numAmbiguous G ℓ + (arcs G R).length) (g := fun _ => 0) (by simp) (by simp)
    (by simp [hK1]) (by omega) (by omega)).mono fun c2 ρ2 ⟨hc2, hK12, kp2, hl2, hu2⟩ => ?_
  have K2 : Keeps (W20 (t + 2500)) (fun B => B = a + 1101) σ ρ2 :=
    ((((Keeps.refl σ).setVar (x := t + 2502) ⟨by omega, by omega⟩ _).setVar
      (x := t + 2503) ⟨by omega, by omega⟩ _).setVar (x := t + 2504) ⟨by omega, by omega⟩ _).trans
      kp2
  have e2 : ∀ x, ¬ W20 (t + 2500) x → ρ2.var x = σ.var x := fun x hx => K2.var x hx
  rw [e2 _ (by simp [W20]), e2 _ (by simp [W20]), e2 _ (by simp [W20]),
    e2 _ (by simp [W20]), v0, v1, vA, vq]
  refine ⟨by omega, by omega, by omega, ?_⟩
  -- the keys of the arc events
  refine (arcKeyLoop_wp (b := t + 2500) (TL := a + 1005) (HD := a + 1006) (FL := a + 1017)
    (P := a + 1100) (NP := a + 1018) (K1 := a + 1101) (K2 := a + 1102)
    (N := (arcs G R).length) (M := numAmbiguous G ℓ + (arcs G R).length) (U := numAmbiguous G ℓ)
    (n := n) (tl := tl G R) (hd := hd G R) (f := fl G ℓ) (pp := pq G ℓ) (np := np G ℓ)
    (f1 := fun e => if e < numAmbiguous G ℓ then e else 0) (f2 := fun _ => 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
    (by simp [K2.arr (a + 1005) (by omega), h05]) (by simp [K2.arr (a + 1006) (by omega), h06])
    (by simp [K2.arr (a + 1017) (by omega), h17]) (by simp [K2.arr (a + 1100) (by omega), hPQ])
    (by simp [K2.arr (a + 1018) (by omega), h18]) (by simp [hK12])
    (by simp [K2.arr (a + 1102) (by omega), hK2]) (fun j hj => ⟨tl_lt hj, hd_lt hj⟩) le_rfl
    (fun v _ => by have := np_le (G := G) (ℓ := ℓ) v; omega) (by omega)).mono
    fun c3 ρ3 ⟨hc3, hK13, hK23, kp3, hl3, hu3⟩ => ?_
  have hk1 : ρ3.arr (a + 1101) = tab (numAmbiguous G ℓ + (arcs G R).length) (k1 G R ℓ) :=
    hK13.trans k1_tab
  have hk2 : ρ3.arr (a + 1102) = tab (numAmbiguous G ℓ + (arcs G R).length) (k2 G R ℓ) :=
    hK23.trans k2_tab
  have K3 : Keeps (W20 (t + 2500)) (fun B => B = a + 1101 ∨ B = a + 1102) σ ρ3 :=
    ((((K2.mono (fun _ h => h) fun _ h => Or.inl h).setVar (x := t + 2502)
      ⟨by omega, by omega⟩ _).setVar (x := t + 2503) ⟨by omega, by omega⟩ _).setVar
      (x := t + 2504) ⟨by omega, by omega⟩ _).trans kp3
  have e3 : ∀ x, ¬ W20 (t + 2500) x → ρ3.var x = σ.var x := fun x hx => K3.var x hx
  rw [e3 _ (by simp [W20]), e3 _ (by simp [W20]), e3 _ (by simp [W20]),
    e3 _ (by simp [W20]), v0, v1, vA, vq]
  refine ⟨by omega, by omega, by omega, ?_⟩
  -- the pair colours
  refine (pairLoop_wp (b := t + 2500) (TL := a + 1005) (HD := a + 1006) (FL := a + 1017)
    (P := a + 1100) (RR := a + 1026) (D := a + 1028) (N := (arcs G R).length)
    (B := numAmbiguous G ℓ * numAmbiguous G ℓ) (U := numAmbiguous G ℓ) (n := n) (tl := tl G R)
    (hd := hd G R) (f := fl G ℓ) (pp := pq G ℓ) (rr := rr G R) (g := fun _ => 0)
    (g' := pcTab (qInst G ℓ)) (by omega) (by omega) (by omega) (by omega) (by omega) (by simp)
    (by simp) (by simp) (by simp [K3.arr (a + 1005) (by omega), h05])
    (by simp [K3.arr (a + 1006) (by omega), h06]) (by simp [K3.arr (a + 1017) (by omega), h17])
    (by simp [K3.arr (a + 1100) (by omega), hPQ]) (by simp [K3.arr (a + 1026) (by omega), h26])
    (by simp [K3.arr (a + 1028) (by omega), h28]) (fun j hj => ⟨tl_lt hj, hd_lt hj⟩)
    (fun v _ => fl_le v) (fun j hj h => pair_lt hj h) (fun j hj h => pair_val hj h) huu
    (by omega)).mono fun c4 ρ4 ⟨hc4, hD4, kp4, hl4, hu4⟩ => ?_
  have hpc : ρ4.arr (a + 1028) = pcMat (qInst G ℓ) := hD4.trans (pair_tab hR)
  have K4 : Keeps (W20 (t + 2500))
      (fun B => B = a + 1101 ∨ B = a + 1102 ∨ B = a + 1028) σ ρ4 :=
    ((((K3.mono (fun _ h => h) fun _ h => by tauto).setVar (x := t + 2502)
      ⟨by omega, by omega⟩ _).setVar (x := t + 2503) ⟨by omega, by omega⟩ _).setVar
      (x := t + 2504) ⟨by omega, by omega⟩ _).trans (kp4.mono (fun _ h => h) fun _ h => by tauto)
  have e4 : ∀ x, ¬ W20 (t + 2500) x → ρ4.var x = σ.var x := fun x hx => K4.var x hx
  have a14 : ρ4.arr (a + 1101) = ρ3.arr (a + 1101) := by
    rw [kp4.arr _ (by omega)]
    simp
  have a24 : ρ4.arr (a + 1102) = ρ3.arr (a + 1102) := by
    rw [kp4.arr _ (by omega)]
    simp
  rw [e4 _ (by simp [W20]), e4 _ (by simp [W20]), e4 _ (by simp [W20]),
    e4 _ (by simp [W20]), v0, v1, vA, vq]
  refine ⟨by omega, by omega, by omega, ?_⟩
  set σ5 := ((ρ4.setVar (t + 2502) (1 + 0)).setVar (t + 2503) ((arcs G R).length + 0)).setVar
    (t + 2504) (numAmbiguous G ℓ + 0) with hσ5
  have K5 : Keeps (W20 (t + 2500))
      (fun B => B = a + 1101 ∨ B = a + 1102 ∨ B = a + 1028) σ σ5 :=
    ((K4.setVar (x := t + 2502) ⟨by omega, by omega⟩ _).setVar (x := t + 2503)
      ⟨by omega, by omega⟩ _).setVar (x := t + 2504) ⟨by omega, by omega⟩ _
  have e5 : ∀ x, ¬ W20 (t + 2500) x → σ5.var x = σ.var x := fun x hx => K5.var x hx
  have l5 : σ5.live = σ.live := by simp [hσ5, hl4, hl3, hl2]
  have u5 : σ5.used = σ.used := by simp [hσ5, hu4, hu3, hu2]
  -- the radix sort of the events
  refine radix2Prog_wp (t := t + 2540) (nv := t + 2592) (kv₁ := t + 2593) (kv₂ := t + 2594)
    (KEY₁ := a + 1101) (KEY₂ := a + 1102) (IN := a + 1103) (C₁ := a + 1104) (OUT₁ := a + 1105)
    (C₂ := a + 1106) (OUT₂ := a + 1107) (m := numAmbiguous G ℓ + (arcs G R).length)
    (N := numAmbiguous G ℓ + (arcs G R).length) (K₁ := numAmbiguous G ℓ + 1)
    (K₂ := (namedList G ℓ).length + 1) (k₁ := k1 G R ℓ) (k₂ := k2 G R ℓ)
    (fun i hi => ⟨hi, (k_lt hi).1, (k_lt hi).2⟩) (by omega) (by omega) (by omega) (by omega)
    (by simp) (by simp) (by simp) (by rw [u5]; omega)
    (fun B hB => by
      rw [l5]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl <;> exact hdead _ (by omega) (by omega))
    (by rw [e5 _ (by simp [W20]), vN]) (by rw [e5 _ (by simp [W20]), vU])
    (by rw [e5 _ (by simp [W20]), vK]) (by simp [hσ5, a14, hk1]) (by simp [hσ5, a24, hk2])
    fun τ hτ => ?_
  have ev : ∀ x, ¬ W20 (t + 2500) x → ¬ Scratch (t + 2540) x → τ.var x = σ.var x :=
    fun x h1 h2 => (hτ.keeps.var x h2).trans (e5 x h1)
  have ea : ∀ B, B < a + 1101 ∨ a + 1107 < B → B ≠ a + 1028 → τ.arr B = σ.arr B :=
    fun B h1 h2 => (hτ.keeps.arr B (by omega)).trans (K5.arr B (by omega))
  have w1 : τ.var (t + 2502) = 1 := by
    rw [hτ.keeps.var _ (by simp [Scratch])]
    simp [hσ5]
  have wu : τ.var (t + 2504) = numAmbiguous G ℓ := by
    rw [hτ.keeps.var _ (by simp [Scratch])]
    simp [hσ5]
  have hτ1 : τ.arr (a + 1101) = tab (numAmbiguous G ℓ + (arcs G R).length) (k1 G R ℓ) := by
    rw [hτ.keeps.arr _ (by simp)]
    simp [hσ5, a14, hk1]
  have hτ2 : τ.arr (a + 1102) = tab (numAmbiguous G ℓ + (arcs G R).length) (k2 G R ℓ) := by
    rw [hτ.keeps.arr _ (by simp)]
    simp [hσ5, a24, hk2]
  have hτ28 : τ.arr (a + 1028) = pcMat (qInst G ℓ) := by
    rw [hτ.keeps.arr _ (by simp)]
    simp [hσ5, hpc]
  -- the vertex colours
  refine (rankPart_wp hR (t := t) (a := a) w1 wu
    (by rw [ev _ (by simp [W20]) (by simp [Scratch]), v0])
    (by rw [ev _ (by simp [W20]) (by simp [Scratch]), vN])
    (by rw [ev _ (by simp [W20]) (by simp [Scratch]), vU])
    (by rw [ev _ (by simp [W20]) (by simp [Scratch]), vn])
    (by rw [ev _ (by simp [W20]) (by simp [Scratch]), v4])
    (by rw [ev _ (by simp [W20]) (by simp [Scratch]), vA])
    (by rw [ev _ (by simp [W20]) (by simp [Scratch]), vq]) hτ.out₂ hτ1 hτ2
    (by rw [ea _ (by omega) (by omega), h20]) (by rw [ea _ (by omega) (by omega), h16])
    (by rw [ea _ (by omega) (by omega), h22]) (by rw [ea _ (by omega) (by omega), h06])
    (by rw [ea _ (by omega) (by omega), h18]) (by rw [ea _ (by omega) (by omega), h26])
    (by rw [ea _ (by omega) (by omega), h27])
    (fun B h1 h2 => by
      rw [hτ.live, l5]
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, by omega, by omega, hdead B (by omega) h2⟩)
    (by rw [hτ.used, u5]; omega) hw).mono fun c τ' ⟨hc, h27', kτ, hl'⟩ => ?_
  have K : Keeps (fun x => t + 2500 ≤ x ∧ x < t + 2600)
      (fun B => B = a + 1027 ∨ B = a + 1028 ∨ a + 1101 ≤ B ∧ B < a + 1140) σ τ' :=
    ((K5.mono (fun x h => by simp only [W20] at h; omega) fun B h => by omega).trans
      (hτ.keeps.mono (fun x h => by simp only [Scratch] at h; omega) fun B h => by omega)).trans
      (kτ.mono (fun x h => h) fun B h => by omega)
  have h28' : τ'.arr (a + 1028) = pcMat (qInst G ℓ) := by
    rw [kτ.arr _ (by omega), hτ28]
  refine ⟨by omega, by simp [h27'], by simp [h28'],
    (((((K.free (B := a + 1106) (by omega)).free (B := a + 1107) (by omega)).free
      (B := a + 1104) (by omega)).free (B := a + 1105) (by omega)).free (B := a + 1103)
      (by omega)), by simp [hl', hτ.live, l5]⟩
end GraphLinear.KernelMachine.Small
