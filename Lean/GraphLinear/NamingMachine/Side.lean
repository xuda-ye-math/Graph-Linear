import GraphLinear.NamingMachine.Batches

/-!
# One side of the naming on the word RAM

anchors def::sides (Algorithm name), one side `S = V_i`: the start and the order of the side,
the scopes of `QV` and `QO`, the preparation with its tests, `Batches` if they pass, and the
clearing of the marks (`side_wp`).
-/

namespace GraphLinear.NamingMachine

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open Naming (sideOf sideSet sideNames sides sidesData sidesWork sideWork batchesWork sendWork
  sent schedule prefixCells etaInv r₀ h₀ ParamOK stepCost roundCost large_N
  batches_eq_of_large sum_roundCost_le length_last_le)

open scoped Classical

variable {n : ℕ}

variable (P : Procs)

/-- The variables written by a side. -/
def SideVar (v x : ℕ) : Prop :=
  x = v + 4 ∨ x = v + 6 ∨ v + 20 ≤ x ∧ x < v + 200 ∧ x ≠ v + 22

/-- The arrays written by a side. -/
def SideArr (d B : ℕ) : Prop :=
  B = d + 3 ∨ B = d + 4 ∨ d + 21 ≤ B ∧ B ≤ d + 28 ∨ d + 30 ≤ B ∧ B < d + 100

/-- The start, the order and the order plus one of side `i`. -/
theorem wp_sideSetup {w i t v : ℕ} {X : Graph n} {Q : ℕ → HState → Prop} {σ : HState}
    (hi : i < 2) (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (hn : σ.var t = n)
    (hone : σ.var (t + 4) = 1) (hv0 : σ.var (v + 22) = #(sideSet X 0)) (hw : n + 1 < 2 ^ w)
    (hQ : Q 3 (((σ.setVar (v + 21) (sideStart X i)).setVar (v + 20) #(sideSet X i)).setVar
      (v + 23) (#(sideSet X i) + 1))) : WP w (sideSetup i t v) Q σ := by
  have hc := Naming.card_sideSet_add X
  have e1 : t + 4 ≠ v + 21 := by omega
  have e2 : t + 4 ≠ v + 20 := by omega
  have e3 : t ≠ v + 21 := by omega
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [sideSetup, ↓reduceIte]
    rw [wp_seq, wp_const]
    refine ⟨by omega, ?_⟩
    rw [wp_seq, wp_alu]
    simp only [Machine.AluOp.eval, HState.setVar_apply, show v + 22 ≠ v + 21 by omega, e1,
      ↓reduceIte, hv0, hone, mul_one]
    refine ⟨by omega, ?_⟩
    rw [wp_alu]
    simp only [Machine.AluOp.eval, HState.setVar_apply, e1, e2, ↓reduceIte, hone]
    refine ⟨by omega, ?_⟩
    simpa [sideStart] using hQ
  · simp only [sideSetup, one_ne_zero, ↓reduceIte]
    rw [wp_seq, wp_alu]
    simp only [Machine.AluOp.eval, hv0, hone, mul_one]
    refine ⟨by omega, ?_⟩
    rw [wp_seq, wp_alu]
    simp only [Machine.AluOp.eval, HState.setVar_apply, show v + 22 ≠ v + 21 by omega, e3,
      ↓reduceIte, hv0, hn]
    refine ⟨by omega, ?_⟩
    rw [wp_alu]
    simp only [Machine.AluOp.eval, HState.setVar_apply, e1, e2, ↓reduceIte, hone]
    have h1 : n - #(sideSet X 0) = #(sideSet X 1) := by omega
    refine ⟨by omega, ?_⟩
    simpa [sideStart, h1] using hQ

/-- **One side** (proved from the contracts of the preparation, `batches_wp` and the clearing):
the flag says whether the side returns names; on success they are appended; the marks are
clean again; the cost is at most `2000 (sideWork X S + 1)`. -/
theorem side_wp (hC : Contracts P) (hSend : SendSpec P.send)
    {w t a v d n r i : ℕ} {X : Graph n}
    {es : List (Fin n × Fin n)} {K : List (Fin n)} {σ : HState} (hi : i < 2)
    (hI : Ins w t a v d n X es r σ) (hr : 5 * n + 2 ≤ r) (hcl : Clean d n σ)
    (hd : ∀ j, 25 ≤ j → j ≤ 28 → d + j ∉ σ.live ∧ σ.arr (d + j) = [])
    (hK : NamesAt v d K σ) (hKs : ∀ x ∈ K, sideOf X x ≠ i)
    (hKn : K.length + #(sideSet X i) ≤ n) :
    WP w (P.side i t a v d) (fun c τ =>
      c ≤ 2000 * (sideWork X (sideSet X i) + 1) ∧
      τ.var (v + 4) = (if (sideNames X (sideSet X i)).isSome then 1 else 0) ∧
      (∀ Ki, sideNames X (sideSet X i) = some Ki → NamesAt v d (K ++ Ki) τ) ∧
      Clean d n τ ∧ Frm (SideVar v) (SideArr d) σ τ) σ := by
  have hs1 := hI.sep.1
  have hone : σ.var (t + 4) = 1 := hI.rows.var_one
  have hn : σ.var t = n := hI.rows.var_n
  have hw := hI.words
  have hn2 : 4 * n + 4 < 2 ^ w := by have := hw.2.1; nlinarith
  have hcap := hI.cap
  have hNn : #(sideSet X i) ≤ n := Naming.sideSet_subset_card X i
  set S := sideSet X i with hS
  set N := #S with hNdef
  rw [Procs.side, wp_seq]
  refine wp_sideSetup hi hs1 hn hone hI.v0 (by omega) ?_
  set σ₁ := ((σ.setVar (v + 21) (sideStart X i)).setVar (v + 20) N).setVar (v + 23) (N + 1)
    with hσ₁
  have hf₁ : Frm (fun x => x = v + 21 ∨ x = v + 20 ∨ x = v + 23) (fun _ => False) σ σ₁ :=
    (((Frm.refl σ).setVar (Or.inl rfl) _).setVar (Or.inr (Or.inl rfl)) _).setVar
      (Or.inr (Or.inr rfl)) _
  have hI₁ := hI.of_frm hf₁ (fun x hx => by simp only [RoutVar]; omega) (fun B hB => hB.elim)
  have hv₁ : ∀ x, x ≠ v + 21 → x ≠ v + 20 → x ≠ v + 23 → σ₁.var x = σ.var x :=
    fun x h1 h2 h3 => hf₁.ext.var x (by omega)
  have ha₁ : ∀ B, σ₁.arr B = σ.arr B := fun B => hf₁.ext.arr B not_false
  have hl₁ : σ₁.live = σ.live := hf₁.ext.live
  have hu₁ : σ₁.used = σ.used := hf₁.ext.used
  have h20 : σ₁.var (v + 20) = N := by simp [hσ₁]
  have h21 : σ₁.var (v + 21) = sideStart X i := by simp [hσ₁]
  have h23 : σ₁.var (v + 23) = N + 1 := by simp [hσ₁]
  obtain ⟨hd25, he25⟩ := hd 25 le_rfl (by norm_num)
  obtain ⟨hd26, he26⟩ := hd 26 (by norm_num) (by norm_num)
  obtain ⟨hd27, he27⟩ := hd 27 (by norm_num) (by norm_num)
  obtain ⟨hd28, he28⟩ := hd 28 (by norm_num) le_rfl
  rw [wp_seq, wp_scope]
  refine ⟨by rw [hl₁]; exact hd25, by rw [hu₁, h20]; omega, ?_⟩
  rw [h20]
  set σ₁' := σ₁.alloc (d + 25) N with hσ₁'
  have hd26' : d + 26 ∉ σ₁'.live := by
    rw [hσ₁', HState.alloc_live, List.mem_cons, not_or, hl₁]; exact ⟨by omega, hd26⟩
  have he26' : σ₁'.arr (d + 26) = [] := by simp [hσ₁', ha₁, he26]
  have hcap₁' : σ₁'.used + σ₁'.var (v + 23) < 2 ^ w := by
    rw [hσ₁', HState.used_alloc _ (by rw [hl₁]; exact hd25), hu₁]
    simp only [HState.alloc_var, h23]
    omega
  rw [wp_scope]
  refine ⟨hd26', hcap₁', ?_⟩
  rw [show σ₁'.var (v + 23) = N + 1 by simp [hσ₁', h23]]
  set σ₂ := σ₁'.alloc (d + 26) (N + 1) with hσ₂
  have hI₂ : Ins w t a v d n X es (r - N - (N + 1)) σ₂ :=
    (hI₁.alloc (by rw [hl₁]; exact hd25) (Or.inr (Or.inr (Or.inl rfl))) (by omega)).alloc
      hd26' (Or.inr (Or.inr (Or.inr rfl))) (by omega)
  have ha₂ : ∀ B, B ≠ d + 25 → B ≠ d + 26 → σ₂.arr B = σ.arr B := fun B h1 h2 => by
    simp [hσ₂, hσ₁', h1, h2, ha₁]
  have hcl₂ : Clean d n σ₂ := fun j h1 h2 => by rw [ha₂ _ (by omega) (by omega)]; exact hcl j h1 h2
  have hK₂ : NamesAt v d K σ₂ :=
    ⟨by simp [hσ₂, hσ₁', hv₁ (v + 6) (by omega) (by omega) (by omega), hK.nn],
      by rw [ha₂ _ (by omega) (by omega)]; exact hK.names,
      by rw [ha₂ _ (by omega) (by omega)]; exact hK.marks⟩
  rw [wp_seq]
  refine (hC.sidePrep w t a v d n (r - N - (N + 1)) i X es σ₂ hi hI₂ hcl₂
    (by simp [hσ₂, hσ₁', h20, hNdef, hS]) (by simp [hσ₂, hσ₁', h21])
    (by simp [hσ₂, hσ₁', h23, hNdef, hS]) (by simp [hσ₂, hσ₁', hNdef, hS])
    (by simp [hσ₂, hNdef, hS])).mono fun c₃ σ₃ ⟨hc₃, hfl₃, hco₃, hst₃, hf₃⟩ => ?_
  have hI₃ := hI₂.of_frm hf₃ (fun x hx => by simp only [RoutVar]; omega)
    (fun B hB => by simp only [RoutArr]; omega)
  have hv₃ : ∀ x, x ≠ v + 4 → x ≠ v + 24 → x ≠ v + 25 → x < v + 40 ∨ v + 200 ≤ x →
      σ₃.var x = σ₂.var x := fun x h1 h2 h3 h4 => hf₃.ext.var x (by omega)
  have ha₃ : ∀ B, (B < d + 21 ∨ (d + 26 < B ∧ B < d + 30) ∨ d + 100 ≤ B) →
      σ₃.arr B = σ₂.arr B := fun B hB => hf₃.ext.arr B (by omega)
  have h20₃ : σ₃.var (v + 20) = N := by
    rw [hv₃ _ (by omega) (by omega) (by omega) (by omega)]; simp [hσ₂, hσ₁', h20]
  have h21₃ : σ₃.var (v + 21) = sideStart X i := by
    rw [hv₃ _ (by omega) (by omega) (by omega) (by omega)]; simp [hσ₂, hσ₁', h21]
  have h23₃ : σ₃.var (v + 23) = N + 1 := by
    rw [hv₃ _ (by omega) (by omega) (by omega) (by omega)]; simp [hσ₂, hσ₁', h23]
  have hQV₃ : (σ₃.arr (d + 25)).length = N := by rw [hf₃.len]; simp [hσ₂, hσ₁']
  have hQO₃ : (σ₃.arr (d + 26)).length = N + 1 := by rw [hf₃.len]; simp [hσ₂]
  have hl₃ : σ₃.live = (d + 26) :: (d + 25) :: σ.live := by
    rw [hf₃.ext.live, hσ₂, HState.alloc_live, hσ₁', HState.alloc_live, hl₁]; rfl
  have hu₃ : σ₃.used = σ.used + N + (N + 1) := by
    rw [hf₃.ext.used, hσ₂, HState.used_alloc _ hd26', hσ₁',
      HState.used_alloc _ (by rw [hl₁]; exact hd25), hu₁]; rfl
  have hd27₃ : d + 27 ∉ σ₃.live := by rw [hl₃]; simp; exact hd27
  have hd28₃ : d + 28 ∉ σ₃.live := by rw [hl₃]; simp; exact hd28
  have he27₃ : σ₃.arr (d + 27) = [] := by
    rw [ha₃ _ (by omega), ha₂ _ (by omega) (by omega)]; exact he27
  have he28₃ : σ₃.arr (d + 28) = [] := by
    rw [ha₃ _ (by omega), ha₂ _ (by omega) (by omega)]; exact he28
  have hK₃ := hK₂.of_frm hf₃ (by omega) (by omega)
  have hd25₁ : d + 25 ∉ σ₁.live := by rw [hl₁]; exact hd25
  have he25₁ : σ₁.arr (d + 25) = [] := by rw [ha₁]; exact he25
  have hsw : sideWork X S = 3 * (N + ∑ x ∈ S, deg X x) +
      if Naming.SizesOK X S ∧ Naming.CellsOK X S then
        batchesWork X (Naming.sideW X S) (Naming.sideP X S) N else 0 := rfl
  by_cases ht : Naming.SizesOK X S ∧ Naming.CellsOK X S
  · have ht' : Naming.SizesOK X (sideSet X i) ∧ Naming.CellsOK X (sideSet X i) := ht
    have h4 : σ₃.var (v + 4) = 1 := by rw [hfl₃]; simp only [ht'.1, ht'.2, and_self, ↓reduceIte]
    refine wp_ite_of_ne (by rw [h4]; exact one_ne_zero) ?_
    have hR := Naming.side_reservoir ht.1 ht.2
    have hinv := Naming.inv_init hR
    have hWS := Naming.sideW_subset X S
    have hWN : #(Naming.sideW X S) ≤ N := card_le_card hWS
    have hKW : ∀ x ∈ K, x ∉ Naming.sideW X S := fun x hxK hxW => by
      have h := hWS hxW
      simp only [hS, Naming.sideSet, mem_filter, mem_univ, true_and] at h
      exact hKs x hxK h
    refine (batches_wp P hC hSend hI₃ (by omega) hNn hWN h20₃ h23₃ h4 hQV₃ hQO₃ hd27₃ he27₃
      hd28₃ he28₃ (hst₃ ht) hinv hco₃.2 (hst₃ ht).umIn hK₃ hKW (by omega)).mono
      fun c₄ σ₄ ⟨hc₄, hfl₄, hK₄, hum₄, hs₄, hf₄⟩ => ?_
    set σ₅ := (σ₄.free (d + 26)).free (d + 25) with hσ₅
    have hfr₅ := Frm.scope hd25₁ he25₁ (Frm.scope hd26' he26' (hf₃.trans hf₄))
    have hI₅ := hI₁.of_frm hfr₅ (fun x hx => by simp only [RoutVar, BatchVar] at hx ⊢; omega)
      (fun B hB => by simp only [RoutArr, BatchArr] at hB ⊢; omega)
    have hv₅ : ∀ x, σ₅.var x = σ₄.var x := fun x => by simp [hσ₅]
    have ha₅ : ∀ B, B ≠ d + 25 → B ≠ d + 26 → σ₅.arr B = σ₄.arr B := fun B h1 h2 => by
      simp [hσ₅, h1, h2]
    have hv₄ : ∀ x, x < v + 4 ∨ (v + 6 < x ∧ x < v + 24) → σ₄.var x = σ₃.var x :=
      fun x hx => hf₄.ext.var x (by simp only [BatchVar]; omega)
    have ha₄ : ∀ B, d + 20 < B → B < d + 23 → σ₄.arr B = σ₃.arr B :=
      fun B h1 h2 => hf₄.ext.arr B (by simp only [BatchArr]; omega)
    have h20₅ : σ₅.var (v + 20) = N := by rw [hv₅, hv₄ _ (by omega)]; exact h20₃
    have h21₅ : σ₅.var (v + 21) = sideStart X i := by rw [hv₅, hv₄ _ (by omega)]; exact h21₃
    have hCO₅ : CleanOff d n S σ₅ := by
      refine ⟨fun j h1 h2 => ?_, by rw [ha₅ _ (by omega) (by omega)]; exact hs₄⟩
      rcases (by omega : j = 21 ∨ j = 22 ∨ j = 23) with rfl | rfl | rfl
      · rw [ha₅ _ (by omega) (by omega), ha₄ _ (by omega) (by omega)]
        exact hco₃.1 21 le_rfl (by omega)
      · rw [ha₅ _ (by omega) (by omega), ha₄ _ (by omega) (by omega)]
        exact hco₃.1 22 (by omega) (by omega)
      · refine ⟨by rw [ha₅ _ (by omega) (by omega), hf₄.len]; exact (hco₃.1 23 (by omega)
          le_rfl).1, fun x hx => ?_⟩
        rw [ha₅ _ (by omega) (by omega)]
        exact hum₄ x fun h => hx (hWS h)
    refine (hC.clearSide w t a v d n r i X es σ₅ hi hI₅ h20₅ h21₅ hCO₅).mono
      fun c₆ σ₆ ⟨hc₆, hcl₆, hf₆⟩ => ?_
    have hsn : sideNames X S = Naming.batches X (Naming.sideW X S) (Naming.sideP X S) N := by
      simp only [Naming.sideNames, ht.1, ht.2, and_self, ↓reduceIte]
      rfl
    have hsw' : sideWork X S = 3 * (N + ∑ x ∈ S, deg X x) +
        batchesWork X (Naming.sideW X S) (Naming.sideP X S) N := by
      rw [hsw]; simp only [ht.1, ht.2, and_self, ↓reduceIte]
    have e1 : #(sideSet X i) = N := rfl
    have e2 : (∑ x ∈ sideSet X i, deg X x) = ∑ x ∈ S, deg X x := rfl
    have e3 : batchesWork X (Naming.sideW X S) (Naming.sideP X (sideSet X i)) N =
        batchesWork X (Naming.sideW X S) (Naming.sideP X S) N := rfl
    have hv₆ : σ₆.var (v + 4) = σ₄.var (v + 4) := by
      rw [hf₆.ext.var _ (by omega), hv₅]
    refine ⟨by rw [hsw']; omega, by rw [hv₆, hfl₄, hsn], fun Ki h => ?_, hcl₆,
      ((hf₁.trans hfr₅).trans hf₆).mono (fun x hx => by
        simp only [SideVar, BatchVar] at hx ⊢; omega) (fun B hB => by
        simp only [SideArr, BatchArr, false_or] at hB ⊢; omega)⟩
    have h' := hK₄ Ki (by rw [← hsn]; exact h)
    have h₅ : NamesAt v d (K ++ Ki) σ₅ :=
      ⟨by rw [hv₅]; exact h'.nn, by rw [ha₅ _ (by omega) (by omega)]; exact h'.names,
        by rw [ha₅ _ (by omega) (by omega)]; exact h'.marks⟩
    exact h₅.of_frm hf₆ (by omega) (by omega)
  · have ht' : ¬ (Naming.SizesOK X (sideSet X i) ∧ Naming.CellsOK X (sideSet X i)) := ht
    have h4 : σ₃.var (v + 4) = 0 := by rw [hfl₃]; simp only [ht', ↓reduceIte]
    refine wp_ite_of_eq h4 ?_
    rw [wp_skip]
    set σ₅ := (σ₃.free (d + 26)).free (d + 25) with hσ₅
    have hfr₅ := Frm.scope hd25₁ he25₁ (Frm.scope hd26' he26' hf₃)
    have hI₅ := hI₁.of_frm hfr₅ (fun x hx => by simp only [RoutVar] at hx ⊢; omega)
      (fun B hB => by simp only [RoutArr] at hB ⊢; omega)
    have hv₅ : ∀ x, σ₅.var x = σ₃.var x := fun x => by simp [hσ₅]
    have ha₅ : ∀ B, B ≠ d + 25 → B ≠ d + 26 → σ₅.arr B = σ₃.arr B := fun B h1 h2 => by
      simp [hσ₅, h1, h2]
    have hCO₅ : CleanOff d n S σ₅ :=
      ⟨fun j h1 h2 => by rw [ha₅ _ (by omega) (by omega)]; exact hco₃.1 j h1 h2,
        by rw [ha₅ _ (by omega) (by omega)]; exact hco₃.2⟩
    refine (hC.clearSide w t a v d n r i X es σ₅ hi hI₅ (by rw [hv₅]; exact h20₃)
      (by rw [hv₅]; exact h21₃) hCO₅).mono fun c₆ σ₆ ⟨hc₆, hcl₆, hf₆⟩ => ?_
    have hsn : sideNames X S = none := by
      simp only [Naming.sideNames, ht, ↓reduceIte]
    have hsw' : sideWork X S = 3 * (N + ∑ x ∈ S, deg X x) := by
      rw [hsw]; simp only [ht, ↓reduceIte, add_zero]
    have e1 : #(sideSet X i) = N := rfl
    have e2 : (∑ x ∈ sideSet X i, deg X x) = ∑ x ∈ S, deg X x := rfl
    have hv₆ : σ₆.var (v + 4) = σ₃.var (v + 4) := by
      rw [hf₆.ext.var _ (by omega), hv₅]
    refine ⟨by rw [hsw']; omega, by rw [hv₆, h4, hsn]; rfl, fun Ki h => by
      rw [hsn] at h; exact absurd h (by simp), hcl₆,
      ((hf₁.trans hfr₅).trans hf₆).mono (fun x hx => by
        simp only [SideVar] at hx ⊢; omega) (fun B hB => by
        simp only [SideArr, false_or] at hB ⊢; omega)⟩

end GraphLinear.NamingMachine
