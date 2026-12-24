import GraphLinear.KernelMachine.RecordsMath
import GraphLinear.KernelMachine.RecordsRev
import GraphLinear.Routines.ListRank

/-!
# The kernel procedure on the machine: the records from the sorted arcs, on the machine

Once the indices of the kernel arcs are sorted by tail, head and rank of the stored word
(array `1106`, `srtK`), `recordsTail` computes the record ranks `1026` of all arcs:

1. it counts the stored arcs (`flagCount`), which is the length of the concatenation of the
   records;
2. the pass over the positions (`grpPass`) writes the offsets `1107` and the concatenation
   `1108` of the family `fam` of the runs (the record of a pair at the last position of its run);
3. the shortlex ranks of the family (`listRankBody`, array `1109`, scratch `1110, …, 1129`) are
   the record ranks at the last positions of the runs (`lsRank_fam_eq`);
4. the backward pass (`revPass`) writes the rank of every run at all its arcs into `1026`.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Structured.Incidence Decomp HEGraph Kernel Routines Groups

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ} {w t a : ℕ}

/-! ### The facts about the sorted arcs -/

/-- The flags of the stored arcs are bits. -/
theorem stK_le (hG : Peel.IsRowsOf G R) {j : ℕ} (hj : j < (arcs G R).length) :
    stK G R j ≤ 1 := by
  obtain ⟨x, rfl⟩ := exists_arcIdx_eq hG hj
  unfold stK
  rw [anum_arcIdx hG]
  unfold bit
  split_ifs <;> omega

/-- The number of carrying positions of the sorted list is the number of stored arcs. -/
theorem cntAt_srtK (hG : Peel.IsRowsOf G R) :
    cntAt (srtK G R) (stK G R) (arcs G R).length =
      ((List.range (arcs G R).length).filter fun j => stK G R j ≠ 0).length := by
  unfold cntAt
  calc ((List.range' 0 (arcs G R).length).filter
        fun q => stK G R (sj (srtK G R) q) ≠ 0).length
      = (((List.range' 0 (arcs G R).length).filter
          fun q => stK G R (sj (srtK G R) q) ≠ 0).map (sj (srtK G R))).length :=
        (List.length_map _).symm
    _ = (((List.range' 0 (arcs G R).length).map (sj (srtK G R))).filter
          fun j => stK G R j ≠ 0).length := by
        rw [List.filter_map]
        rfl
    _ = ((srtK G R).filter fun j => stK G R j ≠ 0).length := by rw [← srtK_eq_map hG]
    _ = _ := ((srtK_perm hG).filter _).length_eq

/-- The values of the family of the runs are ranks of stored words. -/
theorem lt_of_mem_fam (hG : Peel.IsRowsOf G R) :
    ∀ l ∈ fam (srtK G R) (kapK G R) (stK G R) (wvK G R) (arcs G R).length, ∀ x ∈ l,
      x < (arcs G R).length := by
  intro l hl x hx
  have hx' : x ∈ (fam (srtK G R) (kapK G R) (stK G R) (wvK G R) (arcs G R).length).flatten :=
    List.mem_flatten.2 ⟨l, hl, hx⟩
  rw [flatten_fam, seg, List.mem_map] at hx'
  obtain ⟨q, hq, rfl⟩ := hx'
  have hq' := List.mem_range'_1.1 (List.mem_filter.1 hq).1
  exact (keys_lt hG (sj_lt hG (by omega))).2.2

/-- A table written at every item of a sorted list of all indices. -/
theorem eq_tab_of_srtK (hG : Peel.IsRowsOf G R) {L : List ℕ} {g : ℕ → ℕ}
    (hL : L.length = (arcs G R).length)
    (h : ∀ p < (arcs G R).length, L[sj (srtK G R) p]?.getD 0 = g (sj (srtK G R) p)) :
    L = tab (arcs G R).length g := by
  rw [eq_tab hL]
  refine tab_congr fun i hi => ?_
  obtain ⟨p, hp, hpi⟩ := List.getElem_of_mem
    ((srtK_perm hG).mem_iff.2 (List.mem_range.2 hi))
  have hsj : sj (srtK G R) p = i := by simp [sj, List.getElem?_eq_getElem hp, hpi]
  rw [← hsj]
  exact h p (by rwa [length_srtK hG] at hp)

/-! ### The program -/

/-- The part of the stage `records` after the sort (variables `t + 2410, …, t + 2481`, arrays
`1107, …, 1129`). -/
def recordsTail (t a : ℕ) : Stmt :=
  .seq (flagCount (t + 2410) (t + 1000) (t + 4) (a + 1025) (t + 2413)) <|
  .seq (.alu .add (t + 2414) (t + 1000) (t + 4)) <|
  .seq (.alu .add (t + 2416) (t + 2414) (t + 4)) <| .seq (.const (t + 2415) 0) <|
  .scope (a + 1107) (t + 2416) <| .scope (a + 1108) (t + 2413) <|
  .seq (grpPass (t + 2420) (t + 1000) (t + 4) (t + 2415) (a + 1106) (a + 1005) (a + 1006)
    (a + 1023) (a + 1025) (a + 1107) (a + 1108)) <|
  .scope (a + 1109) (t + 2414) <|
  .seq (listRankBody (t + 2440) (t + 2414) (t + 2413) (t + 1000) (a + 1107) (a + 1108)
    (a + 1110) (a + 1109)) <|
  revPass (t + 2470) (t + 1000) (t + 4) (t + 2415) t (a + 1106) (a + 1005) (a + 1006)
    (a + 1109) (a + 1026)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
/-- **The record ranks from the sorted arcs.** -/
theorem recordsTail_wp (hG : Peel.IsRowsOf G R) {σ : HState} (hn : σ.var t = n)
    (h1 : σ.var (t + 4) = 1) (hA : σ.var (t + 1000) = (arcs G R).length)
    (h05 : σ.arr (a + 1005) = tab (arcs G R).length (tlK G R))
    (h06 : σ.arr (a + 1006) = tab (arcs G R).length (hdK G R))
    (h23 : σ.arr (a + 1023) = tab (arcs G R).length (wvK G R))
    (h25 : σ.arr (a + 1025) = tab (arcs G R).length (stK G R))
    (hS : σ.arr (a + 1106) = srtK G R) (h26 : (σ.arr (a + 1026)).length = (arcs G R).length)
    (hl : ∀ i, 1107 ≤ i → i < 1300 → a + i ∉ σ.live)
    (hcap : σ.used + 60 * ((arcs G R).length + 1) < 2 ^ w)
    (hw : 4 * ((arcs G R).length + n + 1) < 2 ^ w) :
    WP w (recordsTail t a) (fun c τ => c ≤ 600 * ((arcs G R).length + 1) ∧
      τ.arr (a + 1026) = tab (arcs G R).length (rkK G R) ∧
      Keeps (win t 2410 2500) (fun B => B = a + 1026 ∨ a + 1107 ≤ B ∧ B < a + 1300) σ τ ∧
      τ.live = σ.live) σ := by
  set A := (arcs G R).length with hAdef
  set C := ((List.range A).filter fun j => stK G R j ≠ 0).length with hC
  have hCA : C ≤ A := (List.length_filter_le _ _).trans (by simp)
  have hcnt : cntAt (srtK G R) (stK G R) A = C := cntAt_srtK hG
  have hkl : ∀ j < A, tlK G R j < n ∧ hdK G R j < n := fun j hj =>
    ⟨(keys_lt hG hj).1, (keys_lt hG hj).2.1⟩
  set F := fam (srtK G R) (kapK G R) (stK G R) (wvK G R) A with hF
  have hFl : F.length = A + 1 := length_fam _ _ _ _ _
  have hFf : F.flatten.length = C := by
    rw [hF, flatten_fam, length_seg_zero, hcnt]
  have l07 := hl 1107 (by omega) (by omega)
  have l08 := hl 1108 (by omega) (by omega)
  have l09 := hl 1109 (by omega) (by omega)
  unfold recordsTail
  -- the number of stored arcs
  rw [wp_seq]
  refine (flagCount_wp (N := A) (s := stK G R) hA h1 h25 (fun j hj => stK_le hG hj)
    (by omega) (by omega) (by omega) (by omega)).mono fun c₁ σ₁ ⟨hc₁, hC₁, K₁, L₁, U₁⟩ => ?_
  have v₁ : ∀ x, x < t + 2410 ∨ t + 2414 ≤ x → σ₁.var x = σ.var x := fun x hx => by
    rw [K₁.var x (by simp only [win]; omega)]
  have a₁ : ∀ B, σ₁.arr B = σ.arr B := fun B => K₁.arr B id
  rw [wp_seq, wp_alu]
  simp only [Machine.AluOp.eval, v₁ (t + 1000) (by omega), hA,
    v₁ (t + 4) (by omega), h1]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [Machine.AluOp.eval, HState.setVar_apply, ↓reduceIte,
    show t + 4 ≠ t + 2414 by omega, v₁ (t + 4) (by omega), h1]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  set σ₂ := ((σ₁.setVar (t + 2414) (A + 1)).setVar (t + 2416) (A + 1 + 1)).setVar (t + 2415) 0
    with hσ₂
  have v₂ : ∀ x, x < t + 2410 ∨ t + 2417 ≤ x → σ₂.var x = σ.var x := fun x hx => by
    simp only [hσ₂, HState.setVar_apply, show x ≠ t + 2414 by omega,
      show x ≠ t + 2416 by omega, show x ≠ t + 2415 by omega, ↓reduceIte]
    exact v₁ x (by omega)
  have e13 : σ₂.var (t + 2413) = C := by
    simp only [hσ₂, HState.setVar_apply, show t + 2413 ≠ t + 2415 by omega,
      show t + 2413 ≠ t + 2416 by omega, show t + 2413 ≠ t + 2414 by omega, ↓reduceIte]
    exact hC₁
  have e14 : σ₂.var (t + 2414) = A + 1 := by simp [hσ₂]
  have e15 : σ₂.var (t + 2415) = 0 := by simp [hσ₂]
  have e16 : σ₂.var (t + 2416) = A + 1 + 1 := by simp [hσ₂]
  have a₂ : ∀ B, σ₂.arr B = σ.arr B := fun B => by simp [hσ₂, a₁]
  have L₂ : σ₂.live = σ.live := by simp [hσ₂, L₁]
  have U₂ : σ₂.used = σ.used := by
    simp only [hσ₂, HState.used, HState.setVar_arr, HState.setVar_live] at U₁ ⊢
    exact U₁
  have k₂ : Keeps (win t 2410 2500) (fun B => B = a + 1026 ∨ a + 1107 ≤ B ∧ B < a + 1300)
      σ σ₂ :=
    (((K₁.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => h.elim).setVar
      (by simp only [win]; omega) _).setVar (by simp only [win]; omega) _).setVar
      (by simp only [win]; omega) _
  -- the offsets and the values of the runs
  rw [wp_scope, e16]
  refine ⟨by rw [L₂]; exact l07, by rw [U₂]; omega, ?_⟩
  rw [wp_scope]
  simp only [HState.alloc_var, e13, HState.alloc_live, List.mem_cons, not_or]
  refine ⟨⟨by omega, by rw [L₂]; exact l08⟩, by
    rw [HState.used_alloc _ (by rw [L₂]; exact l07), U₂]; omega, ?_⟩
  set σ₃ := (σ₂.alloc (a + 1107) (A + 1 + 1)).alloc (a + 1108) C with hσ₃
  have L₃ : σ₃.live = (a + 1108) :: (a + 1107) :: σ.live := by simp [hσ₃, L₂]
  have d08 : a + 1108 ∉ (σ₂.alloc (a + 1107) (A + 1 + 1)).live := by
    simp only [HState.alloc_live, List.mem_cons, not_or]
    exact ⟨by omega, by rw [L₂]; exact l08⟩
  have U₃ : σ₃.used = σ.used + (A + 1 + 1) + C := by
    rw [hσ₃, HState.used_alloc _ d08, HState.used_alloc _ (by rw [L₂]; exact l07), U₂]
  have a₃ : ∀ B, B ≠ a + 1107 → B ≠ a + 1108 → σ₃.arr B = σ.arr B := fun B h₁ h₂ => by
    simp [hσ₃, h₁, h₂, a₂]
  rw [wp_seq]
  refine (grpPass_wp (t := t + 2420) (nv := t + 1000) (one := t + 4) (zv := t + 2415)
    (S := a + 1106) (T := a + 1005) (H := a + 1006) (W := a + 1023) (F := a + 1025)
    (OFF := a + 1107) (E := a + 1108) (A := A) (srt := srtK G R) (tl := tlK G R)
    (hd := hdK G R) (f := wvK G R) (st := stK G R)
    (by simp [hσ₃, v₂ (t + 1000) (by omega), hA])
    (by simp [hσ₃, v₂ (t + 4) (by omega), h1])
    (by simp [hσ₃, e15]) (length_srtK hG) (by rw [a₃ _ (by omega) (by omega), hS])
    (fun p hp => sj_lt hG hp) (by rw [a₃ _ (by omega) (by omega), h05])
    (by rw [a₃ _ (by omega) (by omega), h06]) (by rw [a₃ _ (by omega) (by omega), h23])
    (by rw [a₃ _ (by omega) (by omega), h25]) (by simp [hσ₃])
    (by simp only [hσ₃, HState.alloc_arr, ↓reduceIte, List.length_replicate, hcnt])
    (by omega) (fun j hj => by have := (hkl j hj).1; omega)
    (fun j hj => by have := (hkl j hj).2; omega) (by simp) (by omega) (by omega)
    (by omega)).mono fun c₂ σ₄ ⟨hc₂, hOF, hEF, K₄, L₄, U₄⟩ => ?_
  have v₄ : ∀ x, x < t + 2420 ∨ t + 2434 ≤ x → σ₄.var x = σ₂.var x := fun x hx => by
    rw [K₄.var x (by simp only [win]; omega)]
    simp [hσ₃]
  have a₄ : ∀ B, B ≠ a + 1107 → B ≠ a + 1108 → σ₄.arr B = σ.arr B := fun B h₁ h₂ => by
    rw [K₄.arr B (by omega)]
    exact a₃ B h₁ h₂
  have hκ : pairKey (tlK G R) (hdK G R) = kapK G R := rfl
  rw [hκ] at hOF
  -- the shortlex ranks of the runs
  have d09 : a + 1109 ∉ σ₄.live := by
    rw [L₄, L₃]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, l09⟩
  rw [wp_scope, v₄ _ (by omega), e14]
  refine ⟨d09, by rw [U₄, U₃]; omega, ?_⟩
  set σ₅ := σ₄.alloc (a + 1109) (A + 1) with hσ₅
  have L₅ : σ₅.live = (a + 1109) :: (a + 1108) :: (a + 1107) :: σ.live := by
    simp [hσ₅, L₄, L₃]
  have U₅ : σ₅.used = σ.used + (A + 1 + 1) + C + (A + 1) := by
    rw [hσ₅, HState.used_alloc _ d09, U₄, U₃]
  rw [wp_seq]
  refine (listRankBody_wp (t := t + 2440) (nv := t + 2414) (lv := t + 2413) (mv := t + 1000)
    (OFF := a + 1107) (E := a + 1108) (a := a + 1110) (RES := a + 1109) (M := A) (ls := F)
    (lt_of_mem_fam hG) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
    (fun B h₁ h₂ => by
      rw [L₅]
      simp only [List.mem_cons, not_or]
      refine ⟨by omega, by omega, by omega, ?_⟩
      simpa [show a + (B - a) = B by omega] using hl (B - a) (by omega) (by omega))
    (by rw [U₅, hFl, hFf]; omega)
    (by rw [hσ₅, HState.alloc_var, v₄ _ (by omega), e14, hFl])
    (by rw [hσ₅, HState.alloc_var, v₄ _ (by omega), e13, hFf])
    (by rw [hσ₅, HState.alloc_var, v₄ _ (by omega), v₂ _ (by omega), hA])
    (by
      simp only [hσ₅, HState.alloc_arr, show a + 1107 ≠ a + 1109 by omega, ↓reduceIte]
      rw [hOF, hFl]
      exact tab_congr fun q hq => (offs_fam _ _ _ _ _ q (by omega)).symm)
    (by
      simp only [hσ₅, HState.alloc_arr, show a + 1108 ≠ a + 1109 by omega, ↓reduceIte]
      rw [hEF, hF, flatten_fam])
    (by simp [hσ₅, hFl])).mono fun c₃ σ₆ ⟨hc₃, hLR, K₆, L₆, U₆⟩ => ?_
  rw [hFl] at hLR
  rw [hFl, hFf] at hc₃
  have v₆ : ∀ x, x < t + 2440 ∨ t + 2460 ≤ x → σ₆.var x = σ₄.var x := fun x hx => by
    rw [K₆.var x (by omega)]
    simp [hσ₅]
  have a₆ : ∀ B, B < a + 1107 ∨ a + 1129 < B → σ₆.arr B = σ.arr B := fun B hB => by
    rw [K₆.arr B (by omega)]
    simp only [hσ₅, HState.alloc_arr, show B ≠ a + 1109 by omega, ↓reduceIte]
    exact a₄ B (by omega) (by omega)
  -- the ranks of the runs at all their arcs
  have hend : ∀ p < A, IsEnd (srtK G R) (pairKey (tlK G R) (hdK G R)) A p →
      lsRank F p = rkK G R (sj (srtK G R) p) := fun p hp he => lsRank_fam_eq hG hp he
  have hcg : ∀ p, p + 1 < A → kq (srtK G R) (pairKey (tlK G R) (hdK G R)) (p + 1) =
      kq (srtK G R) (pairKey (tlK G R) (hdK G R)) p →
      rkK G R (sj (srtK G R) p) = rkK G R (sj (srtK G R) (p + 1)) := fun p hp h =>
    rkK_congr hG (sj_lt hG (by omega)) (sj_lt hG hp) h.symm
  refine (revPass_wp (t := t + 2470) (nv := t + 1000) (one := t + 4) (zv := t + 2415)
    (bad := t) (S := a + 1106) (T := a + 1005) (H := a + 1006) (LR := a + 1109)
    (RK := a + 1026) (A := A) (tl := tlK G R) (hd := hdK G R) (lr := lsRank F) (rk := rkK G R)
    (srt := srtK G R)
    (by rw [v₆ _ (by omega), v₄ _ (by omega), v₂ _ (by omega), hA])
    (by rw [v₆ _ (by omega), v₄ _ (by omega), v₂ _ (by omega), h1])
    (by rw [v₆ _ (by omega), v₄ _ (by omega), e15])
    (fun j hj => by
      rw [v₆ _ (by omega), v₄ _ (by omega), v₂ _ (by omega), hn]
      exact (Nat.ne_of_lt (hkl j hj).1))
    (length_srtK hG) (by rw [a₆ _ (by omega), hS]) (fun p hp => sj_lt hG hp)
    (by rw [a₆ _ (by omega), h05]) (by rw [a₆ _ (by omega), h06]) hLR
    (by rw [a₆ _ (by omega), h26]) hend hcg (by omega)
    (fun j hj => by have := (hkl j hj).1; omega) (fun j hj => by have := (hkl j hj).2; omega)
    (by simp) (by omega) (by omega) (by omega) (by omega)
    (by rw [v₆ _ (by omega), v₄ _ (by omega), v₂ _ (by omega), hn]; omega)).mono
    fun c₄ σ₇ ⟨hc₄, hRK, hRKl, K₇, L₇, U₇⟩ => ?_
  have e26 : σ₇.arr (a + 1026) = tab A (rkK G R) := eq_tab_of_srtK hG hRKl hRK
  refine ⟨by omega, ?_, ?_, ?_⟩
  · simp only [HState.free_arr, show a + 1026 ≠ a + 1107 by omega,
      show a + 1026 ≠ a + 1108 by omega, show a + 1026 ≠ a + 1109 by omega, ↓reduceIte, e26]
  · refine ((((((k₂.alloc (Or.inr ⟨by omega, by omega⟩) _).alloc
      (Or.inr ⟨by omega, by omega⟩) _).trans
      (K₄.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by omega)).alloc
      (Or.inr ⟨by omega, by omega⟩) _).trans
      (K₆.mono (fun x h => by simp only [win]; omega) fun B h => by omega)).trans
      (K₇.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => Or.inl h)).free
      (Or.inr ⟨by omega, by omega⟩) |>.free (Or.inr ⟨by omega, by omega⟩) |>.free
      (Or.inr ⟨by omega, by omega⟩)
  · simp [L₇, L₆, L₅]

end GraphLinear.KernelMachine
