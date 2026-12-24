import GraphLinear.Routines.ListStep

/-!
# One position of the list ranking on the word RAM

`posStep` processes the position `p` of the ranking of a family of lists (records lem::lists):
it reads the block of the position `p` in the sorted entries, collects the lists longer than `p`
sorted by their entry `p` (`buildPass`), sorts them stably by their current rank (`csortProg`),
ranks the pairs (rank, entry) (`scanPass`), and writes the new ranks back (`copyPass`). From a
state described by `AtPos … p` with a nonempty block it reaches a state described by
`AtPos … (p + 1)` in exactly `50 n + 7 (c + 1) + 33` operations, `n` the number of lists longer
than `p` and `c` the number of lists of length at least `p` (`posStep_wp`).

`AtPos` records the loop state: the start of the block of `p` (`t + 12`), the position `p`
(`t + 13`), the bound of the current ranks (`t + 14`), the loop flag (`t + 17`), the constant
one (`t + 18`), the sorted entries and their block ends, the lists and values of the entries,
and the ranks `R[i] = rk ls (min p (len i)) i` of the prefixes of the lists (`a + 8`).
-/

namespace GraphLinear.Routines

open Structured

variable {w : ℕ}

theorem rankBy_congr_on {β : Type*} [LinearOrder β] {f g : ℕ → β} {l : List ℕ}
    (h : ∀ j ∈ l, f j = g j) {x : ℕ} (hx : x ∈ l) : rankBy f l x = rankBy g l x := by
  rw [rankBy, rankBy, h x hx, Finset.image_congr fun j hj => h j (List.mem_toFinset.1 hj)]

/-- The step of the position `p`. -/
def posStep (t lv a E : ℕ) : Stmt :=
  .seq (.load (t + 16) (a + 6) (t + 13)) <| .seq (.alu .sub (t + 15) (t + 16) (t + 12)) <|
    .seq (.scope (a + 11) (t + 15) <| .seq (buildPass t a E) <|
      csortProg t (t + 15) (t + 14) (a + 11) (a + 8) (a + 12) (a + 13) <|
        .seq (scanPass t (t + 15) (a + 13) (a + 8) (a + 9) (a + 10)) (copyPass t a)) <|
    .seq (.alu .add (t + 14) (t + 15) (t + 18)) <| .seq (.alu .add (t + 12) (t + 12) (t + 15)) <|
    .seq (.alu .add (t + 13) (t + 13) (t + 18)) (.alu .lt (t + 17) (t + 12) lv)

/-- The variables of the ranking loop: `t, …, t + 18`. -/
def LoopVars (t x : ℕ) : Prop := t ≤ x ∧ x ≤ t + 18

/-- The arrays changed by the ranking loop: `a + 8, …, a + 13`. -/
def LoopArrs (a B : ℕ) : Prop := a + 8 ≤ B ∧ B ≤ a + 13

/-- The state of the ranking loop before the position `p`, from the state `σ₀` before the
loop. -/
structure AtPos (t lv a E M : ℕ) (ls : List (List ℕ)) (σ₀ σ : HState) (p : ℕ) : Prop where
  vS : σ.var (t + 12) = start ls M p
  vp : σ.var (t + 13) = p
  vprev : σ.var (t + 14) = cnt ls p + 1
  vflag : σ.var (t + 17) = if start ls M p < ls.flatten.length then 1 else 0
  vone : σ.var (t + 18) = 1
  vlv : σ.var lv = ls.flatten.length
  aSrt : σ.arr (a + 7) = sorted ls M
  aEnds : σ.arr (a + 6) = tab ls.flatten.length fun c => start ls M (c + 1)
  aLst : σ.arr a = tab ls.flatten.length (lstOf ls)
  aEnt : σ.arr E = tab ls.flatten.length (valOf ls)
  aRk : σ.arr (a + 8) = tab ls.length fun i => rk ls (min p (len ls i)) i
  aX : (σ.arr (a + 9)).length = ls.length
  aR : (σ.arr (a + 10)).length = ls.length
  pS : p ≤ start ls M p
  keeps : Keeps (LoopVars t) (LoopArrs a) σ₀ σ
  live : σ.live = σ₀.live
  used : σ.used = σ₀.used

theorem lt_of_mem_family {ls : List (List ℕ)} {M : ℕ} (hM : ∀ l ∈ ls, ∀ x ∈ l, x < M) :
    ∀ e < ls.flatten.length, valOf ls e < M := by
  intro e he
  rw [valOf, List.getD_eq_getElem _ _ he]
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 (List.getElem_mem he)
  exact hM l hl _ hx

theorem posStep_wp {t lv a E M p : ℕ} {ls : List (List ℕ)} (hM : ∀ l ∈ ls, ∀ x ∈ l, x < M)
    (hw : ls.flatten.length + ls.length + M + 2 < 2 ^ w) (hlv : lv < t ∨ t + 18 < lv)
    (hE : E < a + 8 ∨ a + 13 < E) {σ₀ σ : HState}
    (hl₁₁ : a + 11 ∉ σ₀.live) (hl₁₂ : a + 12 ∉ σ₀.live) (hl₁₃ : a + 13 ∉ σ₀.live)
    (hcap : σ₀.used + 3 * ls.length + 2 < 2 ^ w)
    (hA : AtPos t lv a E M ls σ₀ σ p) (hf : σ.var (t + 17) ≠ 0) :
    WP w (posStep t lv a E) (fun k σ' =>
      k = 50 * (act ls p).length + 7 * (cnt ls p + 1) + 33 ∧
      AtPos t lv a E M ls σ₀ σ' (p + 1)) σ := by
  have hM' := lt_of_mem_family hM
  have hlt : start ls M p < ls.flatten.length := by
    have := hA.vflag; split_ifs at this with h
    · exact h
    · exact absurd this hf
  have hne : act ls p ≠ [] := (start_lt_iff hM' p).1 hlt
  have hn1 : 1 ≤ (act ls p).length := List.length_pos_iff.2 hne
  have hpL : p < ls.flatten.length := lt_of_le_of_lt hA.pS hlt
  have hsucc := start_succ hM' p
  have hle := start_le hM' (p + 1)
  have hnN : (act ls p).length ≤ ls.length := (List.length_filter_le _ _).trans (by simp)
  have hcN : cnt ls p ≤ ls.length := (List.length_filter_le _ _).trans (by simp)
  wp_simp [posStep, hA.vp, hA.vS, hA.aEnds, getD_tab _ hpL, hA.live, hl₁₁, hA.used,
    length_tab]
  rw [hsucc, Nat.add_sub_cancel_left]
  refine ⟨hpL, by omega, by omega, ?_⟩
  set n := (act ls p).length with hn
  set xv : ℕ → ℕ := fun i => (ls.getD i []).getD p 0 with hxv
  have hsl : (sorted ls M).length = ls.flatten.length := by
    rw [(sorted_perm hM').length_eq, List.length_range]
  have hblock : ((sorted ls M).drop (start ls M p)).take n =
      (byVal ls M).filter (fun e => posOf ls e = p) := by
    rw [sorted, start, hn, ← deg_eq hM', csort_block _ hpL]
  have hT := map_lstOf_block hM' hpL
  have hxvM : ∀ i ∈ act ls p, xv i < M := fun i hi => by
    rw [mem_act] at hi
    simp only [hxv]
    rw [List.getD_eq_getElem _ _ (by simpa [len] using hi.2)]
    exact hM _ (by rw [List.getD_eq_getElem _ _ hi.1]; exact List.getElem_mem _) _
      (List.getElem_mem _)
  have hE₉ : E ≠ a + 9 := by omega
  have hE₁₁ : E ≠ a + 11 := by omega
  have hfs : ∀ e ∈ sorted ls M, e < ls.flatten.length ∧ lstOf ls e < ls.length := by
    intro e he
    have he' : e < ls.flatten.length := List.mem_range.1 ((sorted_perm hM').mem_iff.1 he)
    exact ⟨he', lstOf_lt (by rw [length_ents]; exact he')⟩
  have hvs : ∀ e ∈ ((sorted ls M).drop (start ls M p)).take n, valOf ls e = xv (lstOf ls e) := by
    intro e he
    rw [hblock, List.mem_filter, decide_eq_true_eq] at he
    have he' : e < ls.flatten.length := List.mem_range.1 ((byVal_perm hM').mem_iff.1 he.1)
    rw [valOf, getD_flatten (by rw [length_ents]; exact he'), he.2]
  refine ((buildPass_core (L := ls.flatten.length) (N := ls.length) (S := start ls M p) (n := n)
    (srt := sorted ls M) (f := lstOf ls) (v := valOf ls) (g := xv)
    (x₀ := fun i => (σ.arr (a + 9))[i]?.getD 0) hsl (by omega) hfs hvs (by omega) hE₉ hE₁₁
    (by simp [hA.vS]) (by simp)
    (by simp only [HState.alloc_arr, HState.setVar_arr, Nat.reduceEqDiff, Nat.left_eq_add,
          OfNat.ofNat_ne_zero, ↓reduceIte]
        exact hA.aSrt)
    (by simp only [HState.alloc_arr, HState.setVar_arr, Nat.left_eq_add,
          OfNat.ofNat_ne_zero, ↓reduceIte]
        exact hA.aLst)
    (by simp only [HState.alloc_arr, HState.setVar_arr, hE₁₁, ↓reduceIte]; exact hA.aEnt)
    (by simp) (by simp only [HState.alloc_arr, HState.setVar_arr, Nat.reduceEqDiff,
                  Nat.left_eq_add, OfNat.ofNat_ne_zero, ↓reduceIte]
                  exact eq_tab hA.aX)).frame').used_frame
    (fun B _ => by simp [buildPass, buildRound, Stmt.Pushes]) |>.mono
    fun c₁ σ₂ ⟨⟨⟨hc₁, hT₂, hX₂, h2₂⟩, hf₂⟩, hu₂⟩ => ?_
  rw [hT] at hT₂ hX₂
  have K₂ := buildPass_keeps hf₂ (A := fun B => B = a + 9 ∨ B = a + 11) (Or.inl rfl) (Or.inr rfl)
  have v₂ : ∀ x, ¬ ScanVars t x → σ₂.var x =
      (((σ.setVar (t + 16) (start ls M p + n)).setVar (t + 15) n).alloc (a + 11) n).var x :=
    fun x hx => K₂.var x hx
  set key : ℕ → ℕ := fun i => rk ls (min p (len ls i)) i with hkey
  set T := csort xv M (act ls p) with hTdef
  have hTlen : T.length = n := length_csort hxvM
  have hTmem : ∀ x ∈ T, x ∈ act ls p := fun x hx => (mem_csort.1 hx).1
  have hkeyT : ∀ x ∈ T, x < ls.length ∧ key x < cnt ls p + 1 := fun x hx => by
    have := mem_act.1 (hTmem x hx)
    refine ⟨this.1, ?_⟩
    simp only [hkey, show min p (len ls x) = p by omega]
    exact Nat.lt_succ_of_lt (rk_lt this.1 (by omega))
  have hTpw : T.Pairwise (ByKey xv (· < ·)) := pairwise_csort (List.pairwise_lt_range.filter _)
  have hL₂ : σ₂.live = (a + 11) :: σ₀.live := by rw [hf₂.live]; simp [hA.live]
  have hU₂ : σ₂.used = σ₀.used + n := by
    rw [hu₂, HState.used_alloc _ (by simp [hA.live, hl₁₁])]
    simp [hA.used]
  have h15₂ : σ₂.var (t + 15) = n := by rw [v₂ _ (by unfold ScanVars; omega)]; simp
  have h14₂ : σ₂.var (t + 14) = cnt ls p + 1 := by
    rw [v₂ _ (by unfold ScanVars; omega)]; simp [hA.vprev]
  have hR₂ : σ₂.arr (a + 8) = tab ls.length key := by
    rw [K₂.arr _ (by omega)]
    simp only [HState.alloc_arr, HState.setVar_arr, Nat.reduceEqDiff, Nat.left_eq_add,
      OfNat.ofNat_ne_zero, ↓reduceIte]
    exact hA.aRk
  refine csortProg_wp (m := ls.length) (key := key) (K := cnt ls p + 1) (l := T) hkeyT
    (by rw [hTlen]; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by rw [hU₂, hTlen]; omega) (by rw [hL₂]; simp [hl₁₃]) (by rw [hL₂]; simp [hl₁₂])
    (by rw [h15₂, hTlen]) h14₂ hT₂ hR₂ fun τ hτ => ?_
  rw [wp_seq]
  set O := csort key (cnt ls p + 1) T with hOdef
  have hTperm : T.Perm (act ls p) := csort_perm hxvM
  have hOperm : O.Perm (act ls p) := (csort_perm fun x hx => (hkeyT x hx).2).trans hTperm
  have hOlen : O.length = n := by rw [hOperm.length_eq]
  have hOmem : ∀ x ∈ O, x ∈ T := fun x hx => (mem_csort.1 hx).1
  set a₂ : ℕ → ℕ := fun i => if i ∈ T then xv i else (σ.arr (a + 9))[i]?.getD 0 with ha₂
  have hX₃ : τ.arr (a + 9) = tab ls.length a₂ := by
    rw [hτ.keeps.arr _ (by omega)]; exact hX₂
  have hR₃ : τ.arr (a + 8) = tab ls.length key := by
    rw [hτ.keeps.arr _ (by omega)]; exact hR₂
  have hR'₃ : τ.arr (a + 10) = tab ls.length fun i => (σ.arr (a + 10))[i]?.getD 0 := by
    rw [hτ.keeps.arr _ (by omega), K₂.arr _ (by omega)]
    simp only [HState.alloc_arr, HState.setVar_arr, Nat.reduceEqDiff, Nat.left_eq_add,
      ↓reduceIte]
    exact eq_tab hA.aR
  have h15₃ : τ.var (t + 15) = O.length := by
    rw [hτ.keeps.var _ (by unfold Scratch; omega), h15₂, hOlen]
  have hscan_l : ∀ x ∈ O, x < ls.length ∧ x < ls.length ∧ key x < 2 ^ w ∧ a₂ x < 2 ^ w := by
    intro x hx
    have hxT := hOmem x hx
    have h₁ := hkeyT x hxT
    have h₂ := hxvM x (hTperm.mem_iff.1 hxT)
    simp only [ha₂, hxT, ↓reduceIte]
    exact ⟨h₁.1, h₁.1, by omega, by omega⟩
  have hscan_s : O.Pairwise fun x y => toLex (key x, a₂ x) ≤ toLex (key y, a₂ y) := by
    refine (List.Pairwise.and_mem.1 (pairwise_csort hTpw)).imp fun ⟨hx, hy, h⟩ => ?_
    simp only [ha₂, hOmem _ hx, hOmem _ hy, ↓reduceIte]
    rw [Prod.Lex.toLex_le_toLex]
    rcases h with h | ⟨h, h' | ⟨h', -⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, le_of_lt h'⟩
    · exact Or.inr ⟨h, le_of_eq h'⟩
  refine (scanPass_wp (m := ls.length) (m' := ls.length) hscan_l hscan_s (by rw [hOlen]; omega)
    (by omega) (by omega) (by omega) (by omega) h15₃ hτ.out hR₃ hX₃ hR'₃).mono
    fun c₃ τ₃ ⟨hc₃, hRK₃, h2₃, hK₃, hL₃, hU₃⟩ => ?_
  have hO13 : τ₃.arr (a + 13) = O := by rw [hK₃.arr _ (by omega)]; exact hτ.out
  have h15₄ : τ₃.var (t + 15) = n := by
    rw [hK₃.var _ (by unfold ScanVars; omega), h15₃, hOlen]
  have hR₄ : τ₃.arr (a + 8) = tab ls.length key := by rw [hK₃.arr _ (by omega)]; exact hR₃
  refine ((copyPass_core (N := ls.length) (n := n) (l := O) (fun x hx => (hscan_l x hx).1) hOlen
    (by omega) h15₄ h2₃ hO13 hRK₃ hR₄).frame').mono fun c₄ τ₄ ⟨⟨hc₄, hR₅⟩, hf₄⟩ => ?_
  have K₄ := copyPass_keeps hf₄ (A := fun B => B = a + 8) rfl
  have Kall : Keeps (fun x => ScanVars t x ∨ x = t + 15 ∨ x = t + 16) (LoopArrs a) σ τ₄ :=
    (((((((Keeps.refl σ).setVar (Or.inr (Or.inr rfl)) _).setVar (Or.inr (Or.inl rfl)) _).alloc
      (⟨by omega, by omega⟩ : LoopArrs a (a + 11)) n).trans
      (K₂.mono (fun _ h => Or.inl h) fun B h => by
        rcases h with rfl | rfl <;> (unfold LoopArrs; omega))).trans
      (hτ.keeps.mono (fun _ h => Or.inl (ScanVars.of_scratch h)) fun B h => by
        rcases h with rfl | rfl <;> (unfold LoopArrs; omega))).trans
      (hK₃.mono (fun _ h => Or.inl h) fun B h => by subst h; unfold LoopArrs; omega)).trans
      (K₄.mono (fun _ h => Or.inl h) fun B h => by subst h; unfold LoopArrs; omega)
  have v12 : τ₄.var (t + 12) = start ls M p := by
    rw [Kall.var _ (by unfold ScanVars; omega), hA.vS]
  have v13 : τ₄.var (t + 13) = p := by rw [Kall.var _ (by unfold ScanVars; omega), hA.vp]
  have v18 : τ₄.var (t + 18) = 1 := by rw [Kall.var _ (by unfold ScanVars; omega), hA.vone]
  have vlv : τ₄.var lv = ls.flatten.length := by
    rw [Kall.var _ (by unfold ScanVars; omega), hA.vlv]
  have v15 : τ₄.var (t + 15) = n := by
    rw [hf₄.var _ (by simp only [copyPass, copyRound, Stmt.Assigns, false_or]; omega), h15₄]
  have l13 : lv ≠ t + 13 := by omega
  have l12 : lv ≠ t + 12 := by omega
  have l14 : lv ≠ t + 14 := by omega
  simp only [HState.free_var, v12, v13, v15, v18, vlv, l12, l13, l14, ↓reduceIte]
  rw [← hsucc]
  have hfin : ∀ B, B ≠ a + 11 → B ≠ a + 12 → B ≠ a + 13 →
      (((τ₄.free (a + 12)).free (a + 13)).free (a + 11)).arr B = τ₄.arr B := by
    intro B h₁ h₂ h₃
    simp [h₁, h₂, h₃]
  have hout : ∀ B, ¬ LoopArrs a B → τ₄.arr B = σ.arr B := fun B hB => Kall.arr B hB
  have hX₄ : τ₄.arr (a + 9) = tab ls.length a₂ := by
    rw [K₄.arr _ (by omega), hK₃.arr _ (by omega), hX₃]
  have hR'₄ : (τ₄.arr (a + 10)).length = ls.length := by
    rw [K₄.arr _ (by omega), hRK₃, length_tab]
  have hlive : τ₄.live = (a + 12) :: (a + 13) :: (a + 11) :: σ₀.live := by
    rw [hf₄.live, hL₃, hτ.live, hL₂]
  refine ⟨by omega, by omega, by omega, by split_ifs <;> omega, ?_, ?_⟩
  · rw [hc₁, hc₃, hc₄, hTlen, hOlen]; ring
  have l17 : lv ≠ t + 17 := by omega
  have hpS := hA.pS
  refine ⟨by simp, by simp, by simp [cnt_succ, hn], by simp, by simp [v18],
    by simp [l12, l13, l14, l17, vlv],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hsucc]; omega, ?_, by simp [hlive], ?_⟩
  · simp only [HState.setVar_arr]
    rw [hfin _ (by omega) (by omega) (by omega), hout _ (by unfold LoopArrs; omega), hA.aSrt]
  · simp only [HState.setVar_arr]
    rw [hfin _ (by omega) (by omega) (by omega), hout _ (by unfold LoopArrs; omega), hA.aEnds]
  · simp only [HState.setVar_arr]
    rw [hfin _ (by omega) (by omega) (by omega), hout _ (by unfold LoopArrs; omega), hA.aLst]
  · simp only [HState.setVar_arr]
    rw [hfin _ (by omega) (by omega) (by omega), hout _ (by unfold LoopArrs; omega), hA.aEnt]
  · simp only [HState.setVar_arr]
    rw [hfin _ (by omega) (by omega) (by omega), hR₅]
    refine tab_congr fun i hi => ?_
    by_cases hiO : i ∈ O
    · have hiA := hOperm.mem_iff.1 hiO
      have hpi := (mem_act.1 hiA).2
      simp only [hiO, ↓reduceIte, show min (p + 1) (len ls i) = p + 1 by omega]
      rw [rankBy_of_perm hOperm, rk_succ hiA]
      refine rankBy_congr_on (fun j hj => ?_) hiA
      have hpj := (mem_act.1 hj).2
      simp only [hkey, ha₂, hTperm.mem_iff.2 hj, ↓reduceIte, show min p (len ls j) = p by omega]
      rfl
    · have hiA : i ∉ act ls p := fun h => hiO (hOperm.mem_iff.2 h)
      have hle : len ls i ≤ p := by
        by_contra h
        exact hiA (mem_act.2 ⟨hi, by omega⟩)
      simp only [hiO, ↓reduceIte, hkey, show min p (len ls i) = len ls i by omega,
        show min (p + 1) (len ls i) = len ls i by omega]
  · simp only [HState.setVar_arr]
    rw [hfin _ (by omega) (by omega) (by omega), hX₄, length_tab]
  · simp only [HState.setVar_arr]
    rw [hfin _ (by omega) (by omega) (by omega), hR'₄]
  · refine hA.keeps.trans ?_
    exact (((((((Kall.mono (fun x h => by unfold LoopVars; unfold ScanVars at h; omega)
      fun _ h => h).free (show LoopArrs a (a + 12) from ⟨by omega, by omega⟩)).free
      (show LoopArrs a (a + 13) from ⟨by omega, by omega⟩)).free
      (show LoopArrs a (a + 11) from ⟨by omega, by omega⟩)).setVar
      (show LoopVars t (t + 14) from ⟨by omega, by omega⟩) _).setVar
      (show LoopVars t (t + 12) from ⟨by omega, by omega⟩) _).setVar
      (show LoopVars t (t + 13) from ⟨by omega, by omega⟩) _).setVar
      (show LoopVars t (t + 17) from ⟨by omega, by omega⟩) _
  · rw [← hA.used]
    simp only [HState.used, HState.setVar_live, HState.free_live, hlive, List.tail_cons,
      ← hA.live]
    refine usedOf_congr fun B hB => ?_
    have hB11 : B ≠ a + 11 := by rintro rfl; exact hl₁₁ (hA.live ▸ hB)
    have hB12 : B ≠ a + 12 := by rintro rfl; exact hl₁₂ (hA.live ▸ hB)
    have hB13 : B ≠ a + 13 := by rintro rfl; exact hl₁₃ (hA.live ▸ hB)
    simp only [HState.setVar_arr]
    rw [hfin B hB11 hB12 hB13]
    by_cases hBL : LoopArrs a B
    · rcases (show B = a + 8 ∨ B = a + 9 ∨ B = a + 10 by unfold LoopArrs at hBL; omega)
        with rfl | rfl | rfl
      · rw [hR₅, length_tab, hA.aRk, length_tab]
      · rw [hX₄, length_tab, hA.aX]
      · rw [hR'₄, hA.aR]
    · rw [hout B hBL]

end GraphLinear.Routines
