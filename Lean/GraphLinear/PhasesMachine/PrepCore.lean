import GraphLinear.Dense.CompColours
import GraphLinear.PhasesMachine.PrepCopy

/-!
# The rows of the compact graph on the word RAM

The second part of the preparation of the phases (`components def::phases`, the input): from
the list `K` of the remaining vertices (`d + 321`), the marks of the names `NM` (`d + 304`) and
the indices `INV` (`d + 320`), `prepCore a v d` builds the family of the indices of the
remaining neighbours of the vertices of `K`, in the order of their incidence rows
(`Dense.Comp.famFill`, offsets in `d + 322`, entries in `d + 323`), sorts every list
(`Routines.sortWithinBody`, into `d + 324`) and copies the offsets and the sorted entries into
the capacity arrays `OFFJ = d + 114` and `ADJJ = d + 115` (`prepCore_wp`: at most
`100 (|K| + S + 1)` operations for `S` entries in the rows of `K`).
-/

namespace GraphLinear.PhasesMachine

open Finset Machine Structured Routines Dense.Comp

variable {w : ℕ}

/-- The family of the remaining neighbours, sorted, copied into `OFFJ` and `ADJJ`. -/
def prepCore (a v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 1207) (v + 1206) (v + 1201)) <|
  .scope (d + 322) (v + 1207) <| .scope (d + 323) (v + 1200) <|
  .seq (famFill a (v + 1180) (d + 300)) <|
  .scope (d + 324) (v + 1208) <|
  .seq (sortWithinBody (v + 1240) (v + 1206) (v + 1208) (v + 1206) (d + 322) (d + 323) (d + 330)
    (d + 324)) <|
  .seq (.alu .add (v + 1207) (v + 1206) (v + 1201)) <|
  .seq (copyPre (v + 1270) (v + 1207) (v + 1271) (v + 1201) (v + 1272) (d + 322) (d + 114)) <|
  copyPre (v + 1270) (v + 1208) (v + 1271) (v + 1201) (v + 1272) (d + 324) (d + 115)

namespace PrepCore

/-- A copied prefix is a prefix of the result of the copy. -/
theorem prefix_tab_ite {S A : List ℕ} {N : ℕ} (hS : S.length = N) (hN : N ≤ A.length) :
    S <+: tab A.length (fun j => if j < N then S[j]?.getD 0 else A[j]?.getD 0) := by
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp; omega) fun j h₁ h₂ => ?_
  rw [List.getElem_take]
  simp only [tab, List.getElem_map, List.getElem_range, show j < N by omega, ↓reduceIte,
    List.getElem?_eq_getElem h₁, Option.getD_some]

end PrepCore

open PrepCore

set_option maxHeartbeats 400000 in
/-- **The rows of the compact graph.** -/
theorem prepCore_wp {a v d n : ℕ} {R : ℕ → List ℕ} {K : List ℕ} {σ : HState}
    (hR : RowsAt a n R σ) (hK : ∀ x ∈ K, x < n) (hKn : K.length ≤ n)
    (ha : a + 4 ≤ d ∨ d + 2000 ≤ a) (h321 : σ.arr (d + 321) = K)
    (hu : σ.var (v + 1206) = K.length) (h0 : σ.var (v + 1200) = 0)
    (h1 : σ.var (v + 1201) = 1) (h304 : (σ.arr (d + 304)).length = n)
    (h320 : (σ.arr (d + 320)).length = n)
    (hdead : ∀ B, d + 322 ≤ B → B < d + 400 → B ∉ σ.live ∧ σ.arr B = [])
    (hM : ∀ l ∈ rawFam R (fun z => (σ.arr (d + 304))[z]?.getD 0)
      (fun z => (σ.arr (d + 320))[z]?.getD 0) K, ∀ x ∈ l, x < K.length)
    (h114 : K.length + 1 ≤ (σ.arr (d + 114)).length)
    (h115 : (K.map fun x => (R x).length).sum ≤ (σ.arr (d + 115)).length)
    (hcap : σ.used + 20 * (K.length + (K.map fun x => (R x).length).sum + 1) < 2 ^ w)
    (hw : n + ofsR R n + 1 < 2 ^ w) :
    WP w (prepCore a v d) (fun c τ =>
      c ≤ 100 * (K.length + (K.map fun x => (R x).length).sum + 1) ∧
      tab (K.length + 1) (offs (rawFam R (fun z => (σ.arr (d + 304))[z]?.getD 0)
        (fun z => (σ.arr (d + 320))[z]?.getD 0) K)) <+: τ.arr (d + 114) ∧
      ((rawFam R (fun z => (σ.arr (d + 304))[z]?.getD 0)
        (fun z => (σ.arr (d + 320))[z]?.getD 0) K).map Lists.msetSort).flatten <+:
          τ.arr (d + 115) ∧
      τ.var (v + 1206) = K.length ∧
      τ.var (v + 1208) = (rawFam R (fun z => (σ.arr (d + 304))[z]?.getD 0)
        (fun z => (σ.arr (d + 320))[z]?.getD 0) K).flatten.length ∧
      Keeps (win v 1200 1400) (fun B => B = d + 114 ∨ B = d + 115 ∨ d + 322 ≤ B ∧ B < d + 400)
        σ τ ∧
      (τ.arr (d + 114)).length = (σ.arr (d + 114)).length ∧
      (τ.arr (d + 115)).length = (σ.arr (d + 115)).length ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set fam := rawFam R (fun z => (σ.arr (d + 304))[z]?.getD 0)
    (fun z => (σ.arr (d + 320))[z]?.getD 0) K with hfam
  set S := (K.map fun x => (R x).length).sum with hS
  set L := fam.flatten.length with hLdef
  have hLS : L ≤ S := length_flatten_rawFam_le K
  have hflen : fam.length = K.length := by simp [hfam]
  have hlv : ∀ B, d + 322 ≤ B → B < d + 400 → B ∉ σ.live := fun B h₁ h₂ => (hdead B h₁ h₂).1
  set Vw : ℕ → Prop := win v 1200 1400 with hVw
  set Aw : ℕ → Prop := fun B => B = d + 114 ∨ B = d + 115 ∨ d + 322 ≤ B ∧ B < d + 400 with hAw
  -- `K.length + 1` and the scope of the offsets
  rw [prepCore, wp_seq, wp_alu]
  simp only [AluOp.eval, hu, h1]
  refine ⟨by omega, ?_⟩
  set σ₁ := σ.setVar (v + 1207) (K.length + 1) with hσ₁
  have KK₁ : Keeps Vw Aw σ σ₁ := (Keeps.refl σ).setVar (by simp only [hVw, win]; omega) _
  have e1207 : σ₁.var (v + 1207) = K.length + 1 := by simp [hσ₁]
  rw [wp_scope, e1207]
  refine ⟨by simpa [hσ₁] using hlv (d + 322) le_rfl (by omega), by simp [hσ₁]; omega, ?_⟩
  set σ₂ := σ₁.alloc (d + 322) (K.length + 1) with hσ₂
  have e1200 : σ₂.var (v + 1200) = 0 := by simp [hσ₂, hσ₁, h0]
  rw [wp_scope, e1200]
  have hl323 : d + 323 ∉ σ₂.live := by
    simp [hσ₂, hσ₁, hlv (d + 323) (by omega) (by omega)]
  have hU₂ : σ₂.used = σ.used + (K.length + 1) := by
    rw [hσ₂, HState.used_alloc _ (by simpa [hσ₁] using hlv (d + 322) le_rfl (by omega))]
    rfl
  refine ⟨hl323, by omega, ?_⟩
  set σ₃ := σ₂.alloc (d + 323) 0 with hσ₃
  have hU₃ : σ₃.used = σ.used + (K.length + 1) := by
    rw [hσ₃, HState.used_alloc _ hl323, hU₂, Nat.add_zero]
  have KK₃ : Keeps Vw Aw σ σ₃ :=
    (KK₁.alloc (Or.inr (Or.inr ⟨le_rfl, by omega⟩)) _).alloc
      (Or.inr (Or.inr ⟨by omega, by omega⟩)) _
  have hA : ∀ B, B < d + 114 ∨ d + 115 < B ∧ B < d + 322 ∨ d + 400 ≤ B → ¬ Aw B := by
    intro B hB h; simp only [hAw] at h; omega
  have ar₃ : ∀ B, B < d + 114 ∨ d + 115 < B ∧ B < d + 322 ∨ d + 400 ≤ B →
      σ₃.arr B = σ.arr B := fun B hB => KK₃.arr B (hA B hB)
  have hσ₃L : σ₃.live = (d + 323) :: (d + 322) :: σ.live := by simp [hσ₃, hσ₂, hσ₁]
  -- the family
  rw [wp_seq]
  refine (famFill_wp (v := v + 1180) (d := d + 300) (R := R) (K := K)
    (L := (d + 322) :: σ.live)
    (hR.of_eq (ar₃ _ (by omega)) (ar₃ _ (by omega))) hK
    (by rw [show d + 300 + 21 = d + 321 by omega, ar₃ _ (by omega), h321])
    (by simpa [hσ₃, hσ₂, hσ₁] using hu)
    (by simp [hσ₃, hσ₂, hσ₁, h1])
    (by rw [show d + 300 + 4 = d + 304 by omega, ar₃ _ (by omega), h304])
    (by rw [show d + 300 + 20 = d + 320 by omega, ar₃ _ (by omega), h320])
    (by simp [hσ₃, hσ₂])
    (by simp [hσ₃])
    (by rw [hσ₃L])
    (by simp [hlv (d + 323) (by omega) (by omega)])
    (by rw [hU₃]; omega) hw hKn (by omega)).mono
    fun c₁ σ₄ ⟨hc₁, hE₄, hp₄, hU₄, hO₄, hk₄, K₄, hL₄⟩ => ?_
  have e4 : d + 300 + 4 = d + 304 := by omega
  have e20 : d + 300 + 20 = d + 320 := by omega
  have e22 : d + 300 + 22 = d + 322 := by omega
  have e23 : d + 300 + 23 = d + 323 := by omega
  have e26 : v + 1180 + 26 = v + 1206 := by omega
  have e28 : v + 1180 + 28 = v + 1208 := by omega
  rw [e4, e20, ar₃ (d + 304) (by omega), ar₃ (d + 320) (by omega), ← hfam] at hE₄ hp₄ hU₄ hO₄
  rw [e23] at hE₄
  rw [e28] at hp₄
  rw [e22] at hO₄
  rw [e26] at hk₄
  rw [← hLdef] at hp₄ hU₄
  have KK₄ : Keeps Vw Aw σ σ₄ := KK₃.trans (K₄.mono (fun x h => by
    simp only [hVw, win] at h ⊢; omega) fun B h => by
      simp only [hAw]; rcases h with h | h <;> omega)
  have hL₄' : σ₄.live = (d + 323) :: (d + 322) :: σ.live := by rw [hL₄, hσ₃L]
  -- the scope of the sorted entries
  rw [wp_scope, hp₄]
  have hl324 : d + 324 ∉ σ₄.live := by
    rw [hL₄']; simp [hlv (d + 324) (by omega) (by omega)]
  refine ⟨hl324, by rw [hU₄, hU₃]; omega, ?_⟩
  set σ₅ := σ₄.alloc (d + 324) L with hσ₅
  have hU₅ : σ₅.used = σ.used + (K.length + 1) + L + L := by
    rw [hσ₅, HState.used_alloc _ hl324, hU₄, hU₃]
  rw [wp_seq]
  refine (sortWithinBody_wp (t := v + 1240) (nv := v + 1206) (lv := v + 1208) (mv := v + 1206)
    (OFF := d + 322) (E := d + 323) (a := d + 330) (OUTE := d + 324) (M := K.length) (ls := fam) hM
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun B h₁ h₂ => by
      simp only [hσ₅, HState.alloc_live, hL₄', List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, hlv B (by omega) (by omega)⟩)
    (by rw [hU₅, hflen]; omega) (by simp [hσ₅, hk₄, hflen])
    (by show σ₄.var (v + 1208) = L; exact hp₄)
    (by simp [hσ₅, hk₄])
    (by rw [hσ₅, alloc_arr_ne (by omega), hO₄, hflen])
    (by rw [hσ₅, alloc_arr_ne (by omega), hE₄])
    (by simp only [hσ₅, HState.alloc_arr, ↓reduceIte, List.length_replicate, hLdef])).mono
    fun c₂ σ₆ ⟨hc₂, hO₆, K₆, hL₆, hU₆⟩ => ?_
  -- the state after the sort
  have KK₆ : Keeps Vw Aw σ σ₆ := (KK₄.alloc (Or.inr (Or.inr ⟨by omega, by omega⟩)) _).trans
    (K₆.mono (fun x h => by simp only [hVw, win] at h ⊢; omega) fun B h => by
      simp only [hAw]; rcases h with h | h <;> omega)
  have v₆ : ∀ x, (x < v + 1240 ∨ v + 1251 < x) → σ₆.var x = σ₄.var x := fun x hx => by
    rw [K₆.var x (by omega)]; rfl
  have a₆ : ∀ B, B ≠ d + 324 → (B < d + 330 ∨ d + 337 < B) → σ₆.arr B = σ₄.arr B :=
    fun B h₁ h₂ => by rw [K₆.arr B (by omega)]; exact alloc_arr_ne h₁ _
  have v₄ : ∀ x, (x < v + 1203 ∨ v + 1218 < x) → σ₄.var x = σ₃.var x := fun x hx =>
    K₄.var x (by simp only [win]; omega)
  have a₄ : ∀ B, B ≠ d + 322 → B ≠ d + 323 → σ₄.arr B = σ₃.arr B := fun B h₁ h₂ =>
    K₄.arr B (by omega)
  have e6u : σ₆.var (v + 1206) = K.length := by rw [v₆ _ (by omega), hk₄]
  have e6one : σ₆.var (v + 1201) = 1 := by
    rw [v₆ _ (by omega), v₄ _ (by omega)]; simp [hσ₃, hσ₂, hσ₁, h1]
  have e6L : σ₆.var (v + 1208) = L := by rw [v₆ _ (by omega), hp₄]
  have e6off : σ₆.arr (d + 322) = tab (K.length + 1) (offs fam) := by
    rw [a₆ _ (by omega) (by omega), hO₄]
  have e6ent : σ₆.arr (d + 323) = fam.flatten := by
    rw [a₆ _ (by omega) (by omega), hE₄]
  have e6114 : σ₆.arr (d + 114) = σ.arr (d + 114) := by
    rw [a₆ _ (by omega) (by omega), a₄ _ (by omega) (by omega)]; simp [hσ₃, hσ₂, hσ₁]
  have e6115 : σ₆.arr (d + 115) = σ.arr (d + 115) := by
    rw [a₆ _ (by omega) (by omega), a₄ _ (by omega) (by omega)]; simp [hσ₃, hσ₂, hσ₁]
  have hL₆' : σ₆.live = (d + 324) :: (d + 323) :: (d + 322) :: σ.live := by
    rw [hL₆, hσ₅, HState.alloc_live, hL₄']
  have hU₆' : σ₆.used = σ.used + (K.length + 1) + L + L := by rw [hU₆, hU₅]
  have hsL : (fam.map Lists.msetSort).flatten.length = L := length_flatten_map_msetSort fam
  -- `u + 1` again and the two copies
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, e6u, e6one]
  refine ⟨by omega, ?_⟩
  set σ₇ := σ₆.setVar (v + 1207) (K.length + 1) with hσ₇
  rw [wp_seq]
  refine (copyPre_wp (N := K.length + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by simp [hσ₇]) (by simp [hσ₇, e6one])
    (by simp [hσ₇, e6off]) (by simp [hσ₇, e6114]; omega) (by omega) (by omega)).mono
    fun c₃ σ₈ ⟨hc₃, hD₈, K₈, hL₈, hU₈⟩ => ?_
  have v₈ : ∀ x, x ≠ v + 1270 → x ≠ v + 1271 → x ≠ v + 1272 → σ₈.var x = σ₇.var x :=
    fun x h₁ h₂ h₃ => K₈.var x (by omega)
  refine (copyPre_wp (N := L) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by rw [v₈ _ (by omega) (by omega) (by omega)]; simp [hσ₇, e6L])
    (by rw [v₈ _ (by omega) (by omega) (by omega)]; simp [hσ₇, e6one])
    (by rw [K₈.arr _ (by omega)]; simp [hσ₇, hO₆, hsL])
    (by rw [K₈.arr _ (by omega)]; simp [hσ₇, e6115]; omega) (by omega) (by omega)).mono
    fun c₄ σ₉ ⟨hc₄, hD₉, K₉, hL₉, hU₉⟩ => ?_
  -- the final state
  have e7114 : σ₇.arr (d + 114) = σ.arr (d + 114) := by simp [hσ₇, e6114]
  have e7off : σ₇.arr (d + 322) = tab (K.length + 1) (offs fam) := by simp [hσ₇, e6off]
  have e8115 : σ₈.arr (d + 115) = σ.arr (d + 115) := by
    rw [K₈.arr _ (by omega)]; simp [hσ₇, e6115]
  have e8ent : σ₈.arr (d + 324) = (fam.map Lists.msetSort).flatten := by
    rw [K₈.arr _ (by omega)]; simp [hσ₇, hO₆]
  have e9114 : σ₉.arr (d + 114) = σ₈.arr (d + 114) := K₉.arr _ (by omega)
  rw [e7114, e7off] at hD₈
  rw [e8115, e8ent] at hD₉
  have hfr : ∀ B, B ≠ d + 322 → B ≠ d + 323 → B ≠ d + 324 →
      (((σ₉.free (d + 324)).free (d + 323)).free (d + 322)).arr B = σ₉.arr B := fun B h₁ h₂ h₃ => by
    rw [free_arr_ne h₁, free_arr_ne h₂, free_arr_ne h₃]
  have hv₉ : ∀ x, x ≠ v + 1270 → x ≠ v + 1271 → x ≠ v + 1272 → x ≠ v + 1207 →
      (((σ₉.free (d + 324)).free (d + 323)).free (d + 322)).var x = σ₆.var x :=
    fun x h₁ h₂ h₃ h₄ => by
      simp only [HState.free_var]
      rw [K₉.var x (by omega), v₈ x h₁ h₂ h₃, hσ₇, HState.setVar_var,
        Function.update_of_ne h₄]
  have hLτ : σ₉.live = (d + 324) :: (d + 323) :: (d + 322) :: σ.live := by
    rw [hL₉, hL₈, hσ₇, HState.setVar_live, hL₆']
  have a324 : (σ₉.arr (d + 324)).length = L := by
    rw [K₉.arr _ (by omega), e8ent, hsL]
  have a323 : ((σ₉.free (d + 324)).arr (d + 323)).length = L := by
    rw [free_arr_ne (by omega), K₉.arr _ (by omega), K₈.arr _ (by omega), hσ₇,
      HState.setVar_arr, e6ent]
  have a322 : (((σ₉.free (d + 324)).free (d + 323)).arr (d + 322)).length = K.length + 1 := by
    rw [free_arr_ne (by omega), free_arr_ne (by omega), K₉.arr _ (by omega),
      K₈.arr _ (by omega), e7off, length_tab]
  have hu₁ := HState.used_free σ₉ hLτ (by simp [hlv (d + 324) (by omega) (by omega)])
  have hu₂ := HState.used_free (σ₉.free (d + 324)) (A := d + 323) (L := (d + 322) :: σ.live)
    (by simp [hLτ]) (by simp [hlv (d + 323) (by omega) (by omega)])
  have hu₃ := HState.used_free ((σ₉.free (d + 324)).free (d + 323)) (A := d + 322)
    (L := σ.live) (by simp [hLτ]) (hlv (d + 322) le_rfl (by omega))
  have hU₉' : σ₉.used = σ.used + (K.length + 1) + L + L := by
    rw [hU₉, hU₈, hσ₇, HState.used_setVar, hU₆']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc₂, hflen, ← hLdef] at *
    omega
  · rw [hfr _ (by omega) (by omega) (by omega), e9114, hD₈]
    exact prefix_tab_ite (by simp) (by omega)
  · rw [hfr _ (by omega) (by omega) (by omega), hD₉]
    exact prefix_tab_ite hsL (by omega)
  · rw [hv₉ _ (by omega) (by omega) (by omega) (by omega), e6u]
  · rw [hv₉ _ (by omega) (by omega) (by omega) (by omega), e6L]
  · exact (((((KK₆.setVar (by simp only [hVw, win]; omega) _).trans
      (K₈.mono (fun x h => by simp only [hVw, win]; omega) fun B h => by
        simp only [hAw]; omega)).trans
      (K₉.mono (fun x h => by simp only [hVw, win]; omega) fun B h => by
        simp only [hAw]; omega)).free (by simp only [hAw]; omega)).free
      (by simp only [hAw]; omega)).free (by simp only [hAw]; omega)
  · rw [hfr _ (by omega) (by omega) (by omega), e9114, hD₈, length_tab]
  · rw [hfr _ (by omega) (by omega) (by omega), hD₉, length_tab]
  · simp [hLτ]
  · omega

end GraphLinear.PhasesMachine
