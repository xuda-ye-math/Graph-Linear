import GraphLinear.PhasesMachine.PrepCore
import GraphLinear.PhasesMachine.PrepPass
import GraphLinear.PhasesMachine.PrepLinks
import GraphLinear.Pilot.Code
import GraphLinear.BlocksMachine.Frames
import GraphLinear.Structured.Scopes

/-!
# The compact graph, its colours and the active set on the word RAM

The scoped part of the preparation of the phases (`components def::phases`, the input):
`prepScoped t a v d` allocates the scratch arrays `NM = d + 304`, `INV = d + 320` and
`K = d + 321`, runs the pass over the marks (`restPass`) and the rows of the compact graph
(`prepCore`), and stores `u = |V|` and `h =` the ones of the compact graph `J` in `v + 1000`,
`v + 1001` (`prepScoped_wp`: at most `115 n + 200 m + 110` operations). The active set `V` of
the remaining vertices is in `ORIG` in increasing order, the compact colours `colJ V sigRank`
in `COL`, the rows of `J` in `OFFJ`, `ADJJ`.
-/

namespace GraphLinear.PhasesMachine

open Finset Machine Blocks Structured Routines BlocksMachine Input Pilot Dense.Comp
open scoped Classical

variable {w : ℕ}

/-- The pass over the marks and the rows of the compact graph, in their scratch arrays. -/
def prepScoped (t a v d : ℕ) : Stmt :=
  .scope (d + 304) t <| .scope (d + 320) t <| .scope (d + 321) (v + 1200) <|
    .seq (restPass t v d) <| .seq (prepCore a v d) <|
    .seq (.alu .mul (v + 1000) (v + 1206) (v + 204))
      (.alu .mul (v + 1001) (v + 1208) (v + 204))

set_option maxHeartbeats 400000 in
/-- **The compact graph, its colours and the active set.** -/
theorem prepScoped_wp {t a v d n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {I : Residual.Input n} {σ : HState} (hes : IsEdgeList X es) (hnd : I.names.Nodup)
    (hR : HasRows t a n (Incidence.vals es) σ) (hN : Dense.Named v d I σ)
    (hsr : ∀ x ∈ Residual.rest I, (σ.arr (d + 10))[x.val]? = some (Residual.sigRank X I x))
    (ht : t + 5 ≤ v ∨ v + 6000 ≤ t) (ha : a + 4 ≤ d ∨ d + 2000 ≤ a)
    (h204 : σ.var (v + 204) = 1) (h0 : σ.var (v + 1200) = 0) (h1 : σ.var (v + 1201) = 1)
    (h101 : (σ.arr (d + 101)).length = n) (h102 : (σ.arr (d + 102)).length = n)
    (h114 : (σ.arr (d + 114)).length = n + 1) (h115 : (σ.arr (d + 115)).length = 2 * es.length)
    (hdead : Dead (d + 300) 100 σ) (hcap : σ.used + 40 * (n + es.length + 1) < 2 ^ w) :
    WP w (prepScoped t a v d) (fun c τ => c ≤ 115 * n + 200 * es.length + 110 ∧
      τ.var (v + 1000) = #(Residual.rest I) ∧
      τ.var (v + 1001) = onesOn (matJ (Residual.restGraph X I) (Residual.rest I)) univ ∧
      BlocksMachine.RowsAt (matJ (Residual.restGraph X I) (Residual.rest I)) (d + 114) (d + 115)
        τ ∧
      ColAt (colJ (Residual.rest I) (Residual.sigRank X I)) (d + 102) τ ∧
      List.ofFn (fun a : Fin #(Residual.rest I) =>
        ((Residual.rest I).orderEmbOfFin rfl a).val) <+: τ.arr (d + 101) ∧
      Keeps (fun x => x = v + 1000 ∨ x = v + 1001 ∨ win v 1200 1400 x)
        (fun B => B = d + 101 ∨ B = d + 102 ∨ B = d + 114 ∨ B = d + 115 ∨
          d + 300 ≤ B ∧ B < d + 400) σ τ ∧
      τ.live = σ.live ∧ (τ.arr (d + 101)).length = n ∧ (τ.arr (d + 102)).length = n ∧
      (τ.arr (d + 114)).length = n + 1 ∧ (τ.arr (d + 115)).length = 2 * es.length ∧
      ∀ B, d + 300 ≤ B → B < d + 400 → τ.arr B = []) σ := by
  -- the data
  set N := I.names.map Fin.val with hNdef
  set K := (restList I).map Fin.val with hKdef
  have hKnd : K.Nodup := nodup_restList.map Fin.val_injective
  have hKlt : ∀ x ∈ K, x < n := by
    intro y hy; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact x.2
  have hKN : K.length + N.length = n := by
    simpa [hKdef, hNdef] using length_restList_add_of_nodup hnd
  have hKlen : K.length = #(Residual.rest I) := PrepRows.length_restVals I
  have hRows : Dense.Comp.RowsAt a n (Dense.rowsN es) σ := rowsAt_of_hasRows hes hR
  have hS : (K.map fun x => (Dense.rowsN es x).length).sum ≤ 2 * es.length := by
    rw [← ofsR_rowsN]; exact sum_length_le hKnd hKlt
  have h4len : (σ.arr (d + 4)).length = n := by rw [hN.marks]; simp
  have hmk : ∀ z, (σ.arr (d + 4))[z]?.getD 0 = markFn I z := fun z => by
    rw [hN.marks]; exact ofFn_marks_getD z
  have hmarked : marked (markFn I) n = K := by rw [hKdef, map_val_restList]; rfl
  have hn : σ.var t = n := hR.var_n
  have hdl : ∀ B, d + 300 ≤ B → B < d + 400 → B ∉ σ.live ∧ σ.arr B = [] := fun B h₁ h₂ => by
    have := hdead (B - (d + 300)) (by omega)
    rwa [show d + 300 + (B - (d + 300)) = B by omega] at this
  -- the scratch arrays of the pass over the marks
  rw [prepScoped, wp_scope, hn]
  have hl304 : d + 304 ∉ σ.live := (hdl (d + 304) (by omega) (by omega)).1
  refine ⟨hl304, by omega, ?_⟩
  set σ₃ := σ.alloc (d + 304) n with hσ₃
  rw [wp_scope, show σ₃.var t = n from hn]
  have hl320 : d + 320 ∉ σ₃.live := by
    simp [hσ₃, (hdl (d + 320) (by omega) (by omega)).1]
  have hU₃ : σ₃.used = σ.used + n := by rw [hσ₃, HState.used_alloc _ hl304]
  refine ⟨hl320, by rw [hU₃]; omega, ?_⟩
  set σ₄ := σ₃.alloc (d + 320) n with hσ₄
  rw [wp_scope, show σ₄.var (v + 1200) = 0 from h0]
  have hl321 : d + 321 ∉ σ₄.live := by
    simp [hσ₄, hσ₃, (hdl (d + 321) (by omega) (by omega)).1]
  have hU₄ : σ₄.used = σ.used + n + n := by rw [hσ₄, HState.used_alloc _ hl320, hU₃]
  refine ⟨hl321, by rw [hU₄]; omega, ?_⟩
  set σ₅ := σ₄.alloc (d + 321) 0 with hσ₅
  have hU₅ : σ₅.used = σ.used + n + n := by rw [hσ₅, HState.used_alloc _ hl321, hU₄]; rfl
  have hL₅ : σ₅.live = (d + 321) :: (d + 320) :: (d + 304) :: σ.live := by
    simp [hσ₅, hσ₄, hσ₃]
  have ar₅ : ∀ B, B ≠ d + 304 → B ≠ d + 320 → B ≠ d + 321 → σ₅.arr B = σ.arr B :=
    fun B b₂ b₃ b₄ => by simp only [hσ₅, hσ₄, hσ₃, HState.alloc_arr, b₂, b₃, b₄, ↓reduceIte]
  -- the pass over the marks
  rw [wp_seq]
  refine (restPass_wp (n := n) (mk := markFn I) (L := (d + 320) :: (d + 304) :: σ.live) ht
    (by show σ.var t = n; exact hn) (by show σ.var (v + 1201) = 1; exact h1)
    (fun z => by rw [ar₅ _ (by omega) (by omega) (by omega), hmk])
    (by rw [ar₅ _ (by omega) (by omega) (by omega), h4len])
    (fun x hx hm => by
      rw [ar₅ _ (by omega) (by omega) (by omega)]
      have hr : (⟨x, hx⟩ : Fin n) ∈ Residual.rest I := by
        by_contra hc; rw [markFn_val (I := I) ⟨x, hx⟩] at hm; simp [hc] at hm
      have := hsr _ hr
      by_contra hc
      rw [List.getElem?_eq_none (show (σ.arr (d + 10)).length ≤ x by omega)] at this
      exact absurd this (by simp))
    (by rw [ar₅ _ (by omega) (by omega) (by omega), h101])
    (by rw [ar₅ _ (by omega) (by omega) (by omega), h102])
    (by simp [hσ₅, hσ₄, hσ₃]) (by simp [hσ₅, hσ₄]) (by simp [hσ₅]) hL₅
    (by simp [(hdl (d + 321) (by omega) (by omega)).1]) (by rw [hU₅]; omega)).mono
    fun c₂ σ₆ ⟨hc₂, hK₆, hu₆, l320, hinv₆, hcm₆, l101, ho₆, l102, hcol₆, K₆, hL₆, hU₆⟩ => ?_
  rw [hmarked] at hK₆ hu₆ hinv₆ ho₆ hcol₆ hU₆
  have v₆ : ∀ x, x ≠ v + 1206 → (x < v + 1220 ∨ v + 1223 < x) → σ₆.var x = σ.var x :=
    fun x h₁ h₂ => by rw [K₆.var x (by simp only [win]; omega)]; rfl
  have a₆ : ∀ B, B ≠ d + 101 → B ≠ d + 102 → B ≠ d + 304 → B ≠ d + 320 →
      B ≠ d + 321 → σ₆.arr B = σ.arr B := fun B b₂ b₃ b₄ b₅ b₆ => by
    rw [K₆.arr B (by omega), ar₅ B b₄ b₅ b₆]
  have hL₆' : σ₆.live = (d + 321) :: (d + 320) :: (d + 304) :: σ.live := by rw [hL₆, hL₅]
  have hU₆' : σ₆.used = σ.used + n + n + K.length := by rw [hU₆, hU₅]
  have hKn : K.length ≤ n := by omega
  -- the marks of the names and the indices in the terms of the specification
  have hmkf' : ∀ z, z < n → ((fun z => (σ₆.arr (d + 304))[z]?.getD 0) z = 0 ↔
      markFn I z ≠ 0) := fun z hz => by
    simp only [hcm₆, getD_tab _ hz]
    split_ifs with h <;> simp [h]
  have hposf' : ∀ b : Fin #(Residual.rest I),
      (fun z => (σ₆.arr (d + 320))[z]?.getD 0) ((Residual.rest I).orderEmbOfFin rfl b).val =
        b.val := fun b => by
    have hb : b.val < K.length := by rw [hKlen]; exact b.2
    have := hinv₆ b.val hb
    rw [show K[b.val] = ((Residual.rest I).orderEmbOfFin rfl b).val from
      PrepRows.getElem_restVals I b] at this
    exact this
  -- the rows of the compact graph
  rw [wp_seq]
  refine (WP.dead_nil (prepCore_wp (R := Dense.rowsN es) (K := K)
    (hRows.of_eq (a₆ _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (a₆ _ (by omega) (by omega) (by omega) (by omega) (by omega)))
    hKlt hKn ha hK₆ hu₆
    (by rw [v₆ _ (by omega) (by omega), h0]) (by rw [v₆ _ (by omega) (by omega), h1])
    (by rw [hcm₆, length_tab]) l320
    (fun B h₁ h₂ => ⟨by
        rw [hL₆']; simp only [List.mem_cons, not_or]
        exact ⟨by omega, by omega, by omega, (hdl B (by omega) h₂).1⟩,
      by rw [a₆ B (by omega) (by omega) (by omega) (by omega) (by omega)]
         exact (hdl B (by omega) h₂).2⟩)
    (PrepRows.lt_of_mem_restFam hes hmkf' hposf')
    (by rw [a₆ _ (by omega) (by omega) (by omega) (by omega) (by omega), h114]
        omega)
    (by rw [a₆ _ (by omega) (by omega) (by omega) (by omega) (by omega), h115]
        exact hS)
    (by rw [hU₆']; omega) (by rw [ofsR_rowsN]; omega))).mono
    fun c₃ σ₇ ⟨⟨hc₃, hoff₇, hadj₇, hu₇, hh₇, K₇, l114, l115, hL₇, hU₇⟩, hD₇⟩ => ?_
  have v₇ : ∀ x, (x < v + 1200 ∨ v + 1400 ≤ x) → σ₇.var x = σ.var x := fun x hx => by
    rw [K₇.var x (by simp only [win]; omega), v₆ x (by omega) (by omega)]
  have e7one : σ₇.var (v + 204) = 1 := by rw [v₇ _ (by omega), h204]
  -- the sizes and the freed scratch arrays
  wp_simp [hu₇, hh₇, e7one]
  simp only [Nat.mul_one]
  have hrows : (rawFam (Dense.rowsN es) (fun z => (σ₆.arr (d + 304))[z]?.getD 0)
        (fun z => (σ₆.arr (d + 320))[z]?.getD 0) K).map Lists.msetSort =
      rowsOf (matJ (Residual.restGraph X I) (Residual.rest I)) :=
    PrepRows.map_msetSort_restFam hes hmkf' hposf'
  have hones : (rawFam (Dense.rowsN es) (fun z => (σ₆.arr (d + 304))[z]?.getD 0)
        (fun z => (σ₆.arr (d + 320))[z]?.getD 0) K).flatten.length =
      onesOn (matJ (Residual.restGraph X I) (Residual.rest I)) univ :=
    PrepRows.length_flatten_restFam hes hmkf' hposf'
  have hoffs : offs (rawFam (Dense.rowsN es) (fun z => (σ₆.arr (d + 304))[z]?.getD 0)
        (fun z => (σ₆.arr (d + 320))[z]?.getD 0) K) =
      offs (rowsOf (matJ (Residual.restGraph X I) (Residual.rest I))) :=
    funext fun i => PrepRows.offs_restFam hes hmkf' hposf' i
  have hLS : (rawFam (Dense.rowsN es) (fun z => (σ₆.arr (d + 304))[z]?.getD 0)
        (fun z => (σ₆.arr (d + 320))[z]?.getD 0) K).flatten.length ≤ 2 * es.length :=
    (length_flatten_rawFam_le K).trans hS
  have a₇ : ∀ B, B ≠ d + 114 → B ≠ d + 115 → (B < d + 322 ∨ d + 400 ≤ B) →
      σ₇.arr B = σ₆.arr B := fun B h₁ h₂ h₃ => K₇.arr B (by omega)
  have hL₇' : σ₇.live = (d + 321) :: (d + 320) :: (d + 304) :: σ.live := by rw [hL₇, hL₆']
  set W : ℕ → Prop := fun x => x = v + 1000 ∨ x = v + 1001 ∨ win v 1200 1400 x with hW
  set Bw : ℕ → Prop := fun B => B = d + 101 ∨ B = d + 102 ∨ B = d + 114 ∨ B = d + 115 ∨
    d + 300 ≤ B ∧ B < d + 400 with hBw
  have KK₅ : Keeps W Bw σ σ₅ :=
    (((Keeps.refl σ).alloc (by simp only [hBw]; omega) _).alloc
      (by simp only [hBw]; omega) _).alloc (by simp only [hBw]; omega) _
  have KK₇ : Keeps W Bw σ σ₇ :=
    (KK₅.trans (K₆.mono (fun x h => by simp only [hW, win] at h ⊢; omega) fun B h => by
      simp only [hBw]; omega)).trans
      (K₇.mono (fun x h => by simp only [hW]; exact Or.inr (Or.inr h))
        fun B h => by simp only [hBw]; omega)
  have hfr : ∀ τ : HState, ∀ B, B ≠ d + 304 → B ≠ d + 320 → B ≠ d + 321 →
      (((τ.free (d + 321)).free (d + 320)).free (d + 304)).arr B = τ.arr B :=
    fun τ B h₁ h₂ h₃ => by simp [h₁, h₂, h₃]
  refine ⟨by omega, by omega, by omega, hKlen, hones, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hfr _ _ (by omega) (by omega) (by omega)]
    simp only [HState.setVar_arr]
    rw [← hoffs, ← hKlen]
    exact hoff₇
  · rw [hfr _ _ (by omega) (by omega) (by omega)]
    simp only [HState.setVar_arr]
    rw [← hrows]
    exact hadj₇
  · simp only [ColAt]
    rw [hfr _ _ (by omega) (by omega) (by omega)]
    simp only [HState.setVar_arr]
    rw [a₇ _ (by omega) (by omega) (by omega)]
    rw [PrepRows.ofFn_colJ X I (f := fun x => (σ₅.arr (d + 10))[x]?.getD 0) (fun x hx => by
      rw [ar₅ _ (by omega) (by omega) (by omega), hsr x hx]; rfl), ← hKdef, ← hcol₆]
    exact List.take_prefix _ _
  · rw [PrepRows.ofFn_orderEmb_val, ← hKdef, a₇ _ (by omega) (by omega) (by omega), ← ho₆]
    exact List.take_prefix _ _
  · exact ((((KK₇.setVar (Or.inl rfl) _).setVar (Or.inr (Or.inl rfl))
      _).free (by simp only [hBw]; omega)).free (by simp only [hBw]; omega)).free
      (by simp only [hBw]; omega)
  · simp [hL₇']
  · rw [a₇ _ (by omega) (by omega) (by omega), l101]
  · rw [a₇ _ (by omega) (by omega) (by omega), l102]
  · rw [l114, a₆ _ (by omega) (by omega) (by omega) (by omega) (by omega), h114]
  · rw [l115, a₆ _ (by omega) (by omega) (by omega) (by omega) (by omega), h115]
  · intro B hB₁ hB₂
    split_ifs with h₁ h₂ h₃
    · rfl
    · rfl
    · rfl
    · have hd := hdl B hB₁ hB₂
      have h6 : σ₆.arr B = [] := by
        rw [a₆ _ (by omega) (by omega) h₁ h₂ h₃]; exact hd.2
      exact hD₇ B (by rw [hL₆']; simp [h₁, h₂, h₃, hd.1]) h6

end GraphLinear.PhasesMachine
