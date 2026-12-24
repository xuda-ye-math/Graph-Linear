import GraphLinear.PhasesMachine.PieceSel

/-!
# The pass of the selection

`selPass pol v d cnt SEL REN` runs over the points `x < u` (`u` in `v + 1000`) of a compact cut
matrix with its components in the block (`CompsAt`): the order of the component of `x` is
`COFF[CID[x] + 1] - COFF[CID[x]]`, compared with the bound `B` in `v + 1201` (`selCond`); a
selected point is appended to `SEL` at the count `cnt` and the table `REN[x] := cnt + 1` is
written. For the set `K` of the selected points the pass leaves `#K` in `cnt`, the points of `K`
in increasing order as a prefix of `SEL` and the table `renN K` in `REN`, in at most
`16 u + 3` operations (`selPass_wp`). Variables: `v + 1240, …, v + 1247`.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Machine
open scoped Classical

/-- The test of the order `l` (in `v + 1246`) of a component against `B` (in `v + 1201`) into
`v + 1247`. -/
def selTest (pol : Bool) (v : ℕ) : Stmt :=
  if pol then .alu .lt (v + 1247) (v + 1246) (v + 1201)
  else .alu .lt (v + 1247) (v + 1201) (v + 1246)

/-- One point of the selection (the point in `v + 1240`). -/
def selBody (pol : Bool) (v d cnt SEL REN : ℕ) : Stmt :=
  .seq (.load (v + 1242) (d + 108) (v + 1240)) <|
  .seq (.load (v + 1243) (d + 109) (v + 1242)) <|
  .seq (.alu .add (v + 1244) (v + 1242) (v + 204)) <|
  .seq (.load (v + 1245) (d + 109) (v + 1244)) <|
  .seq (.alu .sub (v + 1246) (v + 1245) (v + 1243)) <|
  .seq (selTest pol v) <|
  .ite (v + 1247) (.seq (.store SEL cnt (v + 1240)) <| .seq (.alu .add cnt cnt (v + 204)) <|
      .store REN (v + 1240) cnt) .skip

/-- The pass of the selection over the points `x < u`. -/
def selPass (pol : Bool) (v d cnt SEL REN : ℕ) : Stmt :=
  forLoop (v + 1240) (v + 1000) (v + 1241) (v + 204) (selBody pol v d cnt SEL REN)

namespace PieceSelPass

theorem wp_selTest {w : ℕ} (pol : Bool) (v : ℕ) {Q : ℕ → HState → Prop} {ρ : HState}
    (hw : 1 < 2 ^ w)
    (h : Q 1 (ρ.setVar (v + 1247)
      (if selCond pol (ρ.var (v + 1201)) (ρ.var (v + 1246)) then 1 else 0))) :
    WP w (selTest pol v) Q ρ := by
  cases pol <;>
    simp only [selTest, selCond, wp_alu, AluOp.eval, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    exact ⟨by split_ifs <;> omega, h⟩

theorem assigns_selBody {pol : Bool} {v d cnt SEL REN x : ℕ}
    (h : (selBody pol v d cnt SEL REN).Assigns x) :
    x = cnt ∨ v + 1242 ≤ x ∧ x ≤ v + 1247 := by
  cases pol <;> simp [selBody, selTest, Stmt.Assigns] at h <;> omega

end PieceSelPass

open PieceSel PieceSelPass in
/-- **The pass of the selection.** For the set `K` of the points whose component order passes
the test `selCond pol B` (`B` in `v + 1201`), the pass leaves `#K` in `cnt`, the points of `K` in
increasing order as a prefix of `SEL` and the table `renN K` in the zeroed array `REN` of `u`
cells, in at most `16 u + 3` operations. -/
theorem selPass_wp (pol : Bool) {w v d cnt SEL REN u B : ℕ} {E : Mat u}
    {Ts : List (List (Fin u))} {K : Finset (Fin u)} {σ : HState} (hT : IsCompList E Ts)
    (hK : ∀ x : Fin u, x ∈ K ↔ selCond pol B #(Components.compAt (offDiag E) univ x))
    (hu : σ.var (v + 1000) = u) (h1 : σ.var (v + 204) = 1) (hB : σ.var (v + 1201) = B)
    (h0 : σ.var cnt = 0)
    (hc : cnt ≠ v + 1000 ∧ cnt ≠ v + 204 ∧ cnt ≠ v + 1201 ∧ (cnt < v + 1240 ∨ v + 1248 ≤ cnt))
    (hcid : List.ofFn (fun a : Fin u => Ts.findIdx fun T => decide (a ∈ T)) <+: σ.arr (d + 108))
    (hcoff : tab (Ts.length + 1) (offs (Ts.map (List.map Fin.val))) <+: σ.arr (d + 109))
    (hsel : #K ≤ (σ.arr SEL).length) (hren : σ.arr REN = List.replicate u 0)
    (hSR : SEL ≠ REN) (hS : SEL ≠ d + 108 ∧ SEL ≠ d + 109) (hR : REN ≠ d + 108 ∧ REN ≠ d + 109)
    (hw : u + 1 < 2 ^ w) :
    WP w (selPass pol v d cnt SEL REN) (fun k τ => k ≤ 16 * u + 3 ∧ τ.var cnt = #K ∧
      List.ofFn (fun b : Fin #K => (K.orderEmbOfFin rfl b).val) <+: τ.arr SEL ∧
      τ.arr REN = tab u (renN K) ∧
      Fr (fun x => x = cnt ∨ v + 1240 ≤ x ∧ x < v + 1248) (fun A => A = SEL ∨ A = REN) σ τ)
      σ := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hTl := length_le hT
  have nW : ∀ x, x ≠ cnt → x < v + 1240 ∨ v + 1248 ≤ x →
      ¬ (x = cnt ∨ v + 1240 ≤ x ∧ x < v + 1248) := fun x h h' e => by omega
  have nB : ∀ A, A ≠ SEL → A ≠ REN → ¬ (A = SEL ∨ A = REN) := fun A h h' e => by tauto
  refine forLoop_wp_const u (fun k ρ => ρ.var cnt = rankIn K k ∧
      (List.range k).filter (fun x => decide (x ∈ K.image Fin.val)) <+: ρ.arr SEL ∧
      ρ.arr REN = tab u (fun x => if x < k then renN K x else 0) ∧
      Fr (fun x => x = cnt ∨ v + 1240 ≤ x ∧ x < v + 1248) (fun A => A = SEL ∨ A = REN) σ ρ) 13
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun h => by have := assigns_selBody h; omega) (fun h => by have := assigns_selBody h; omega)
    (fun h => by have := assigns_selBody h; omega) hu h1 (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro k ρ x ⟨a, b, b', f⟩
    refine ⟨by simp only [HState.setVar_apply, show cnt ≠ v + 1240 by omega, ↓reduceIte]; exact a,
      b, b', f.trans (Fr.setVar _ (Or.inr ⟨by omega, by omega⟩) _)⟩
  · rintro k ρ x ⟨a, b, b', f⟩
    refine ⟨by simp only [HState.setVar_apply, show cnt ≠ v + 1241 by omega, ↓reduceIte]; exact a,
      b, b', f.trans (Fr.setVar _ (Or.inr ⟨by omega, by omega⟩) _)⟩
  · refine ⟨by rw [h0, rankIn]; simp, by simp, ?_, Fr.refl σ⟩
    rw [hren, replicate_eq_tab]
    exact tab_congr fun i _ => by simp
  · rintro k ρ hk ⟨hcnt, hS', hR', hf⟩ hi hlim hone
    have a108 : ρ.arr (d + 108) = σ.arr (d + 108) := hf.arr _ (nB _ (Ne.symm hS.1) (Ne.symm hR.1))
    have a109 : ρ.arr (d + 109) = σ.arr (d + 109) := hf.arr _ (nB _ (Ne.symm hS.2) (Ne.symm hR.2))
    have lS : (ρ.arr SEL).length = (σ.arr SEL).length := hf.len SEL
    have lR : (ρ.arr REN).length = u := by rw [hR']; simp
    have hB' : ρ.var (v + 1201) = B := by rw [hf.var _ (nW _ (Ne.symm c3) (by omega)), hB]
    obtain ⟨c, hcl, l1, g1, l3, hsub⟩ := comp_read hT hcid hcoff ⟨k, hk⟩
    simp only at l1 g1
    have hcard : #(Components.compAt (offDiag E) univ ⟨k, hk⟩) ≤ u :=
      (card_le_univ _).trans (by simp)
    unfold selBody
    wp_simp [hi, a108, a109, g1, hone, hsub]
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    refine wp_selTest pol v (by omega) ?_
    have n2 : cnt ≠ v + 1242 := by omega
    have n3 : cnt ≠ v + 1243 := by omega
    have n4 : cnt ≠ v + 1244 := by omega
    have n5 : cnt ≠ v + 1245 := by omega
    have n6 : cnt ≠ v + 1246 := by omega
    have n7 : cnt ≠ v + 1247 := by omega
    have n0 : v + 1240 ≠ cnt := by omega
    wp_simp [hB', n2, n3, n4, n5, n6, n7, n0, hcnt, hone, hi, hSR, Ne.symm hSR]
    by_cases hm : (⟨k, hk⟩ : Fin u) ∈ K
    · have hs := (hK _).1 hm
      have hkm : k ∈ K.image Fin.val := (mem_image_val hk).2 hm
      have hlt := rankIn_lt_card K hkm
      have hKu : #K ≤ u := (card_le_univ K).trans (by simp)
      simp only [hs, ↓reduceIte, one_ne_zero]
      refine ⟨by omega, by omega, by rw [lR]; exact hk, by omega, ?_, ?_, ?_, ?_⟩
      · simp only [rankIn_succ, hkm, ↓reduceIte]
      · simp only [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, hkm,
          decide_true, ↓reduceIte]
        exact SymPass.prefix_set hS' (length_filter_range K k).symm (by omega)
      · rw [hR', ← tab_ren_step]
        simp [renN, hkm]
      · refine fr_step hf (fun x hx => ?_) (fun A hA => ?_) (fun A => ?_) (by simp) (by simp)
          (by simp) (by simp) (by simp)
        · simp only [HState.setVar_apply, HState.setArr_var]
          split_ifs <;> first | rfl | omega
        · simp only [HState.setArr_arr, HState.setVar_arr]
          split_ifs <;> first | rfl | tauto
        · simp only [HState.setArr_arr, HState.setVar_arr]
          split_ifs <;> simp_all
    · have hs : ¬ selCond pol B #(Components.compAt (offDiag E) univ ⟨k, hk⟩) :=
        fun h => hm ((hK _).2 h)
      have hkm : k ∉ K.image Fin.val := fun h => hm ((mem_image_val hk).1 h)
      simp only [hs, ↓reduceIte]
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · simp only [rankIn_succ, hkm, ↓reduceIte, Nat.add_zero]
      · simp only [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, hkm,
          decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact hS'
      · rw [hR']
        exact tab_congr fun i _ => by
          by_cases h : i = k
          · subst h; simp [renN, hkm]
          · by_cases h' : i < k
            · simp [h', show i < k + 1 by omega]
            · simp [h', show ¬ i < k + 1 by omega]
      · refine fr_step hf (fun x hx => ?_) (fun A hA => rfl) (fun A => rfl) (by simp) (by simp)
          (by simp) (by simp) (by simp)
        simp only [HState.setVar_apply]
        split_ifs <;> first | rfl | omega
  · rintro c ρ hc ⟨hcnt, hS', hR', hf⟩ - - - -
    refine ⟨by omega, by rw [hcnt, rankIn_of_le K le_rfl], ?_, ?_, hf⟩
    · rw [← filter_range_eq K rfl]
      exact hS'
    · rw [hR']
      exact tab_congr fun i hi => by simp [hi]

end GraphLinear.PhasesMachine
