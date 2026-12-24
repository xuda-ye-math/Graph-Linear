import GraphLinear.PhasesMachine.RestrictTail
import GraphLinear.PhasesMachine.PieceSelPass
import GraphLinear.PhasesMachine.PiecesRun

/-!
# The routine `restrict` of the phases

components def::phases step 3 on the word RAM: the survivors `S = survSet E t` (the points of
the components of order more than `2 t`) by the selection pass (`selPass` with the test
`2 t < order`), the rows of `compressMat M S`, the colours and the active set of the survivors,
the rows copied back and the sizes (`restrictTail`), and `off := off + r`.

`restrictImpl_spec`: the routine meets `RestrictSpec`; the hypothesis `u ≤ |COL|` of the
contract gives room for the `#S` new colours, since the frame keeps the length of every array.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Machine
open scoped Classical

/-- The restriction after the selection: the scratch arrays `NOFF = d + 302` (`s + 1` cells)
and `NADJ = d + 303` (`h` cells), the restricted rows (their ones saved in `v + 1001`), the
colours and the active set, the sizes `s = u - r`, `s + 1`, `h'` again in `v + 1205`,
`v + 1204`, `v + 1203`, the copies back. -/
def restrictTail (v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 1204) (v + 1205) (v + 204)) <|
  .scope (d + 302) (v + 1204) <| .scope (d + 303) (v + 1001) <|
  .seq (compRows v (d + 104) (d + 105) (d + 300) (d + 302) (d + 303)) <|
  .seq (.alu .mul (v + 1001) (v + 1203) (v + 204)) <|
  .seq (colsBlock v d) <|
  .seq (.alu .sub (v + 1205) (v + 1000) (v + 208)) <|
  .seq (.alu .add (v + 1204) (v + 1205) (v + 204)) <|
  .seq (.alu .mul (v + 1203) (v + 1001) (v + 204)) (restrictBack v d)

open PiecesTail in
/-- **The restriction after the selection.** From the survivors `S` (in increasing order in
`SEL`, the table `renN S` in `REN`, `#S` in `v + 1205`), the rows of `M`, the colours `q < u` and
the active set `o`: the rows of `compressMat M S` in `OFFA`, `ADJA` with its sizes in
`v + 1000`, `v + 1001`, the colours of the survivors in `COL` and the filtered active set in
`ORIG`, in at most `100 (u + h + 1)` operations. -/
theorem restrictTail_wp {w v d u : ℕ} {M : Mat u} {S : Finset (Fin u)} {q : Fin u → ℕ}
    {o : List ℕ} {ρ : HState} (hu : ρ.var (v + 1000) = u)
    (hh : ρ.var (v + 1001) = onesOn M univ) (h1 : ρ.var (v + 204) = 1)
    (hs : ρ.var (v + 1205) = #S) (h1203 : ρ.var (v + 1203) = 0)
    (h208 : ρ.var (v + 208) + #S = u)
    (hrows : RowsAt M (d + 104) (d + 105) ρ) (hq : ColAt q (d + 103) ρ) (hqu : ∀ x, q x < u)
    (ho : o.length = u) (hop : o <+: ρ.arr (d + 101))
    (hsel : List.ofFn (fun b : Fin #S => (S.orderEmbOfFin rfl b).val) <+: ρ.arr (d + 301))
    (hren : ρ.arr (d + 300) = tab u (renN S)) (hcol : u ≤ (ρ.arr (d + 102)).length)
    (hdead : Dead (d + 302) 8 ρ) (hcap : ρ.used + 7 * u + onesOn M univ + 2 < 2 ^ w)
    (hw : 3 * u + 2 * onesOn M univ + 2 < 2 ^ w) :
    WP w (restrictTail v d) (fun k τ => k ≤ 100 * (u + onesOn M univ + 1) ∧
      τ.var (v + 1000) = #S ∧ τ.var (v + 1001) = onesOn (compressMat M S rfl) univ ∧
      RowsAt (compressMat M S rfl) (d + 104) (d + 105) τ ∧
      ColAt (fun b => Rank.rankIn (S.image q) (q (S.orderEmbOfFin rfl b))) (d + 102) τ ∧
      ((List.finRange u).filter (· ∈ S)).map (fun a : Fin u => o.getD a.val 0) <+:
        τ.arr (d + 101) ∧
      Fr (fun x => x = v + 1000 ∨ x = v + 1001 ∨ win v 1200 1400 x)
        (fun B => B = d + 101 ∨ B = d + 102 ∨ B = d + 104 ∨ B = d + 105 ∨
          d + 302 ≤ B ∧ B < d + 310) ρ τ) ρ := by
  have hSu : #S ≤ u := (card_le_univ S).trans (by simp)
  have hh' := onesOn_compress_le M S rfl
  have d0 := hdead 0 (by omega)
  have d1 := hdead 1 (by omega)
  simp only [Nat.add_zero, show d + 302 + 1 = d + 303 by omega] at d0 d1
  unfold restrictTail
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, hs, h1]
  refine ⟨by omega, ?_⟩
  have l0 : d + 302 ∉ (ρ.setVar (v + 1204) (#S + 1)).live := by simpa using d0.1
  refine (wp_scope_fr (N := #S + 1)
    (W := fun x => x = v + 1000 ∨ x = v + 1001 ∨ win v 1200 1400 x)
    (B := fun B => B = d + 101 ∨ B = d + 102 ∨ B = d + 104 ∨ B = d + 105 ∨
      d + 302 ≤ B ∧ B < d + 310)
    (Q := fun k τ => 1 + k ≤ 100 * (u + onesOn M univ + 1) ∧
      τ.var (v + 1000) = #S ∧ τ.var (v + 1001) = onesOn (compressMat M S rfl) univ ∧
      RowsAt (compressMat M S rfl) (d + 104) (d + 105) τ ∧
      ColAt (fun b => Rank.rankIn (S.image q) (q (S.orderEmbOfFin rfl b))) (d + 102) τ ∧
      ((List.finRange u).filter (· ∈ S)).map (fun a : Fin u => o.getD a.val 0) <+:
        τ.arr (d + 101))
    l0 (by simpa using d0.2) (by simp) (by simp; omega) ?_).mono
    fun k τ ⟨⟨hk, p1, p2, p3, p4, p5⟩, hf⟩ =>
      ⟨hk, p1, p2, p3, p4, p5, (Fr.setVar ρ (Or.inr (Or.inr ⟨by omega, by omega⟩)) _).trans hf⟩
  have l1 : d + 303 ∉ ((ρ.setVar (v + 1204) (#S + 1)).alloc (d + 302) (#S + 1)).live := by
    simpa using d1.1
  refine (wp_scope_fr (N := onesOn M univ)
    (W := fun x => x = v + 1000 ∨ x = v + 1001 ∨ win v 1200 1400 x)
    (B := fun B => B = d + 101 ∨ B = d + 102 ∨ B = d + 104 ∨ B = d + 105 ∨
      d + 302 ≤ B ∧ B < d + 310)
    (Q := fun k τ => 1 + (k + (#S + 1) + 1) ≤ 100 * (u + onesOn M univ + 1) ∧
      τ.var (v + 1000) = #S ∧ τ.var (v + 1001) = onesOn (compressMat M S rfl) univ ∧
      RowsAt (compressMat M S rfl) (d + 104) (d + 105) τ ∧
      ColAt (fun b => Rank.rankIn (S.image q) (q (S.orderEmbOfFin rfl b))) (d + 102) τ ∧
      ((List.finRange u).filter (· ∈ S)).map (fun a : Fin u => o.getD a.val 0) <+:
        τ.arr (d + 101))
    l1 (by simpa using d1.2) (by simp [hh]) (by rw [HState.used_alloc _ l0]; simp; omega)
    ?_).mono fun k τ ⟨⟨hk, p1, p2, p3, p4, p5⟩, hf⟩ => ⟨⟨hk, by simpa using p1,
      by simpa using p2, RowsAt.of_eq p3 (by simp) (by simp),
      by unfold ColAt at p4 ⊢; simpa using p4, by simpa using p5⟩, hf⟩
  rw [wp_seq]
  refine (compRows_wp (M := M) (K := S)
    (σ := ((ρ.setVar (v + 1204) (#S + 1)).alloc (d + 302) (#S + 1)).alloc (d + 303)
      (onesOn M univ)) (by simp [hu]) (by simp [h1]) (by simp [h1203])
    (hrows.of_eq (by simp) (by simp)) (by simp [hren]) (by simp) (by simp) (by omega)
    ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ (by omega)).mono
    fun c₁ τ₃ ⟨hc₁, hR, hv3, hf₃⟩ => ?_
  have tv : ∀ x, x ≠ v + 1203 → (x < v + 1260 ∨ v + 1273 ≤ x) → x ≠ v + 1204 →
      τ₃.var x = ρ.var x := fun x h1 h2 h3 => by
    rw [hf₃.var x (by omega)]
    simp [h3]
  have tA : ∀ A, A ≠ d + 302 → A ≠ d + 303 → τ₃.arr A = ρ.arr A := fun A h1 h2 => by
    rw [hf₃.arr A (by tauto)]
    simp [h1, h2]
  have tl : τ₃.live = (d + 303) :: (d + 302) :: ρ.live := by rw [hf₃.live]; simp
  have tu : τ₃.used = ρ.used + (#S + 1) + onesOn M univ := by
    rw [hf₃.used, HState.used_alloc _ l1, HState.used_alloc _ l0]
    simp
  have t204 := tv (v + 204) (by omega) (by omega) (by omega)
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, hv3, t204, h1, Nat.mul_one]
  refine ⟨by omega, ?_⟩
  have t1205 := tv (v + 1205) (by omega) (by omega) (by omega)
  have t1000 := tv (v + 1000) (by omega) (by omega) (by omega)
  have t208 := tv (v + 208) (by omega) (by omega) (by omega)
  have l104 : u + 1 ≤ (ρ.arr (d + 104)).length := by
    have := hrows.off.length_le; simpa using this
  have l105 : onesOn M univ ≤ (ρ.arr (d + 105)).length := by
    have := hrows.adj.length_le; rwa [length_flatten_rowsOf] at this
  have dd : Dead (d + 304) 6 (τ₃.setVar (v + 1001) (onesOn (compressMat M S rfl) univ)) :=
    fun i hi => by
      obtain ⟨hl, h0⟩ := hdead (i + 2) (by omega)
      rw [show d + 302 + (i + 2) = d + 304 + i by omega] at hl h0
      refine ⟨by simp only [HState.setVar_live, tl, List.mem_cons, not_or]; exact ⟨by omega,
        by omega, hl⟩, ?_⟩
      simp only [HState.setVar_arr]
      rw [tA _ (by omega) (by omega)]
      exact h0
  rw [wp_seq]
  refine (colsBlock_wp (S := S) (q := q) (o := o)
    (ρ := τ₃.setVar (v + 1001) (onesOn (compressMat M S rfl) univ))
    (by simp [t1205, hs]) (by simp [t1000, hu]) (by simp [t204, h1])
    (by simp only [HState.setVar_arr]; rw [tA _ (by omega) (by omega)]; exact hsel)
    (hq.of_eq (by simp only [HState.setVar_arr]; rw [tA _ (by omega) (by omega)])) hqu ho
    (by simp only [HState.setVar_arr]; rw [tA _ (by omega) (by omega)]; exact hop)
    (by simp only [HState.setVar_arr]; rw [tA _ (by omega) (by omega)]; exact hcol) dd
    (by simp only [HState.used_setVar]; rw [tu]; omega) (by omega)).mono
    fun c₂ τ₄ ⟨hc₂, p4, p5, hf₄⟩ => ?_
  have uv : ∀ x, (x < v + 1200 ∨ v + 1400 ≤ x) → x ≠ v + 1001 → τ₄.var x = τ₃.var x :=
    fun x h h' => by rw [hf₄.var x (by simp only [win]; omega)]; simp [h']
  have uA : ∀ A, A ≠ d + 101 → A ≠ d + 102 → (A < d + 304 ∨ d + 309 < A) →
      τ₄.arr A = τ₃.arr A := fun A h h' h'' => by
    rw [hf₄.arr A (by omega)]; simp
  have u1001 : τ₄.var (v + 1001) = onesOn (compressMat M S rfl) univ := by
    rw [hf₄.var _ (by simp only [win]; omega)]; simp
  have u1000 : τ₄.var (v + 1000) = u := by rw [uv _ (by omega) (by omega), t1000, hu]
  have u208 : u - τ₄.var (v + 208) = #S := by
    rw [uv _ (by omega) (by omega), t208]; omega
  have u204 : τ₄.var (v + 204) = 1 := by rw [uv _ (by omega) (by omega), t204, h1]
  have hh' : onesOn (compressMat M S rfl) univ ≤ onesOn M univ := onesOn_compress_le M S rfl
  wp_simp [u1000, u208, u204, u1001]
  refine ⟨by omega, by omega, by omega, ?_⟩
  refine WP.mono (Q := fun k τ => k ≤ 6 * #S + 6 * onesOn (compressMat M S rfl) univ + 22 ∧
      RowsAt (compressMat M S rfl) (d + 104) (d + 105) τ ∧ τ.var (v + 1000) = #S ∧
      τ.var (v + 1001) = onesOn (compressMat M S rfl) univ ∧
      Fr (fun x => x = v + 1000 ∨ x = v + 1001 ∨ win v 1200 1400 x)
        (fun B => B = d + 104 ∨ B = d + 105)
        (((τ₄.setVar (v + 1205) #S).setVar (v + 1204) (#S + 1)).setVar (v + 1203)
          (onesOn (compressMat M S rfl) univ * 1)) τ) ?_ fun c₃ τ₅ h => ?_
  · exact restrictBack_wp (M := compressMat M S rfl) (s := #S) (by simp) (by simp) (by simp)
      (by simp [u204]) (hR.of_eq (by simp [uA (d + 302) (by omega) (by omega) (by omega)])
        (by simp [uA (d + 303) (by omega) (by omega) (by omega)]))
      (by simp [uA (d + 104) (by omega) (by omega) (by omega), tA (d + 104) (by omega) (by omega)]
          omega)
      (by simp [uA (d + 105) (by omega) (by omega) (by omega), tA (d + 105) (by omega) (by omega)]
          omega) (by omega)
  obtain ⟨hc₃, hR5, h5a, h5b, hf₅⟩ := h
  refine ⟨⟨by omega, h5a, h5b, hR5.of_eq (by simp) (by simp), ?_, ?_⟩, ?_⟩
  · unfold ColAt at p4 ⊢
    simp only [HState.free_arr, show d + 102 ≠ d + 303 by omega, ↓reduceIte]
    rw [hf₅.arr _ (by omega)]
    exact p4
  · rw [hf₅.arr _ (by omega)]
    exact p5
  · refine ((((hf₃.mono (fun x hx => Or.inr (Or.inr (by simp only [win]; omega)))
      fun A hA => by omega).trans (Fr.setVar τ₃ (Or.inr (Or.inl rfl)) _)).trans
      (hf₄.mono (fun x hx => Or.inr (Or.inr hx)) fun A hA => by omega)).trans ?_).trans
      (hf₅.mono (fun x hx => hx) fun A hA => by omega)
    exact ((Fr.setVar _ (Or.inr (Or.inr (by simp only [win]; omega))) _).trans
      (Fr.setVar _ (Or.inr (Or.inr (by simp only [win]; omega))) _)).trans
      (Fr.setVar _ (Or.inr (Or.inr (by simp only [win]; omega))) _)

/-- The set-up of `restrict`: the bound `B = 2 t` if `t < u`, else `B = u` (the test `B < l`
on orders `l ≤ u` is `2 t < l`, and `2 t` is a word when `t < u`) in `v + 1201`, the counts
`v + 1205`, `v + 1203` zero and `off := off + r`. -/
def restrictPre (v : ℕ) : Stmt :=
  .seq (.alu .lt (v + 1206) (v + 1002) (v + 1000)) <|
  .seq (.ite (v + 1206) (.alu .add (v + 1201) (v + 1002) (v + 1002))
    (.alu .mul (v + 1201) (v + 1000) (v + 204))) <|
  .seq (.const (v + 1205) 0) <| .seq (.const (v + 1203) 0) <|
  .alu .add (v + 202) (v + 202) (v + 208)

/-- **`restrict`**: the set-up, the tables `REN = d + 300` and `SEL = d + 301` (`u` cells), the
selection of the survivors and the restriction. -/
def restrictImpl (v d : ℕ) : Stmt :=
  .seq (restrictPre v) <| .scope (d + 300) (v + 1000) <| .scope (d + 301) (v + 1000) <|
  .seq (selPass false v d (v + 1205) (d + 301) (d + 300)) (restrictTail v d)

namespace RestrictRun

theorem restrictPre_wp {w v u t r p : ℕ} {σ : HState} (hu : σ.var (v + 1000) = u)
    (ht : σ.var (v + 1002) = t) (h1 : σ.var (v + 204) = 1) (hr : σ.var (v + 208) = r)
    (hp : σ.var (v + 202) = p) (hw : 2 * u + p + r + 1 < 2 ^ w) :
    WP w (restrictPre v) (fun k τ => k ≤ 6 ∧ (∀ l ≤ u, τ.var (v + 1201) < l ↔ 2 * t < l) ∧
      τ.var (v + 1205) = 0 ∧ τ.var (v + 1203) = 0 ∧ τ.var (v + 202) = p + r ∧
      Fr (fun x => x = v + 202 ∨ win v 1200 1400 x) (fun _ => False) σ τ) σ := by
  unfold restrictPre
  have fr : ∀ B : ℕ, Fr (fun x => x = v + 202 ∨ win v 1200 1400 x) (fun _ => False) σ
      (((((σ.setVar (v + 1206) (if t < u then 1 else 0)).setVar (v + 1201) B).setVar (v + 1205)
        0).setVar (v + 1203) 0).setVar (v + 202) (p + r)) := fun B =>
    PieceSel.fr_step (Fr.refl σ) (fun x hx => by
      simp only [win, not_or, not_and, not_lt] at hx
      simp only [HState.setVar_apply]
      split_ifs <;> first | rfl | omega) (fun _ _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl
  by_cases h : t < u
  · wp_simp [hu, ht, h1, hr, hp, h]
    refine ⟨by omega, by omega, by omega, by omega, fun l hl => by omega, ?_⟩
    simpa [h] using fr (t + t)
  · wp_simp [hu, ht, h1, hr, hp, h]
    refine ⟨by omega, by omega, by omega, fun l hl => by omega, ?_⟩
    simpa [h] using fr (u * 1)

theorem card_survSet {u : ℕ} (E : Mat u) (t : ℕ) :
    #(survSet E t) + #(smallSet E t) = u := by
  have h1 : #(survSet E t) = u - #(smallSet E t) := by
    rw [survSet, Finset.card_univ_sdiff, Fintype.card_fin]
  have h2 : #(smallSet E t) ≤ u := (card_le_univ _).trans (by simp)
  omega

theorem mem_survSet_iff {u : ℕ} (E : Mat u) (t B : ℕ)
    (hB : ∀ l ≤ u, B < l ↔ 2 * t < l) (x : Fin u) :
    x ∈ survSet E t ↔ selCond false B #(Components.compAt (offDiag E) univ x) := by
  have hc : #(Components.compAt (offDiag E) univ x) ≤ u := (card_le_univ _).trans (by simp)
  simp only [survSet, smallSet, Pieces.small, mem_sdiff, mem_univ, mem_filter, true_and,
    selCond, Bool.false_eq_true, ↓reduceIte, hB _ hc]
  omega

end RestrictRun

open RestrictRun PiecesRun PiecesTail in
/-- **The routine `restrict` meets its contract** (components def::phases step 3). -/
theorem restrictImpl_spec : RestrictSpec restrictImpl := by
  intro w v d u t M E q o σ hu hh ht h1 h208 hrows hcomps hq hqu ho hop hcol hdead hcap
  obtain ⟨Ts, hT, hnc, hcl, hcoff, hcid⟩ := hcomps
  have hSS := card_survSet E t
  have d0 := hdead 0 (by omega)
  have d1 := hdead 1 (by omega)
  simp only [Nat.add_zero] at d0 d1
  unfold restrictImpl
  rw [wp_seq]
  refine (restrictPre_wp hu ht h1 h208 rfl (by omega)).mono
    fun k₀ σ₁ ⟨hk₀, hB, s1205, s1203, s202, f₁⟩ => ?_
  have e1 : ∀ X, σ₁.arr X = σ.arr X := fun X => f₁.arr X id
  have l1 : σ₁.live = σ.live := f₁.live
  have u1 : σ₁.used = σ.used := f₁.used
  have v1 : ∀ x, x ≠ v + 202 → (x < v + 1200 ∨ v + 1400 ≤ x) → σ₁.var x = σ.var x :=
    fun x a b => f₁.var x (by simp only [win]; omega)
  have s1000 : σ₁.var (v + 1000) = u := by rw [v1 _ (by omega) (by omega), hu]
  have ha : d + 300 ∉ σ₁.live := by rw [l1]; exact d0.1
  have ha' : d + 301 ∉ (σ₁.alloc (d + 300) u).live := by simp [l1]; exact d1.1
  rw [wp_scope]
  refine ⟨ha, by rw [s1000, u1]; omega, ?_⟩
  rw [s1000, wp_scope]
  refine ⟨ha', by simp [s1000]; rw [HState.used_alloc _ ha, u1]; omega, ?_⟩
  simp only [HState.alloc_var, s1000]
  rw [wp_seq]
  refine (selPass_wp false (E := E) (Ts := Ts) (K := survSet E t) (B := σ₁.var (v + 1201)) hT
    (mem_survSet_iff E t _ hB) (by simp [s1000]) (by simp [v1 (v + 204) (by omega) (by omega), h1])
    (by simp) (by simp [s1205]) ⟨by omega, by omega, by omega, by omega⟩
    (by simpa [e1] using hcid) (by simpa [e1] using hcoff) (by simp; omega) (by simp)
    (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)).mono
    fun c₁ ρ ⟨hc₁, hcnt, hsel, hren, hf₂⟩ => ?_
  have rv : ∀ x, x ≠ v + 1205 → (x < v + 1240 ∨ v + 1248 ≤ x) → ρ.var x = σ₁.var x :=
    fun x a b => by rw [hf₂.var x (by omega)]; simp
  have rA : ∀ A, A ≠ d + 300 → A ≠ d + 301 → ρ.arr A = σ.arr A := fun A a b => by
    rw [hf₂.arr A (by tauto)]; simp [a, b, e1]
  have rl : ρ.live = (d + 301) :: (d + 300) :: σ.live := by rw [hf₂.live]; simp [l1]
  have ru : ρ.used = σ.used + u + u := by
    rw [hf₂.used, HState.used_alloc _ ha', HState.used_alloc _ ha, u1]
  have dd : Dead (d + 302) 8 ρ := fun i hi => by
    obtain ⟨hl, h0⟩ := hdead (i + 2) (by omega)
    rw [show d + 300 + (i + 2) = d + 302 + i by omega] at hl h0
    refine ⟨by rw [rl]; simp only [List.mem_cons, not_or]; exact ⟨by omega, by omega, hl⟩, ?_⟩
    rw [rA _ (by omega) (by omega)]
    exact h0
  refine (restrictTail_wp (M := M) (S := survSet E t) (q := q) (o := o)
    (by rw [rv _ (by omega) (by omega), s1000])
    (by rw [rv _ (by omega) (by omega), v1 _ (by omega) (by omega), hh])
    (by rw [rv _ (by omega) (by omega), v1 _ (by omega) (by omega), h1]) hcnt
    (by rw [rv _ (by omega) (by omega), s1203])
    (by rw [rv _ (by omega) (by omega), v1 _ (by omega) (by omega), h208]; omega)
    (hrows.of_eq (rA _ (by omega) (by omega)) (rA _ (by omega) (by omega)))
    (hq.of_eq (rA _ (by omega) (by omega))) hqu ho (by rw [rA _ (by omega) (by omega)]; exact hop)
    hsel hren (by rw [rA _ (by omega) (by omega)]; exact hcol) dd (by rw [ru]; omega)
    (by omega)).mono fun c₂ τ ⟨hc₂, p1, p2, p3, p4, p5, hf₃⟩ => ?_
  refine ⟨by omega, by simpa using p1, by simpa using p2, p3.of_eq (by simp) (by simp), ?_, ?_,
    ?_, ?_⟩
  · unfold ColAt at p4 ⊢
    simpa using p4
  · simpa using p5
  · simp only [HState.free_var]
    rw [hf₃.var _ (by simp only [win]; omega), rv _ (by omega) (by omega), s202, h208]
  · refine (f₁.mono (fun x hx => by simp only [win] at hx ⊢; omega) fun _ h => h.elim).trans
      (fr_scope (by rw [e1]; exact d0.2) (fr_scope (by simp [e1]; exact d1.2)
        ((hf₂.mono (fun x hx => by simp only [win]; omega) fun A hA => by omega).trans
          (hf₃.mono (fun x hx => by simp only [win] at hx ⊢; omega) fun A hA => by omega))))

end GraphLinear.PhasesMachine
