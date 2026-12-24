import GraphLinear.PhasesMachine.RestrictCols
import GraphLinear.PhasesMachine.PieceRowsPass

/-!
# The restriction to the survivors after the selection

components def::phases step 3 on the word RAM, after the selection of the survivors `S`: the
rows of `compressMat M S` into scratch arrays (`compRows`), the colours and the active set of
the survivors (`restrictCols`), the rows copied back into `OFFA = d + 104`, `ADJA = d + 105`
and the sizes `u := #S`, `h :=` the ones of the restriction (`restrictBack`)
(`restrictTail_wp`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Machine
open scoped Classical

/-- The rows copied back (`s + 1` offsets from `d + 302`, `h'` entries from `d + 303`) and the
sizes `v + 1000 := s`, `v + 1001 := h'`. -/
def restrictBack (v d : ℕ) : Stmt :=
  .seq (.alu .mul (v + 1200) (v + 1204) (v + 204)) <|
  .seq (copyPre (v + 1200) (d + 302) (d + 104)) <|
  .seq (.alu .mul (v + 1200) (v + 1203) (v + 204)) <|
  .seq (copyPre (v + 1200) (d + 303) (d + 105)) <|
  .seq (.alu .mul (v + 1000) (v + 1205) (v + 204)) <|
  .alu .mul (v + 1001) (v + 1203) (v + 204)

/-- **The rows copied back.** The rows form of a compact matrix `M` of order `s` in the scratch
arrays `d + 302`, `d + 303` becomes its rows form in `OFFA`, `ADJA`, with `s` and its number of
ones in `v + 1000`, `v + 1001`, in at most `6 s + 6 h + 22` operations. -/
theorem restrictBack_wp {w v d s : ℕ} {M : Mat s} {ρ : HState}
    (h1204 : ρ.var (v + 1204) = s + 1) (h1203 : ρ.var (v + 1203) = onesOn M univ)
    (h1205 : ρ.var (v + 1205) = s) (h1 : ρ.var (v + 204) = 1)
    (hrows : RowsAt M (d + 302) (d + 303) ρ) (l104 : s + 1 ≤ (ρ.arr (d + 104)).length)
    (l105 : onesOn M univ ≤ (ρ.arr (d + 105)).length) (hw : s + onesOn M univ + 2 < 2 ^ w) :
    WP w (restrictBack v d) (fun k τ => k ≤ 6 * s + 6 * onesOn M univ + 22 ∧
      RowsAt M (d + 104) (d + 105) τ ∧ τ.var (v + 1000) = s ∧
      τ.var (v + 1001) = onesOn M univ ∧
      Fr (fun x => x = v + 1000 ∨ x = v + 1001 ∨ win v 1200 1400 x)
        (fun B => B = d + 104 ∨ B = d + 105) ρ τ) ρ := by
  unfold restrictBack
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, h1204, h1, Nat.mul_one]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  refine (copyPre_spec w (v + 1200) (d + 302) (d + 104) (s + 1) (tab (s + 1) (offs (rowsOf M)))
    (ρ.setVar (v + 1200) (s + 1))
    (by simp) (by simp) (by simpa using hrows.off) (by simpa using l104) (by omega)
    (by omega)).mono fun c₁ ρ₁ ⟨hc₁, hp₁, f₁⟩ => ?_
  have v1 : ∀ x, x ≠ v + 1200 → (x < v + 1240 ∨ v + 1400 ≤ x) → ρ₁.var x = ρ.var x :=
    fun x h h' => by rw [f₁.var x (by simp only [win]; omega)]; simp [h]
  have r1203 : ρ₁.var (v + 1203) = onesOn M univ := by
    rw [v1 _ (by omega) (by omega)]; exact h1203
  have r204 : ρ₁.var (v + 204) = 1 := by rw [v1 _ (by omega) (by omega)]; exact h1
  have r1205 : ρ₁.var (v + 1205) = s := by rw [v1 _ (by omega) (by omega)]; exact h1205
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, r1203, r204, Nat.mul_one]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  refine (copyPre_spec w (v + 1200) (d + 303) (d + 105) (onesOn M univ) (rowsOf M).flatten
    (ρ₁.setVar (v + 1200) (onesOn M univ)) (by simp) (length_flatten_rowsOf M)
    (by simp only [HState.setVar_arr]; rw [f₁.arr _ (by omega)]; exact hrows.adj)
    (by simp only [HState.setVar_arr]; rw [f₁.arr _ (by omega)]; exact l105) (by omega)
    (by omega)).mono fun c₂ ρ₂ ⟨hc₂, hp₂, f₂⟩ => ?_
  have v2 : ∀ x, x ≠ v + 1200 → (x < v + 1240 ∨ v + 1400 ≤ x) → ρ₂.var x = ρ₁.var x :=
    fun x h h' => by rw [f₂.var x (by simp only [win]; omega)]; simp [h]
  have q1203 : ρ₂.var (v + 1203) = onesOn M univ := by
    rw [v2 _ (by omega) (by omega)]; exact r1203
  have q204 : ρ₂.var (v + 204) = 1 := by rw [v2 _ (by omega) (by omega)]; exact r204
  have q1205 : ρ₂.var (v + 1205) = s := by rw [v2 _ (by omega) (by omega)]; exact r1205
  wp_simp [q1203, q204, q1205]
  refine ⟨by omega, by omega, by omega, ⟨?_, ?_⟩, by simp, by simp, ?_⟩
  · simp only [HState.setVar_arr]
    rw [f₂.arr (d + 104) (by omega)]
    exact hp₁
  · simp only [HState.setVar_arr]
    exact hp₂
  · refine ((Fr.setVar ρ (W := fun x => x = v + 1000 ∨ x = v + 1001 ∨ win v 1200 1400 x)
      (B := fun B => B = d + 104 ∨ B = d + 105) (Or.inr (Or.inr (by simp only [win]; omega)))
      _).trans (f₁.mono (fun x hx => Or.inr (Or.inr (by simp only [win] at hx ⊢; omega)))
        fun B hB => Or.inl hB)).trans ?_
    refine ((Fr.setVar ρ₁ (Or.inr (Or.inr (by simp only [win]; omega))) _).trans
      (f₂.mono (fun x hx => Or.inr (Or.inr (by simp only [win] at hx ⊢; omega)))
        fun B hB => Or.inr hB)).trans ?_
    exact (Fr.setVar _ (Or.inl rfl) _).trans (Fr.setVar _ (Or.inr (Or.inl rfl)) _)

/-- The colours and the active set of the survivors inside the scopes of `KEY = d + 304` and
`NORIG = d + 309` (`#S` cells each). -/
def colsBlock (v d : ℕ) : Stmt :=
  .scope (d + 304) (v + 1205) <| .scope (d + 309) (v + 1205) <| restrictCols v d

/-- `restrictCols` inside its two scopes. -/
theorem colsBlock_wp {w v d u : ℕ} {S : Finset (Fin u)} {q : Fin u → ℕ} {o : List ℕ}
    {ρ : HState} (hs : ρ.var (v + 1205) = #S) (hu : ρ.var (v + 1000) = u)
    (h1 : ρ.var (v + 204) = 1)
    (hsel : List.ofFn (fun b : Fin #S => (S.orderEmbOfFin rfl b).val) <+: ρ.arr (d + 301))
    (hq : ColAt q (d + 103) ρ) (hqu : ∀ x, q x < u) (ho : o.length = u)
    (hop : o <+: ρ.arr (d + 101)) (hcol : u ≤ (ρ.arr (d + 102)).length)
    (hdead : Dead (d + 304) 6 ρ)
    (hcap : ρ.used + 6 * u < 2 ^ w) (hw : 2 * u + 1 < 2 ^ w) :
    WP w (colsBlock v d) (fun k τ => k ≤ 66 * #S + 7 * u + 47 ∧
      ColAt (fun b => Rank.rankIn (S.image q) (q (S.orderEmbOfFin rfl b))) (d + 102) τ ∧
      ((List.finRange u).filter (· ∈ S)).map (fun a : Fin u => o.getD a.val 0) <+:
        τ.arr (d + 101) ∧
      Fr (win v 1200 1400) (fun B => B = d + 101 ∨ B = d + 102 ∨
        d + 304 ≤ B ∧ B ≤ d + 309) ρ τ) ρ := by
  have hSu : #S ≤ u := (card_le_univ S).trans (by simp)
  have d0 := hdead 0 (by omega)
  have d5 := hdead 5 (by omega)
  simp only [Nat.add_zero, show d + 304 + 5 = d + 309 by omega] at d0 d5
  have l0 : d + 309 ∉ (ρ.alloc (d + 304) #S).live := by simpa using d5.1
  unfold colsBlock
  refine (wp_scope_fr (N := #S) (W := win v 1200 1400)
    (B := fun B => B = d + 101 ∨ B = d + 102 ∨ d + 304 ≤ B ∧ B ≤ d + 309)
    (Q := fun k τ => k ≤ 66 * #S + 7 * u + 47 ∧
      ColAt (fun b => Rank.rankIn (S.image q) (q (S.orderEmbOfFin rfl b))) (d + 102) τ ∧
      ((List.finRange u).filter (· ∈ S)).map (fun a : Fin u => o.getD a.val 0) <+:
        τ.arr (d + 101))
    d0.1 d0.2 hs (by omega) ?_).mono fun k τ ⟨⟨hk, p1, p2⟩, hf⟩ => ⟨hk, p1, p2, hf⟩
  refine (wp_scope_fr (N := #S) (W := win v 1200 1400)
    (B := fun B => B = d + 101 ∨ B = d + 102 ∨ d + 304 ≤ B ∧ B ≤ d + 309)
    (Q := fun k τ => k + #S + 1 ≤ 66 * #S + 7 * u + 47 ∧
      ColAt (fun b => Rank.rankIn (S.image q) (q (S.orderEmbOfFin rfl b))) (d + 102) τ ∧
      ((List.finRange u).filter (· ∈ S)).map (fun a : Fin u => o.getD a.val 0) <+:
        τ.arr (d + 101))
    l0 (by simpa using d5.2) (by simp [hs]) (by rw [HState.used_alloc _ d0.1]; omega) ?_).mono
    fun k τ ⟨⟨hk, p1, p2⟩, hf⟩ => ⟨⟨hk, by unfold ColAt at p1 ⊢; simpa using p1,
      by simpa using p2⟩, hf⟩
  have hu2 : ((ρ.alloc (d + 304) #S).alloc (d + 309) #S).used = ρ.used + #S + #S := by
    rw [HState.used_alloc _ l0, HState.used_alloc _ d0.1]
  refine (restrictCols_wp (S := S) (q := q) (o := o)
    (ρ := (ρ.alloc (d + 304) #S).alloc (d + 309) #S) (by simp [hs]) (by simp [hu])
    (by simp [h1]) (by simpa using hsel) (hq.of_eq (by simp)) hqu ho (by simpa using hop)
    (by simp) (by simp) (by simpa using hcol) (fun A hA => ?_) (by rw [hu2]; omega)
    hw).mono fun k τ ⟨hk, p1, p2, hf⟩ => ⟨⟨by omega, ?_, by simpa using p2⟩,
      hf.mono (fun x hx => hx) fun B hB => by omega⟩
  swap
  · unfold ColAt at p1 ⊢
    simpa using p1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
  obtain ⟨hl, h0⟩ := hdead (A - (d + 304)) (by omega)
  rw [show d + 304 + (A - (d + 304)) = A by omega] at hl h0
  refine ⟨?_, ?_⟩
  · simp only [HState.alloc_live, List.mem_cons, not_or]
    exact ⟨by omega, by omega, hl⟩
  · simp only [HState.alloc_arr, show A ≠ d + 309 by omega, show A ≠ d + 304 by omega,
      ↓reduceIte]
    exact h0

end GraphLinear.PhasesMachine
