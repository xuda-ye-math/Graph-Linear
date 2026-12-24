import GraphLinear.PhasesMachine.RestrictGather
import GraphLinear.PhasesMachine.PieceRank

/-!
# The colours and the active set of the survivors on the word RAM

components def::phases step 3 ("restrict the colours to the survivors, compressing colours in
their previous order"): through the list `SEL` of the survivors `S` in increasing order, the
last colours are gathered into the exact array `KEY = d + 304` and the active set into
`NORIG = d + 309`, the active set is copied back into `ORIG = d + 101`, and the dense ranks of
the gathered colours become the new colours in `COL = d + 102` (`restrictCols_wp`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Machine
open scoped Classical

/-- The colours and the active set of the survivors (`#S` in `v + 1205`). -/
def restrictCols (v d : ℕ) : Stmt :=
  .seq (gather v (v + 1205) (d + 301) (d + 103) (d + 304)) <|
  .seq (gather v (v + 1205) (d + 301) (d + 101) (d + 309)) <|
  .seq (.alu .mul (v + 1200) (v + 1205) (v + 204)) <|
  .seq (copyPre (v + 1200) (d + 309) (d + 101)) <|
  rankCopy v (v + 1205) (v + 1000) (d + 304) (d + 305) (d + 306) (d + 307) (d + 308) (d + 102)

open RestrictGather in
/-- **The colours and the active set of the survivors.** With the survivors `S` in increasing
order in `SEL = d + 301`, the colours `q < u` in `COL2`, the active set `o` in `ORIG` and the
zeroed arrays `KEY`, `NORIG` of `#S` cells: the active set filtered to `S` into `ORIG` and the
colours `rankIn (S.image q) (q (emb b))` into `COL`, in at most `64 #S + 7 u + 45`
operations. -/
theorem restrictCols_wp {w v d u : ℕ} {S : Finset (Fin u)} {q : Fin u → ℕ} {o : List ℕ}
    {ρ : HState} (hs : ρ.var (v + 1205) = #S) (hu : ρ.var (v + 1000) = u)
    (h1 : ρ.var (v + 204) = 1)
    (hsel : List.ofFn (fun b : Fin #S => (S.orderEmbOfFin rfl b).val) <+: ρ.arr (d + 301))
    (hq : ColAt q (d + 103) ρ) (hqu : ∀ x, q x < u) (ho : o.length = u)
    (hop : o <+: ρ.arr (d + 101)) (hkey : ρ.arr (d + 304) = List.replicate #S 0)
    (hnorig : ρ.arr (d + 309) = List.replicate #S 0) (hcol : u ≤ (ρ.arr (d + 102)).length)
    (hdead : ∀ A ∈ [d + 305, d + 306, d + 307, d + 308], A ∉ ρ.live ∧ ρ.arr A = [])
    (hcap : ρ.used + 3 * #S + u < 2 ^ w) (hw : 2 * u + 1 < 2 ^ w) :
    WP w (restrictCols v d) (fun k τ => k ≤ 64 * #S + 7 * u + 45 ∧
      ColAt (fun b => Rank.rankIn (S.image q) (q (S.orderEmbOfFin rfl b))) (d + 102) τ ∧
      ((List.finRange u).filter (· ∈ S)).map (fun a : Fin u => o.getD a.val 0) <+:
        τ.arr (d + 101) ∧
      Fr (win v 1200 1400) (fun B => B = d + 101 ∨ B = d + 102 ∨ B = d + 304 ∨
        d + 305 ≤ B ∧ B ≤ d + 309) ρ τ) ρ := by
  have hSu : #S ≤ u := (card_le_univ S).trans (by simp)
  have hlu : ∀ x ∈ List.ofFn (fun b : Fin #S => (S.orderEmbOfFin rfl b).val), x < u := by
    intro x hx
    obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hx
    exact (S.orderEmbOfFin rfl b).2
  have lq : u ≤ (ρ.arr (d + 103)).length := by
    have := hq.length_le; simpa using this
  have lo : u ≤ (ρ.arr (d + 101)).length := by
    have := hop.length_le; omega
  unfold restrictCols
  rw [wp_seq]
  refine (gather_wp (L := List.ofFn fun b : Fin #S => (S.orderEmbOfFin rfl b).val)
    (by simp [hs]) h1 hsel (fun x hx => lt_of_lt_of_le (hlu x hx) lq) (by simp [hkey])
    (by omega) (by omega) (by omega) (by simp; omega)).mono fun c₁ ρ₁ ⟨hc₁, hk₁, f₁⟩ => ?_
  have g1 : ∀ A, A ≠ d + 304 → ρ₁.arr A = ρ.arr A := fun A h => f₁.arr A h
  have gv1 : ∀ x, (x < v + 1250 ∨ v + 1254 ≤ x) → ρ₁.var x = ρ.var x :=
    fun x h => f₁.var x (by simp only [win]; omega)
  have hkey₁ : ρ₁.arr (d + 304) = tab #S (natCol (compressCol q S rfl)) := by
    refine (hk₁.eq_of_length (by rw [f₁.len, hkey]; simp)).symm.trans ?_
    rw [← ofFn_eq_tab_natCol, List.map_ofFn]
    congr 1
    funext b
    simp only [Function.comp_apply]
    obtain ⟨-, g⟩ := PieceSel.getD_ofFn hq (S.orderEmbOfFin rfl b)
    rw [g]
    rfl
  rw [wp_seq]
  refine (gather_wp (L := List.ofFn fun b : Fin #S => (S.orderEmbOfFin rfl b).val)
    (by rw [gv1 _ (by omega)]; simp [hs]) (by rw [gv1 _ (by omega)]; exact h1)
    (by rw [g1 _ (by omega)]; exact hsel)
    (fun x hx => by rw [g1 _ (by omega)]; exact lt_of_lt_of_le (hlu x hx) lo)
    (by rw [g1 _ (by omega)]; simp [hnorig]) (by omega) (by omega) (by omega)
    (by simp; omega)).mono fun c₂ ρ₂ ⟨hc₂, hk₂, f₂⟩ => ?_
  rw [g1 _ (by omega), map_getD_ofFn_orderEmb S ho hop] at hk₂
  have g2 : ∀ A, A ≠ d + 309 → ρ₂.arr A = ρ₁.arr A := fun A h => f₂.arr A h
  have gv2 : ∀ x, (x < v + 1250 ∨ v + 1254 ≤ x) → ρ₂.var x = ρ₁.var x :=
    fun x h => f₂.var x (by simp only [win]; omega)
  have s1205 : ρ₂.var (v + 1205) = #S := by rw [gv2 _ (by omega), gv1 _ (by omega), hs]
  have s204 : ρ₂.var (v + 204) = 1 := by rw [gv2 _ (by omega), gv1 _ (by omega), h1]
  have s1000 : ρ₂.var (v + 1000) = u := by rw [gv2 _ (by omega), gv1 _ (by omega), hu]
  have hFl : (((List.finRange u).filter (· ∈ S)).map
      (fun a : Fin u => o.getD a.val 0)).length = #S := by
    rw [List.length_map, ← ofFn_orderEmb (rfl : #S = #S), List.length_ofFn]
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, s1205, s204, Nat.mul_one]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  refine (copyPre_spec w (v + 1200) (d + 309) (d + 101) #S _ (ρ₂.setVar (v + 1200) #S) (by simp)
    hFl (by simpa using hk₂) (by simp [g2 _ (show d + 101 ≠ d + 309 by omega),
      g1 _ (show d + 101 ≠ d + 304 by omega)]; omega) (by omega) (by omega)).mono
    fun c₃ ρ₃ ⟨hc₃, hp₃, f₃⟩ => ?_
  have gv3 : ∀ x, x ≠ v + 1200 → (x < v + 1240 ∨ v + 1400 ≤ x) → ρ₃.var x = ρ₂.var x :=
    fun x h h' => by rw [f₃.var x (by simp only [win]; omega)]; simp [h]
  have g3 : ∀ A, A ≠ d + 101 → ρ₃.arr A = ρ₂.arr A := fun A h => by rw [f₃.arr A h]; simp
  have l3 : ρ₃.live = ρ.live := by rw [f₃.live]; simp [f₂.live, f₁.live]
  have u3 : ρ₃.used = ρ.used := by rw [f₃.used]; simp [f₂.used, f₁.used]
  refine (rankCopy_wp (key := natCol (compressCol q S rfl)) (N := #S) (K := u)
    (by rw [gv3 _ (by omega) (by omega), s1205]) (by rw [gv3 _ (by omega) (by omega), s1000])
    (by rw [gv3 _ (by omega) (by omega), s204]) (fun i hi => ?_)
    (by rw [g3 _ (by omega), g2 _ (by omega), hkey₁])
    (by rw [g3 _ (by omega), g2 _ (by omega), g1 _ (by omega)]; omega) (by simp) (by simp)
    (by simp) (fun A hA => ?_) (by omega) (by omega) (by rw [u3]; omega) (by omega)).mono
    fun c₄ τ ⟨hc₄, hcol', f₄⟩ => ?_
  · simp only [natCol, hi, ↓reduceDIte, compressCol]
    exact hqu _
  · rw [l3, g3 _ (by simp at hA; omega), g2 _ (by simp at hA; omega),
      g1 _ (by simp at hA; omega)]
    exact hdead A hA
  simp only [List.length_ofFn] at hc₁ hc₂
  refine ⟨by omega, ?_, ?_, ?_⟩
  · unfold ColAt
    rw [ofFn_rankIn_eq_tab]
    exact hcol'
  · rw [f₄.arr _ (by omega)]
    exact hp₃
  · refine ((f₁.mono (fun x hx => by simp only [win] at hx ⊢; omega)
      fun B hB => Or.inr (Or.inr (Or.inl hB))).trans
      (f₂.mono (fun x hx => by simp only [win] at hx ⊢; omega)
        fun B hB => Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))).trans ?_
    refine ((Fr.setVar ρ₂ (W := win v 1200 1400) (by simp only [win]; omega) _).trans
      (f₃.mono (fun x hx => by simp only [win] at hx ⊢; omega) fun B hB => Or.inl hB)).trans
      (f₄.mono (fun x hx => hx) fun B hB => ?_)
    rcases hB with h | h | h | h | h <;> omega

end GraphLinear.PhasesMachine
