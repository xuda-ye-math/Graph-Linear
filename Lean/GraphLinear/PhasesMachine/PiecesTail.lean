import GraphLinear.PhasesMachine.PieceEdgesPass
import GraphLinear.PhasesMachine.PieceRank

/-!
# The local instance of a phase on the word RAM

records lem::pieces on the machine, after the selection of the removed set `K`: the rows of the
compressed cut matrix `compressMat E K` (`compRows`, into scratch arrays), its edge list into
`EDG = d + 113` and the keys `2 q + loop bit` (`edgePass`), and their dense ranks, the colours
`rcolOf` of the local instance, into `RCOL = d + 112` (`rankCopy`) (`piecesTail_wp`). Also: the
compressed matrix of a symmetric matrix is symmetric and has at most as many ones.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Machine
open scoped Classical

variable {u : ℕ}

namespace PiecesTail

theorem isSymmOn_compress {E : Mat u} (hE : IsSymmOn E univ) (K : Finset (Fin u)) {r : ℕ}
    (hK : #K = r) : IsSymmOn (compressMat E K hK) univ :=
  fun _ _ _ _ => hE _ (mem_univ _) _ (mem_univ _)

theorem onesOn_compress_le (E : Mat u) (K : Finset (Fin u)) {r : ℕ} (hK : #K = r) :
    onesOn (compressMat E K hK) univ ≤ onesOn E univ := by
  rw [onesOn_eq_card, onesOn_eq_card]
  refine card_le_card_of_injOn (fun e => (K.orderEmbOfFin hK e.1, K.orderEmbOfFin hK e.2))
    (fun e he => ?_) (fun a _ b _ h => ?_)
  · simp only [coe_filter, mem_product, mem_univ, true_and] at he ⊢
    exact he
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext ((K.orderEmbOfFin hK).injective h.1) ((K.orderEmbOfFin hK).injective h.2)

/-- The colours of the removed points read through `RL`: `COL2[RL[b]] = q (emb b)`. -/
theorem rl_read {K : Finset (Fin u)} {q : Fin u → ℕ} {L Q : List ℕ}
    (hrl : List.ofFn (fun b : Fin #K => (K.orderEmbOfFin rfl b).val) <+: L)
    (hq : List.ofFn q <+: Q) {b : ℕ} (hb : b < #K) :
    L[b]?.getD 0 < Q.length ∧ Q[L[b]?.getD 0]?.getD 0 = natCol (compressCol q K rfl) b := by
  obtain ⟨_, g⟩ := PieceSel.getD_ofFn hrl ⟨b, hb⟩
  simp only at g
  rw [g]
  obtain ⟨l2, g2⟩ := PieceSel.getD_ofFn hq (K.orderEmbOfFin rfl ⟨b, hb⟩)
  refine ⟨l2, ?_⟩
  simp [g2, natCol, hb, compressCol]

end PiecesTail

/-- The local instance after the selection: the scratch arrays `NOFF = d + 301` (`r + 1`
cells), `NADJ = d + 302` (`h` cells), `KEY = d + 303` (`r` cells), the restricted rows, the edge
pass and the dense ranks into `RCOL = d + 112`. -/
def piecesTail (v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 1204) (v + 208) (v + 204)) <|
  .scope (d + 301) (v + 1204) <| .scope (d + 302) (v + 1003) <|
  .seq (compRows v (d + 106) (d + 107) (d + 300) (d + 301) (d + 302)) <|
  .scope (d + 303) (v + 208) <|
  .seq (edgePass v (d + 301) (d + 302) (d + 113) (d + 111) (d + 103) (d + 303)) <|
  rankCopy v (v + 208) (v + 1202) (d + 303) (d + 304) (d + 305) (d + 306) (d + 307) (d + 112)

open PiecesTail PieceEdges in
/-- **The local instance on the machine.** From the selected set `K` (its points in increasing
order in `RL`, the table `renN K` in `d + 300`, `#K` in `v + 208`), the rows of a symmetric cut
matrix `E` and the colours `q < u`: the edge list `upEdges` of the compressed matrix into `EDG`
with twice its length in `v + 209`, and the colours `rcolOf` of the local instance into `RCOL`,
in at most `95 (u + h + 1)` operations. -/
theorem piecesTail_wp {w v d u : ℕ} {E : Mat u} {q : Fin u → ℕ} {K : Finset (Fin u)}
    {ρ : HState} (hu : ρ.var (v + 1000) = u) (hh : ρ.var (v + 1003) = onesOn E univ)
    (h1 : ρ.var (v + 204) = 1) (hr : ρ.var (v + 208) = #K) (h209 : ρ.var (v + 209) = 0)
    (h1203 : ρ.var (v + 1203) = 0) (h1202 : ρ.var (v + 1202) = u + u)
    (hE : IsSymmOn E univ) (hrows : RowsAt E (d + 106) (d + 107) ρ) (hq : ColAt q (d + 103) ρ)
    (hqu : ∀ x, q x < u)
    (hrl : List.ofFn (fun b : Fin #K => (K.orderEmbOfFin rfl b).val) <+: ρ.arr (d + 111))
    (hren : ρ.arr (d + 300) = tab u (renN K))
    (l112 : u ≤ (ρ.arr (d + 112)).length) (l113 : onesOn E univ ≤ (ρ.arr (d + 113)).length)
    (hdead : Dead (d + 301) 7 ρ)
    (hcap : ρ.used + 8 * u + onesOn E univ + 2 < 2 ^ w)
    (hw : 3 * u + 2 * onesOn E univ + 2 < 2 ^ w) :
    WP w (piecesTail v d) (fun k τ => k ≤ 95 * (u + onesOn E univ + 1) ∧
      List.ofFn (rcolOf (compressMat E K rfl) (compressCol q K rfl)) <+: τ.arr (d + 112) ∧
      τ.var (v + 209) = 2 * (upEdges (compressMat E K rfl)).length ∧
      flat (Incidence.vals (upEdges (compressMat E K rfl))) <+: τ.arr (d + 113) ∧
      Fr (fun x => x = v + 209 ∨ win v 1200 1400 x)
        (fun B => B = d + 112 ∨ B = d + 113 ∨ d + 301 ≤ B ∧ B < d + 308) ρ τ) ρ := by
  have hrU : #K ≤ u := (card_le_univ K).trans (by simp)
  have hM' := isSymmOn_compress hE K (rfl : #K = #K)
  have hh' := onesOn_compress_le E K (rfl : #K = #K)
  have hrl' : #K ≤ (ρ.arr (d + 111)).length := by
    have := hrl.length_le
    simpa using this
  have d0 := hdead 0 (by omega)
  have d1 := hdead 1 (by omega)
  have d2 := hdead 2 (by omega)
  have d3 := hdead 3 (by omega)
  have d4 := hdead 4 (by omega)
  have d5 := hdead 5 (by omega)
  have d6 := hdead 6 (by omega)
  simp only [Nat.add_zero, show d + 301 + 1 = d + 302 by omega,
    show d + 301 + 2 = d + 303 by omega, show d + 301 + 3 = d + 304 by omega,
    show d + 301 + 4 = d + 305 by omega, show d + 301 + 5 = d + 306 by omega,
    show d + 301 + 6 = d + 307 by omega] at d0 d1 d2 d3 d4 d5 d6
  unfold piecesTail
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, hr, h1]
  refine ⟨by omega, ?_⟩
  refine (wp_scope_fr (N := #K + 1) (W := fun x => x = v + 209 ∨ win v 1200 1400 x)
    (B := fun B => B = d + 112 ∨ B = d + 113 ∨ d + 301 ≤ B ∧ B < d + 308)
    (Q := fun k τ => 1 + k ≤ 95 * (u + onesOn E univ + 1) ∧
      List.ofFn (rcolOf (compressMat E K rfl) (compressCol q K rfl)) <+: τ.arr (d + 112) ∧
      τ.var (v + 209) = 2 * (upEdges (compressMat E K rfl)).length ∧
      flat (Incidence.vals (upEdges (compressMat E K rfl))) <+: τ.arr (d + 113))
    (by simpa using d0.1) (by simpa using d0.2) (by simp) (by simp; omega) ?_).mono
    fun k τ ⟨⟨hk, p1, p2, p3⟩, hf⟩ =>
      ⟨hk, p1, p2, p3, (Fr.setVar ρ (Or.inr ⟨by omega, by omega⟩) _).trans hf⟩
  have l0 : d + 301 ∉ (ρ.setVar (v + 1204) (#K + 1)).live := by simpa using d0.1
  refine (wp_scope_fr (N := onesOn E univ) (W := fun x => x = v + 209 ∨ win v 1200 1400 x)
    (B := fun B => B = d + 112 ∨ B = d + 113 ∨ d + 301 ≤ B ∧ B < d + 308)
    (Q := fun k τ => 1 + (k + (#K + 1) + 1) ≤ 95 * (u + onesOn E univ + 1) ∧
      List.ofFn (rcolOf (compressMat E K rfl) (compressCol q K rfl)) <+: τ.arr (d + 112) ∧
      τ.var (v + 209) = 2 * (upEdges (compressMat E K rfl)).length ∧
      flat (Incidence.vals (upEdges (compressMat E K rfl))) <+: τ.arr (d + 113))
    (by simpa using d1.1) (by simpa using d1.2) (by simp [hh])
    (by rw [HState.used_alloc _ l0]; simp; omega) ?_).mono
    fun k τ ⟨⟨hk, p1, p2, p3⟩, hf⟩ => ⟨⟨hk, by simpa using p1, by simpa using p2,
      by simpa using p3⟩, hf⟩
  have l1 : d + 302 ∉ ((ρ.setVar (v + 1204) (#K + 1)).alloc (d + 301) (#K + 1)).live := by
    simpa using d1.1
  rw [wp_seq]
  refine (compRows_wp (w := w) (M := E) (K := K) (by simp [hu]) (by simp [h1]) (by simp [h1203])
    (hrows.of_eq (by simp) (by simp)) (by simp [hren]) (by simp) (by simp) (by omega)
    ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ (by omega)).mono
    fun c₁ τ₃ ⟨hc₁, hR, hv3, hf₃⟩ => ?_
  have tv : ∀ x, x ≠ v + 1203 → (x < v + 1260 ∨ v + 1273 ≤ x) → x ≠ v + 1204 →
      τ₃.var x = ρ.var x := fun x h1 h2 h3 => by
    rw [hf₃.var x (by omega)]
    simp [h3]
  have tA : ∀ A, A ≠ d + 301 → A ≠ d + 302 → τ₃.arr A = ρ.arr A := fun A h1 h2 => by
    rw [hf₃.arr A (by tauto)]
    simp [h1, h2]
  have tl : τ₃.live = (d + 302) :: (d + 301) :: ρ.live := by rw [hf₃.live]; simp
  have tu : τ₃.used = ρ.used + (#K + 1) + onesOn E univ := by
    rw [hf₃.used, HState.used_alloc _ l1, HState.used_alloc _ l0]
    simp
  have t208 := tv (v + 208) (by omega) (by omega) (by omega)
  have t209 := tv (v + 209) (by omega) (by omega) (by omega)
  have t204 := tv (v + 204) (by omega) (by omega) (by omega)
  have t1202 := tv (v + 1202) (by omega) (by omega) (by omega)
  have l3 : d + 303 ∉ τ₃.live := by rw [tl]; simp; exact d2.1
  refine (wp_scope_fr (N := #K) (W := fun x => x = v + 209 ∨ win v 1200 1400 x)
    (B := fun B => B = d + 112 ∨ B = d + 113 ∨ d + 301 ≤ B ∧ B < d + 308)
    (Q := fun k τ => 1 + (c₁ + k + onesOn E univ + 1 + (#K + 1) + 1) ≤
        95 * (u + onesOn E univ + 1) ∧
      List.ofFn (rcolOf (compressMat E K rfl) (compressCol q K rfl)) <+: τ.arr (d + 112) ∧
      τ.var (v + 209) = 2 * (upEdges (compressMat E K rfl)).length ∧
      flat (Incidence.vals (upEdges (compressMat E K rfl))) <+: τ.arr (d + 113))
    l3 (by rw [tA _ (by omega) (by omega)]; exact d2.2) (by rw [t208, hr])
    (by rw [tu]; omega) ?_).mono
    fun k τ ⟨⟨hk, p1, p2, p3⟩, hf⟩ => ⟨⟨hk, by simpa using p1, by simpa using p2,
      by simpa using p3⟩, (hf₃.mono (fun x hx => Or.inr (by simp only [win]; omega))
        fun A hA => Or.inr (Or.inr (by omega))).trans hf⟩
  rw [wp_seq]
  refine (edgePass_wp (M := compressMat E K rfl) (q := compressCol q K rfl)
    (by simp [t208, hr]) (by simp [t204, h1]) (by simp [t209, h209])
    (hR.of_eq (by simp) (by simp)) hM' (fun b hb => ?_)
    (by simp [tA _ (show d + 111 ≠ d + 301 by omega) (by omega)]; omega)
    (by simp) (by simp [tA _ (show d + 113 ≠ d + 301 by omega) (by omega)]; omega)
    ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
    (by omega) (fun b => by have := hqu (K.orderEmbOfFin rfl b); simp [compressCol]; omega)).mono
    fun c₂ τ₄ ⟨hc₂, h209', hedg', hkey', hf₄⟩ => ?_
  · simp only [HState.alloc_arr, show d + 111 ≠ d + 303 by omega,
      show d + 103 ≠ d + 303 by omega, ↓reduceIte, tA (d + 111) (by omega) (by omega),
      tA (d + 103) (by omega) (by omega)]
    exact rl_read hrl hq hb
  have uv : ∀ x, x ≠ v + 209 → (x < v + 1280 ∨ v + 1296 ≤ x) → τ₄.var x = τ₃.var x :=
    fun x h1 h2 => by rw [hf₄.var x (by omega)]; simp
  have uA : ∀ A, A ≠ d + 113 → A ≠ d + 303 → τ₄.arr A = τ₃.arr A := fun A h1 h2 => by
    rw [hf₄.arr A (by tauto)]
    simp [h2]
  have ul : τ₄.live = (d + 303) :: τ₃.live := by rw [hf₄.live]; simp
  have uu : τ₄.used = τ₃.used + #K := by rw [hf₄.used, HState.used_alloc _ l3]
  refine (rankCopy_wp (w := w) (v := v) (N := #K) (K := u + u)
    (key := natCol (Pieces.loopCol (compressMat E K rfl) (compressCol q K rfl)))
    (by rw [uv _ (by omega) (by omega), t208, hr])
    (by rw [uv _ (by omega) (by omega), t1202, h1202])
    (by rw [uv _ (by omega) (by omega), t204, h1]) (fun i hi => ?_) hkey'
    (by rw [uA _ (by omega) (by omega), tA _ (by omega) (by omega)]; omega)
    (by simp) (by simp) (by simp) (fun A hA => ?_) (by omega) (by omega)
    (by rw [uu, tu]; omega) (by omega)).mono fun c₃ τ₅ ⟨hc₃, hcol, hf₅⟩ => ?_
  · rw [show i = (⟨i, hi⟩ : Fin #K).val from rfl, natCol_val, Pieces.loopCol]
    have := hqu (K.orderEmbOfFin rfl ⟨i, hi⟩)
    simp only [compressCol]
    split_ifs <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    obtain ⟨hl, h0⟩ := hdead (A - (d + 301)) (by omega)
    rw [show d + 301 + (A - (d + 301)) = A by omega] at hl h0
    refine ⟨?_, by rw [uA _ (by omega) (by omega), tA _ (by omega) (by omega)]; exact h0⟩
    rw [ul, tl]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, hl⟩
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, (hf₄.mono (fun x hx => by simp only [win]; omega)
    fun A hA => by omega).trans (hf₅.mono (fun x hx => Or.inr hx) fun A hA => by omega)⟩
  · simp only [HState.free_arr, show d + 112 ≠ d + 303 by omega, ↓reduceIte]
    rw [ofFn_rcolOf]
    exact hcol
  · simp only [HState.free_var]
    rw [hf₅.var _ (by simp only [win]; omega)]
    exact h209'
  · simp only [HState.free_arr, show d + 113 ≠ d + 303 by omega, ↓reduceIte]
    rw [hf₅.arr _ (by omega)]
    exact hedg'

end GraphLinear.PhasesMachine
