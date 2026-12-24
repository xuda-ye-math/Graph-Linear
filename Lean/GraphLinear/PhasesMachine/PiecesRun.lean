import GraphLinear.PhasesMachine.PieceSelPass
import GraphLinear.PhasesMachine.PiecesTail

/-!
# The routine `pieces` of the phases

records lem::pieces on the word RAM: the removed set `K = smallSet E t` of the compact cut
matrix `E` (the points of the components of order at most `2 t`) by the selection pass
(`selPass` with the bound `2 t + 1`), its points in increasing order into `RL`, the restricted
rows, the edge list of the local instance into `EDG` and its colours `rcolOf` into `RCOL`
(`piecesTail`). `piecesImpl_spec` proves the contract `PiecesSpec`: at most
`112 u + 95 h + 105 ≤ 250 (u + h + 1)` operations, at most `8 u + h + 1` scratch cells.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Machine
open scoped Classical

/-- The set-up of `pieces`: the bound `2 t + 1` in `v + 1201`, the key bound `2 u` in
`v + 1202`, the counts `v + 208`, `v + 209`, `v + 1203` zero. -/
def piecesPre (v : ℕ) : Stmt :=
  .seq (.alu .add (v + 1201) (v + 1002) (v + 1002)) <|
  .seq (.alu .add (v + 1201) (v + 1201) (v + 204)) <|
  .seq (.alu .add (v + 1202) (v + 1000) (v + 1000)) <|
  .seq (.const (v + 208) 0) <| .seq (.const (v + 209) 0) (.const (v + 1203) 0)

/-- **`pieces`**: the set-up, the renumbering table `d + 300` (`u` cells), the selection of the
removed set and the local instance. -/
def piecesImpl (v d : ℕ) : Stmt :=
  .seq (piecesPre v) <| .scope (d + 300) (v + 1000) <|
  .seq (selPass true v d (v + 208) (d + 111) (d + 300)) (piecesTail v d)

namespace PiecesRun

theorem mem_smallSet_iff {u : ℕ} (E : Mat u) (t : ℕ) (x : Fin u) :
    x ∈ smallSet E t ↔ selCond true (t + t + 1) #(Components.compAt (offDiag E) univ x) := by
  simp only [smallSet, Pieces.small, mem_filter, mem_univ, true_and, selCond, ↓reduceIte]
  omega

theorem piecesPre_wp {w v u t : ℕ} {σ : HState} (hu : σ.var (v + 1000) = u)
    (ht : σ.var (v + 1002) = t) (h1 : σ.var (v + 204) = 1) (hw : 2 * u + 2 * t + 1 < 2 ^ w) :
    WP w (piecesPre v) (fun k τ => k = 6 ∧ τ.var (v + 1201) = t + t + 1 ∧
      τ.var (v + 1202) = u + u ∧ τ.var (v + 208) = 0 ∧ τ.var (v + 209) = 0 ∧
      τ.var (v + 1203) = 0 ∧ τ.var (v + 1000) = u ∧ τ.var (v + 204) = 1 ∧
      Fr (fun x => x = v + 208 ∨ x = v + 209 ∨ win v 1200 1400 x) (fun _ => False) σ τ) σ := by
  unfold piecesPre
  wp_simp [hu, ht, h1]
  refine ⟨by omega, by omega, by omega, PieceSel.fr_step (Fr.refl σ) (fun x hx => ?_)
    (fun _ _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl⟩
  simp only [win, not_or, not_and, not_lt] at hx
  simp only [HState.setVar_apply]
  split_ifs <;> first | rfl | omega

/-- A scope inside a frame, from the frame of its body. -/
theorem fr_scope {W B : ℕ → Prop} {σ τ : HState} {A N : ℕ} (h0 : σ.arr A = [])
    (h : Fr W B (σ.alloc A N) τ) : Fr W B σ (τ.free A) where
  var x hx := by simp only [HState.free_var]; rw [h.var x hx]; simp
  arr A' hA' := by
    simp only [HState.free_arr]
    split_ifs with e
    · rw [e, h0]
    · rw [h.arr A' hA']
      simp [e]
  len A' := by
    simp only [HState.free_arr]
    split_ifs with e
    · rw [e, h0]
    · rw [h.len A']
      simp [e]
  live := by simp [h.live]
  inp := by rw [HState.free_inp, h.inp]; rfl
  out := by rw [HState.free_out, h.out]; rfl
  tape := by rw [HState.free_tape, h.tape]; rfl
  head := by rw [HState.free_head, h.head]; rfl

end PiecesRun

open PiecesRun PiecesTail PieceEdges in
/-- **The routine `pieces` meets its contract** (records lem::pieces). -/
theorem piecesImpl_spec : PiecesSpec piecesImpl := by
  intro w v d u t E q σ hu ht hh h1 hE hrows hcomps hq hqu l111 l112 l113 hdead hcap
  obtain ⟨Ts, hT, hnc, hcl, hcoff, hcid⟩ := hcomps
  have hKu : #(smallSet E t) ≤ u := (card_le_univ _).trans (by simp)
  have d0 := hdead 0 (by omega)
  simp only [Nat.add_zero] at d0
  unfold piecesImpl
  rw [wp_seq]
  refine (piecesPre_wp hu ht h1 (by omega)).mono
    fun k₀ σ₁ ⟨hk₀, s1201, s1202, s208, s209, s1203, s1000, s204, f₁⟩ => ?_
  have e1 : ∀ X, σ₁.arr X = σ.arr X := fun X => f₁.arr X id
  have l1 : σ₁.live = σ.live := f₁.live
  have u1 : σ₁.used = σ.used := f₁.used
  have v1 : ∀ x, x ≠ v + 208 → x ≠ v + 209 → (x < v + 1200 ∨ v + 1400 ≤ x) →
      σ₁.var x = σ.var x := fun x a b c => f₁.var x (by simp only [win]; omega)
  have ha : d + 300 ∉ σ₁.live := by rw [l1]; exact d0.1
  rw [wp_scope]
  refine ⟨ha, by rw [s1000, u1]; omega, ?_⟩
  rw [s1000, wp_seq]
  refine (selPass_wp true (E := E) (Ts := Ts) (K := smallSet E t) (B := t + t + 1) hT
    (mem_smallSet_iff E t) (by simp [s1000]) (by simp [s204]) (by simp [s1201])
    (by simp [s208]) ⟨by omega, by omega, by omega, by omega⟩ (by simpa [e1] using hcid)
    (by simpa [e1] using hcoff) (by simp [e1]; omega) (by simp) (by omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)).mono
    fun c₁ ρ ⟨hc₁, hcnt, hsel, hren, hf₂⟩ => ?_
  have rv : ∀ x, x ≠ v + 208 → (x < v + 1240 ∨ v + 1248 ≤ x) → ρ.var x = σ₁.var x :=
    fun x a b => by rw [hf₂.var x (by omega)]; simp
  have rA : ∀ A, A ≠ d + 111 → A ≠ d + 300 → ρ.arr A = σ.arr A := fun A a b => by
    rw [hf₂.arr A (by tauto)]; simp [b, e1]
  have rl : ρ.live = (d + 300) :: σ.live := by rw [hf₂.live]; simp [l1]
  have ru : ρ.used = σ.used + u := by rw [hf₂.used, HState.used_alloc _ ha, u1]
  have dd : Dead (d + 301) 7 ρ := fun i hi => by
    obtain ⟨hl, h0⟩ := hdead (i + 1) (by omega)
    rw [show d + 300 + (i + 1) = d + 301 + i by omega] at hl h0
    refine ⟨by rw [rl]; simp only [List.mem_cons, not_or]; exact ⟨by omega, hl⟩, ?_⟩
    rw [rA _ (by omega) (by omega)]
    exact h0
  refine (piecesTail_wp (E := E) (q := q) (K := smallSet E t)
    (by rw [rv _ (by omega) (by omega), s1000]) (by rw [rv _ (by omega) (by omega),
      v1 _ (by omega) (by omega) (by omega), hh])
    (by rw [rv _ (by omega) (by omega), s204]) hcnt (by rw [rv _ (by omega) (by omega), s209])
    (by rw [rv _ (by omega) (by omega), s1203]) (by rw [rv _ (by omega) (by omega), s1202]) hE
    (hrows.of_eq (rA _ (by omega) (by omega)) (rA _ (by omega) (by omega)))
    (hq.of_eq (rA _ (by omega) (by omega))) hqu hsel hren
    (by rw [rA _ (by omega) (by omega)]; exact l112)
    (by rw [rA _ (by omega) (by omega)]; exact l113) dd (by rw [ru]; omega)
    (by omega)).mono fun c₂ τ ⟨hc₂, hcol, h209, hedg, hf₃⟩ => ?_
  have hh' := onesOn_compress_le E (smallSet E t) rfl
  refine ⟨by omega, ?_, ?_, ?_, ⟨upEdges _, isEdgeList_upEdges (isSymmOn_compress hE _ rfl), ?_,
    ?_⟩, ?_⟩
  · simp only [HState.free_var]
    rw [hf₃.var _ (by simp only [win]; omega)]
    exact hcnt
  · simp only [HState.free_arr, show d + 111 ≠ d + 300 by omega, ↓reduceIte]
    rw [hf₃.arr _ (by omega)]
    exact hsel
  · simp only [HState.free_arr, show d + 112 ≠ d + 300 by omega, ↓reduceIte]
    exact hcol
  · simpa using h209
  · simp only [HState.free_arr, show d + 113 ≠ d + 300 by omega, ↓reduceIte]
    exact hedg
  · exact (f₁.mono (fun x hx => hx) fun _ h => h.elim).trans (fr_scope (by rw [e1]; exact d0.2)
      ((hf₂.mono (fun x hx => by simp only [win]; omega) fun A hA => by omega).trans
        (hf₃.mono (fun x hx => by simp only [win] at hx ⊢; omega) fun A hA => by omega)))

end GraphLinear.PhasesMachine
