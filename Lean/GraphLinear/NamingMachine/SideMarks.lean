import GraphLinear.NamingMachine.SideClass

/-!
# Marking a segment of the sorted vertices on the word RAM

anchors def::sides, the prefixes of the rankings of a side. After the index sort `OUT` of a list
`L` of vertices, the vertex at the sorted position `p` is `L[OUT[p]]`. `markLoop` marks the
vertices at the positions `p < P` in an array of marks (`markLoop_wp`, the set `B₀`); `wLoop`
copies the vertices at the positions `P₀ + j`, `j < W`, into `QV` and marks them (`wLoop_wp`,
the set `W` and the cells `P`).
-/

namespace GraphLinear.NamingMachine.SideMarks

open Structured Routines SideRows SideClass

variable {w : ℕ}

/-- The marks of the values `sv p`, `p < P`. -/
def segMarks (n P : ℕ) (sv : ℕ → ℕ) : List ℕ :=
  tab n fun y => if y ∈ (List.range P).map sv then 1 else 0

theorem segMarks_succ (n P : ℕ) (sv : ℕ → ℕ) :
    (segMarks n P sv).set (sv P) 1 = segMarks n (P + 1) sv := by
  rw [segMarks, segMarks, set_tab]
  refine tab_congr fun y _ => ?_
  rw [Function.update_apply, List.range_succ, List.map_append]
  by_cases h : y = sv P
  · subst h; simp
  · simp [h]

/-- One round of `markLoop` (position `p` in `v + 120`): `MK[L[OUT[p]]] := 1`. -/
def markRound (t v L OUT MK : ℕ) : Stmt :=
  .seq (.load (v + 122) OUT (v + 120)) <| .seq (.load (v + 123) L (v + 122))
    (.store MK (v + 123) (t + 4))

/-- The marks of the sorted vertices at the positions `p < lim`. -/
def markLoop (t v L OUT MK lim : ℕ) : Stmt :=
  forLoop (v + 120) lim (v + 121) (t + 4) (markRound t v L OUT MK)

theorem markLoop_core {t v L OUT MK lim n P : ℕ} {ix sv : ℕ → ℕ} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hlim : lim < v + 120 ∨ v + 130 ≤ lim)
    (hlt : lim ≠ t + 4) (h1 : σ.var (t + 4) = 1) (hP : σ.var lim = P)
    (hsv : ∀ p < P, (σ.arr OUT)[p]? = some (ix p) ∧ (σ.arr L)[ix p]? = some (sv p) ∧ sv p < n)
    (hMK : σ.arr MK = tab n fun _ => 0) (hd : MK ≠ OUT ∧ MK ≠ L) (hw : P + 1 < 2 ^ w) :
    WP w (markLoop t v L OUT MK lim) (fun c τ => c ≤ 6 * P + 3 ∧
      τ.arr MK = segMarks n P sv) σ := by
  have htv0 : ∀ i, i < 200 → (t = v + i ↔ False) := fun i hi => iff_false_intro (by omega)
  refine forLoop_wp_const P (fun p ρ => (∀ B, B ≠ MK → ρ.arr B = σ.arr B) ∧
      ρ.arr MK = segMarks n p sv) 3
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp only [markRound, Stmt.Assigns, or_false]; omega)
    (by simp only [markRound, Stmt.Assigns, or_false]; omega)
    (by simp only [markRound, Stmt.Assigns, or_false]; omega) hP h1 (by omega)
    (fun _ _ _ h => h) (fun _ _ _ h => h) ⟨fun _ _ => rfl, by simp [hMK, segMarks]⟩
    (fun p ρ hp hI hi _ ho => ?_) (fun c ρ hc hI _ _ _ _ => ⟨by omega, hI.2⟩)
  obtain ⟨hA, hM⟩ := hI
  obtain ⟨h1', h2', h3'⟩ := hsv p hp
  have hl1 : p < (σ.arr OUT).length := (List.getElem?_eq_some_iff.1 h1').1
  have hl2 : ix p < (σ.arr L).length := (List.getElem?_eq_some_iff.1 h2').1
  wp_simp [markRound, hi, hA OUT hd.1.symm, hA L hd.2.symm, h1', h2', hM, htv0, ho,
    Nat.reduceLT]
  refine ⟨hl1, hl2, by simp [segMarks]; exact h3', ?_⟩
  refine ⟨by omega, fun B hB => ?_, segMarks_succ n p sv⟩
  simp only [hB, ↓reduceIte]
  exact hA B hB

theorem markLoop_wp {t v L OUT MK lim n P : ℕ} {ix sv : ℕ → ℕ} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hlim : lim < v + 120 ∨ v + 130 ≤ lim)
    (hlt : lim ≠ t + 4) (h1 : σ.var (t + 4) = 1) (hP : σ.var lim = P)
    (hsv : ∀ p < P, (σ.arr OUT)[p]? = some (ix p) ∧ (σ.arr L)[ix p]? = some (sv p) ∧ sv p < n)
    (hMK : σ.arr MK = tab n fun _ => 0) (hd : MK ≠ OUT ∧ MK ≠ L)
    (hw : P + 1 < 2 ^ w) :
    WP w (markLoop t v L OUT MK lim) (fun c τ => c ≤ 6 * P + 3 ∧
      τ.arr MK = segMarks n P sv ∧
      Frm (fun z => v + 120 ≤ z ∧ z < v + 130) (· = MK) σ τ) σ :=
  (wp_frm (markLoop_core ht hlim hlt h1 hP hsv hMK hd hw)
    (fun z h => by
      simp only [markLoop, markRound, forLoop, Stmt.Assigns, or_false] at h
      omega)
    (fun B h => by
      simp only [markLoop, markRound, forLoop, Stmt.Writes, or_false, false_or] at h
      exact h)
    (fun B h => by simp [markLoop, markRound, forLoop, scopesArr] at h)
    (fun B => by simp [markLoop, markRound, forLoop, Stmt.Pushes])
    (by simp [markLoop, markRound, forLoop, Stmt.Reads])
    (by simp [markLoop, markRound, forLoop, Stmt.Prints])
    (by simp [markLoop, markRound, forLoop, Stmt.Moves])).mono
    fun _ _ ⟨⟨hc, hM⟩, hf⟩ => ⟨hc, hM, hf⟩

/-- One round of `wLoop` (index `j` in `v + 120`, the start `P₀` in `v + 71`):
`x := L[OUT[P₀ + j]]`, `QV[j] := x`, `UM[x] := 1`. -/
def wRound (t v L OUT QV UM : ℕ) : Stmt :=
  .seq (.alu .add (v + 124) (v + 71) (v + 120)) <| .seq (.load (v + 122) OUT (v + 124)) <|
  .seq (.load (v + 123) L (v + 122)) <| .seq (.store QV (v + 120) (v + 123))
    (.store UM (v + 123) (t + 4))

/-- The sorted vertices at the positions `P₀ + j`, `j < lim`, into `QV`, marked in `UM`. -/
def wLoop (t v L OUT QV UM lim : ℕ) : Stmt :=
  forLoop (v + 120) lim (v + 121) (t + 4) (wRound t v L OUT QV UM)

theorem wLoop_core {t v L OUT QV UM lim n P₀ W : ℕ} {ix sv : ℕ → ℕ} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hlim : lim < v + 120 ∨ v + 130 ≤ lim)
    (hlt : lim ≠ t + 4) (h1 : σ.var (t + 4) = 1) (hW : σ.var lim = W) (hP : σ.var (v + 71) = P₀)
    (hsv : ∀ j < W, (σ.arr OUT)[P₀ + j]? = some (ix j) ∧ (σ.arr L)[ix j]? = some (sv j) ∧
      sv j < n)
    (hQV : W ≤ (σ.arr QV).length) (hUM : σ.arr UM = tab n fun _ => 0)
    (hd : QV ≠ OUT ∧ QV ≠ L ∧ UM ≠ OUT ∧ UM ≠ L ∧ QV ≠ UM) (hw : P₀ + W + 1 < 2 ^ w) :
    WP w (wLoop t v L OUT QV UM lim) (fun c τ => c ≤ 8 * W + 3 ∧
      (τ.arr QV).take W = (List.range W).map sv ∧ τ.arr UM = segMarks n W sv) σ := by
  have htv0 : ∀ i, i < 200 → (t = v + i ↔ False) := fun i hi => iff_false_intro (by omega)
  refine forLoop_wp_const W (fun j ρ => (∀ B, B ≠ QV → B ≠ UM → ρ.arr B = σ.arr B) ∧
      ρ.var (v + 71) = P₀ ∧ (ρ.arr QV).length = (σ.arr QV).length ∧
      (ρ.arr QV).take j = (List.range j).map sv ∧ ρ.arr UM = segMarks n j sv) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp only [wRound, Stmt.Assigns, or_false]; omega)
    (by simp only [wRound, Stmt.Assigns, or_false]; omega)
    (by simp only [wRound, Stmt.Assigns, or_false]; omega) hW h1 (by omega)
    (fun j ρ y h => ⟨h.1, by simp only [HState.setVar_var, Function.update_apply]; split_ifs <;>
      omega, h.2.2⟩)
    (fun j ρ y h => ⟨h.1, by simp only [HState.setVar_var, Function.update_apply]; split_ifs <;>
      omega, h.2.2⟩)
    ⟨fun _ _ _ => rfl, hP, rfl, by simp, by simp [hUM, segMarks]⟩
    (fun j ρ hj hI hi _ ho => ?_) (fun c ρ hc hI _ _ _ _ => ⟨by omega, hI.2.2.2⟩)
  obtain ⟨hA, h71, hl, hq, hM⟩ := hI
  obtain ⟨h1', h2', h3'⟩ := hsv j hj
  have hl1 : P₀ + j < (σ.arr OUT).length := (List.getElem?_eq_some_iff.1 h1').1
  have hl2 : ix j < (σ.arr L).length := (List.getElem?_eq_some_iff.1 h2').1
  have hO : ρ.arr OUT = σ.arr OUT := hA OUT hd.1.symm hd.2.2.1.symm
  have hL : ρ.arr L = σ.arr L := hA L hd.2.1.symm hd.2.2.2.1.symm
  have hUQ : UM ≠ QV := hd.2.2.2.2.symm
  have hQU : QV ≠ UM := hd.2.2.2.2
  wp_simp [wRound, hi, h71, hO, hL, h1', h2', hM, htv0, ho, Nat.reduceLT, hUQ, hQU]
  refine ⟨by omega, hl1, hl2, by omega, by simp [segMarks]; exact h3', ?_⟩
  refine ⟨by omega, fun B hB hB' => ?_, by simp [hl], ?_, segMarks_succ n j sv⟩
  · simp only [hB, hB', ↓reduceIte]
    exact hA B hB hB'
  · rw [take_set_succ (by omega), hq, List.range_succ, List.map_append]
    rfl

theorem wLoop_wp {t v L OUT QV UM lim n P₀ W : ℕ} {ix sv : ℕ → ℕ} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hlim : lim < v + 120 ∨ v + 130 ≤ lim)
    (hlt : lim ≠ t + 4) (h1 : σ.var (t + 4) = 1) (hW : σ.var lim = W) (hP : σ.var (v + 71) = P₀)
    (hsv : ∀ j < W, (σ.arr OUT)[P₀ + j]? = some (ix j) ∧ (σ.arr L)[ix j]? = some (sv j) ∧
      sv j < n)
    (hQV : W ≤ (σ.arr QV).length) (hUM : σ.arr UM = tab n fun _ => 0)
    (hd : QV ≠ OUT ∧ QV ≠ L ∧ UM ≠ OUT ∧ UM ≠ L ∧ QV ≠ UM)
    (hw : P₀ + W + 1 < 2 ^ w) :
    WP w (wLoop t v L OUT QV UM lim) (fun c τ => c ≤ 8 * W + 3 ∧
      (τ.arr QV).take W = (List.range W).map sv ∧ τ.arr UM = segMarks n W sv ∧
      Frm (fun z => v + 120 ≤ z ∧ z < v + 130) (fun B => B = QV ∨ B = UM) σ τ) σ :=
  (wp_frm (wLoop_core ht hlim hlt h1 hW hP hsv hQV hUM hd hw)
    (fun z h => by
      simp only [wLoop, wRound, forLoop, Stmt.Assigns, or_false] at h
      omega)
    (fun B h => by
      simp only [wLoop, wRound, forLoop, Stmt.Writes, or_false, false_or] at h
      exact h)
    (fun B h => by simp [wLoop, wRound, forLoop, scopesArr] at h)
    (fun B => by simp [wLoop, wRound, forLoop, Stmt.Pushes])
    (by simp [wLoop, wRound, forLoop, Stmt.Reads])
    (by simp [wLoop, wRound, forLoop, Stmt.Prints])
    (by simp [wLoop, wRound, forLoop, Stmt.Moves])).mono
    fun _ _ ⟨⟨hc, hq, hM⟩, hf⟩ => ⟨hc, hq, hM, hf⟩

end GraphLinear.NamingMachine.SideMarks
