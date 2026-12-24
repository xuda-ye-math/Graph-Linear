import GraphLinear.Relations.GadgetDecode
import GraphLinear.Routines.LocalCount

/-!
# Reading the labels of the original vertices

After the canonization of the gadget of `model lem::relations`, the array `P` holds the label
of every slot. `readLabels r nv bv P G RES` reads the labels `P[y * B]` of the original
vertices `y < u` into a scoped array `G` (`gather`) and stores in `RES[x]` the number of
original vertices with a smaller label than `x` (`countRank`): the position of `x` when the
original vertices are sorted by their labels, which is `Relations.readOff`. It costs exactly
`6 u² + 16 u + 8` operations (`readLabels_wp`).

`tab_lessCount_label`: for the labelling `tapeLabel w W` of the gadget of the compressed structure
written by the tape program of the Wiebking hypothesis, these positions are the local
canonization `Relations.localCanon (hW.canonizerAt w) X`.

The routine uses the variables `r, …, r + 12` (`r, …, r + 8` for `countRank`, `r + 9` the
index, `r + 10` the flag, `r + 11` the slot, `r + 12` the label) and reads the constant one
from `r + 13`, the number `u` from `nv` and the block size `B` from `bv`.
-/

namespace GraphLinear.Routines.Local

open Structured Relations Tape

variable {w : ℕ}

/-- One label: `G[y] := P[y * B]; y := y + 1; f := y < u`. -/
def labelRound (r nv bv P G : ℕ) : Stmt :=
  .seq (.alu .mul (r + 11) (r + 9) bv) <| .seq (.load (r + 12) P (r + 11)) <|
    .seq (.store G (r + 9) (r + 12)) <| .seq (.alu .add (r + 9) (r + 9) (r + 13))
      (.alu .lt (r + 10) (r + 9) nv)

/-- Copy the labels of the original vertices into `G`. -/
def gather (r nv bv P G : ℕ) : Stmt :=
  .seq (.const (r + 9) 0) <| .seq (.alu .lt (r + 10) (r + 9) nv)
    (.loop (r + 10) (labelRound r nv bv P G))

/-- Read the labels of the original vertices and store the position of every original vertex
in the order of the labels. -/
def readLabels (r nv bv P G RES : ℕ) : Stmt :=
  .scope G nv <| .seq (gather r nv bv P G) (countRank r nv G RES)

theorem gather_wp {r nv bv P G u B N : ℕ} {lab : ℕ → ℕ} (hidx : ∀ y < u, y * B < N)
    (hw : u + 1 < 2 ^ w) (hN : N < 2 ^ w) (hnv : nv < r ∨ r + 12 < nv)
    (hbv : bv < r ∨ r + 12 < bv) (hGP : G ≠ P) {σ : HState} (h0 : σ.var nv = u)
    (hb : σ.var bv = B) (h1 : σ.var (r + 13) = 1) (hP : σ.arr P = tab N lab)
    (hG : (σ.arr G).length = u) :
    WP w (gather r nv bv P G) (fun c σ' => c = 6 * u + 3 ∧
      σ'.arr G = tab u fun y => lab (y * B)) σ := by
  have n9 : nv ≠ r + 9 := by omega
  have n10 : nv ≠ r + 10 := by omega
  have n11 : nv ≠ r + 11 := by omega
  have n12 : nv ≠ r + 12 := by omega
  have b9 : bv ≠ r + 9 := by omega
  have b10 : bv ≠ r + 10 := by omega
  have b11 : bv ≠ r + 11 := by omega
  have b12 : bv ≠ r + 12 := by omega
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℕ → ℕ, σ.arr G = tab u g₀ := ⟨_, eq_tab hG⟩
  wp_simp [gather, h0, n9]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const u (fun y ρ => ρ.var (r + 9) = y ∧
      ρ.var (r + 10) = (if y < u then 1 else 0) ∧ ρ.var nv = u ∧ ρ.var bv = B ∧
      ρ.var (r + 13) = 1 ∧ ρ.arr P = tab N lab ∧
      ρ.arr G = tab u (fun x => if x < y then lab (x * B) else g₀ x)) 5 ?_ ?_ ?_ ?_
  · rintro y ρ hy ⟨-, g10, -⟩
    rw [g10]; split_ifs <;> simp <;> omega
  · rintro y ρ hy ⟨g9, g10, g0, gb, g1, gP, gG⟩
    have hyB := hidx y hy
    wp_simp [labelRound, g9, g0, gb, g1, gP, gG, n9, n10, n11, n12, b9, b10, b11, b12, hGP,
      hGP.symm, getD_tab _ hyB, length_tab, set_tab]
    refine ⟨by omega, hyB, hy, by omega, by split_ifs <;> omega, tab_congr fun x _ => ?_⟩
    rw [Function.update_apply]
    split_ifs with h1 h2 h3 <;> first | rfl | omega | (subst h1; rfl)
  · rintro ρ ⟨-, -, -, -, -, -, gG⟩
    exact ⟨by ring, gG.trans (tab_congr fun x hx => by simp [hx])⟩
  · simp [h0, hb, h1, hP, hg₀, n9, n10, b9, b10]

theorem readLabels_core {r nv bv P G RES u B N : ℕ} {lab : ℕ → ℕ} (hidx : ∀ y < u, y * B < N)
    (hw : u + 1 < 2 ^ w) (hN : N < 2 ^ w) (hnv : nv < r ∨ r + 12 < nv)
    (hbv : bv < r ∨ r + 12 < bv) (hGP : G ≠ P) (hRG : RES ≠ G) {σ : HState}
    (hcap : σ.used + u < 2 ^ w) (hl : G ∉ σ.live) (h0 : σ.var nv = u) (hb : σ.var bv = B)
    (h1 : σ.var (r + 13) = 1) (hP : σ.arr P = tab N lab) (hR : (σ.arr RES).length = u) :
    WP w (readLabels r nv bv P G RES) (fun c σ' => c = 6 * u * u + 16 * u + 8 ∧
      σ'.arr RES = tab u (lessCount (fun y => lab (y * B)) u)) σ := by
  wp_simp [readLabels, h0, hl]
  refine ⟨hcap, ?_⟩
  refine ((gather_wp (lab := lab) hidx hw hN hnv hbv hGP (by simp [h0]) (by simp [hb])
    (by simp [h1]) (by simp [hGP.symm, hP]) (by simp)).frame').mono
    fun c₁ ρ ⟨⟨hc₁, hG⟩, hf⟩ => ?_
  have e0 : ρ.var nv = u := by
    rw [hf.var nv (by simp [gather, labelRound, Stmt.Assigns]; omega)]
    simp [h0]
  have eR : (ρ.arr RES).length = u := by
    rw [hf.arr RES (by simp [gather, labelRound, Stmt.Writes]; exact hRG)]
    simp [hRG, hR]
  refine (countRank_core (key := fun y => lab (y * B)) le_rfl hw (by omega) hRG e0 hG
    eR).mono fun c₂ ρ₂ ⟨hc₂, hR₂⟩ => ?_
  refine ⟨by rw [hc₁, hc₂]; ring, ?_⟩
  simp [hRG, hR₂]

/-- **Reading the labels of the original vertices.** With the labels `P[i] = lab i` for
`i < N`, the slots `y * B` of the original vertices `y < u` below `N`, and an array `RES` of
`u` cells, `readLabels` leaves in `RES[x]` the number of original vertices `y` with
`lab (y * B) < lab (x * B)`, in exactly `6 u² + 16 u + 8` operations; it changes nothing else
but the variables `r, …, r + 12` and the scoped array `G`. -/
theorem readLabels_wp {r nv bv P G RES u B N : ℕ} {lab : ℕ → ℕ} (hidx : ∀ y < u, y * B < N)
    (hw : u + 1 < 2 ^ w) (hN : N < 2 ^ w) (hnv : nv < r ∨ r + 12 < nv)
    (hbv : bv < r ∨ r + 12 < bv) (hGP : G ≠ P) (hRG : RES ≠ G) {σ : HState}
    (hcap : σ.used + u < 2 ^ w) (hl : G ∉ σ.live) (h0 : σ.var nv = u) (hb : σ.var bv = B)
    (h1 : σ.var (r + 13) = 1) (hP : σ.arr P = tab N lab) (hR : (σ.arr RES).length = u) :
    WP w (readLabels r nv bv P G RES) (fun c σ' => c = 6 * u * u + 16 * u + 8 ∧
      σ'.arr RES = tab u (lessCount (fun y => lab (y * B)) u) ∧
      Keeps (fun x => r ≤ x ∧ x ≤ r + 12) (fun A => A = RES ∨ A = G) σ σ' ∧
      σ'.live = σ.live ∧ σ'.used = σ.used) σ :=
  (((readLabels_core hidx hw hN hnv hbv hGP hRG hcap hl h0 hb h1 hP hR).frame').used_frame
    fun A _ => by
      simp [readLabels, gather, labelRound, countRank, cntRound, cntInner, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hR⟩, hf⟩, hu⟩ => ⟨hc, hR, hf.keeps (fun x h => by
        simp only [readLabels, gather, labelRound, countRank, cntRound, cntInner,
          Stmt.Assigns, false_or] at h
        omega)
      (fun A h => by
        simp only [readLabels, gather, labelRound, countRank, cntRound, cntInner, Stmt.Writes,
          false_or, or_false] at h
        tauto)
      (by simp [readLabels, gather, labelRound, countRank, cntRound, cntInner, Stmt.Reads])
      (by simp [readLabels, gather, labelRound, countRank, cntRound, cntInner, Stmt.Prints])
      (by simp [readLabels, gather, labelRound, countRank, cntRound, cntInner, Stmt.Moves]),
      hf.live, hu⟩

/-! ### The labels of the tape program -/

variable {A j κW : ℕ} {F : ∀ u, Graph u → Graph u} {W : Machine.Program}

/-- **The read-off of the canonized gadget is the local canonization.** On words of `w` bits
admissible for the gadget, the positions of the original vertices in the order of the labels
that the tape program writes for the gadget of the compressed structure are the labelling
`Relations.localCanon` of `X` for the canonizer `hW.canonizerAt w`. -/
theorem tab_lessCount_label (hW : WiebkingSpec A j W κW F) {u : ℕ} (X : Coloured u)
    (hw : κW * Scales.b (gadgetSize u (u ^ 2 + 1)) ≤ w) :
    tab u (lessCount (fun y => permTab (tapeLabel w W (gadget (u ^ 2 + 1) (compress X)))
      (y * blockSize (u ^ 2 + 1))) u) = tab u (permTab (localCanon (hW.canonizerAt w) X)) := by
  refine tab_congr fun x hx => ?_
  have hg : Function.Injective fun y : Fin u =>
      tapeLabel w W (gadget (u ^ 2 + 1) (compress X)) (origSlot (u ^ 2 + 1) y) :=
    (Equiv.injective _).comp (origSlot_injective _)
  rw [← readOff_eq_lessCount hg _ (fun y => ?_) ⟨x, hx⟩]
  · simp [permTab, hx, localCanon, colouredCanon, hW.canonizerAt_canon hw]
  · have h := (origSlot (u := u) (u ^ 2 + 1) y).isLt
    rw [origSlot_val] at h
    rw [permTab, dite_eq_left h]
    rfl

end GraphLinear.Routines.Local
