import GraphLinear.Routines.LocalEdges
import GraphLinear.Routines.LocalGadget
import GraphLinear.Routines.LocalRead
import GraphLinear.Routines.TapeDecode
import GraphLinear.Structured.Incidence

/-!
# Canonizing the gadget of a small coloured structure

`gadgetCall W t a RES` canonizes a coloured structure `Y` on `[u]` with colours below
`u² + 1` by one call of the tape program `W` of the Wiebking hypothesis
(`model lem::relations`): it stores the edge list of the gadget `Relations.gadget (u² + 1) Y`
(`edges`), builds its incidence lists (`Incidence.build`), writes it on the tape, calls `W` and
reads the labelling (`Tape.canonize`), and reads off the positions of the original vertices in
the order of their labels into the array `RES` (`readLabels`).

`gadgetCall_core`: with `N = gadgetSize u (u² + 1)` the order of the gadget, the cost is at
most `tapeTime w W (gadget (u² + 1) Y) + regBound W + 21 N² + 89 N + 6 u² + 16 u + 74`, the
tape is blank again with the head at `0`, and `RES[x]` is the number of original vertices
whose label is smaller than the label of `x`. The word length must be admissible for `W` on
graphs of order `N`, `N² + N + 9` must be a word, and `7 N + u + 1` further cells must be
available.

The routine reads `u`, `u²`, the constants one and zero from the variables `t + 38`, `t + 39`,
`t + 73`, `t + 74` and the colours of `Y` from the arrays `a + 8` and `a + 10`; it uses the
variables `t + 22, …, t + 72` and the arrays `a, …, a + 4`, `a + 6` and `a + 14`.
-/

namespace GraphLinear.Routines.Local

open Machine Structured Structured.Incidence Relations Tape

variable {w : ℕ}

/-- The number of leaves used by the routine is the type code of the gadget plus two. -/
theorem mcode_eq_coreCode {u : ℕ} (Y : Coloured u) (q : ℕ) :
    mcode u (vcN Y) (pcTab Y) q = coreCode Y q + 2 := by
  unfold mcode coreCode pcTab
  split_ifs <;> omega

/-- Store the edge list of the gadget, build its incidence lists, canonize it with the tape
program `W` and read off the positions of the original vertices into `RES`. -/
def gadgetCall (W : Program) (t a RES : ℕ) : Stmt :=
  .scope a (t + 74) <| .seq (edges (t + 22) a) <| .seq (.const (t + 40) 3) <|
    .seq (.alu .mul (t + 40) (t + 40) (t + 39)) <| .seq (.alu .add (t + 40) (t + 38) (t + 40)) <|
    .seq (.alu .mul (t + 40) (t + 40) (t + 24)) <| .seq (.alu .mul (t + 41) (t + 34) (t + 73)) <|
    build (t + 40) a <| .seq (.alu .mul (t + 49) (t + 40) (t + 73)) <|
      canonize W (t + 49) a (readLabels (t + 60) (t + 38) (t + 24) (a + 4) (a + 14) RES)

variable {A j κW : ℕ} {F : ∀ u, Graph u → Graph u} {W : Program}

theorem gadgetCall_core (hW : WiebkingSpec A j W κW F) {t a RES u N : ℕ} {Y : Coloured u}
    (hY : Y.Bounded (u ^ 2 + 1)) (hN : N = gadgetSize u (u ^ 2 + 1))
    (hwW : κW * Scales.b N ≤ w) (hw : N * N + N + 9 < 2 ^ w)
    (hRES : RES < a ∨ a + 14 < RES) {σ : HState} (hcap : σ.used + 7 * N + u + 1 < 2 ^ w)
    (hl : ∀ B ∈ [a, a + 1, a + 2, a + 3, a + 4, a + 6, a + 14], B ∉ σ.live)
    (h38 : σ.var (t + 38) = u) (h39 : σ.var (t + 39) = u * u) (h73 : σ.var (t + 73) = 1)
    (h74 : σ.var (t + 74) = 0) (hVR : σ.arr (a + 8) = tab u (vcN Y))
    (hPR : σ.arr (a + 10) = tab (u * u) (pcTab Y)) (hM : σ.arr (a + 6) = [])
    (hT : σ.tape = fun _ => false) (hh : σ.head = 0) (hR : (σ.arr RES).length = u) :
    WP w (gadgetCall W t a RES) (fun c σ' =>
      c ≤ tapeTime w W (gadget (u ^ 2 + 1) Y) + Program.regBound W + 21 * N * N + 89 * N +
        6 * u * u + 16 * u + 74 ∧
      σ'.arr RES = tab u (lessCount (fun y => permTab (tapeLabel w W (gadget (u ^ 2 + 1) Y))
        (y * blockSize (u ^ 2 + 1))) u) ∧
      σ'.tape = (fun _ => false) ∧ σ'.head = 0) σ := by
  subst hN
  obtain ⟨es, hes, hvals, hlen⟩ := exists_isEdgeList_gadget hY
  obtain ⟨B, hB⟩ : ∃ B, B = 4 * (u * u) + 9 := ⟨_, rfl⟩
  have hBS : blockSize (u ^ 2 + 1) = B := by rw [hB, blockSize]; ring
  have hNB : gadgetSize u (u ^ 2 + 1) = (u + 3 * (u * u)) * B := by
    rw [gadgetSize, coreCount, hBS, sq]
  have hpairs : corePairs u B (mcode u (vcN Y) (pcTab Y)) = vals es := by
    rw [hvals, gadgetPairs, hBS]
    congr 1
    funext q
    exact mcode_eq_coreCode Y q
  have hm : (vals es).length = es.length := by simp [vals]
  have huB : u ≤ u * B := Nat.le_mul_of_pos_right _ (by omega)
  have hNe : (u + 3 * (u * u)) * B = u * B + 3 * (u * u * B) := by ring
  have hqB : u * u * 9 ≤ u * u * B := Nat.mul_le_mul_left _ (by omega)
  have hCN : u + 3 * (u * u) ≤ (u + 3 * (u * u)) * B := Nat.le_mul_of_pos_right _ (by omega)
  have hvr : ∀ x < u, vcN Y x ≤ u * u := fun x hx => by
    rw [vcN_of_lt Y hx]
    have := hY.1 ⟨x, hx⟩
    rw [sq] at this
    omega
  have hpr : ∀ x < u * u, pcTab Y x ≤ u * u := fun x hx => by
    rw [pcTab_of_lt Y hx]
    have := hY.2 ⟨x / u, div_lt_of_lt_mul_self hx⟩ ⟨x % u, mod_lt_of_lt_mul_self hx⟩
    rw [sq] at this
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl
  obtain ⟨l0, l1, l2, l3, l4, l6, l14⟩ := hl
  wp_simp [gadgetCall, h74, l0]
  refine ⟨by omega, ?_⟩
  refine (edges_wp (s := t + 22) (a := a) (u := u) (B := B) (v := σ.used) (vr := vcN Y)
    (pr := pcTab Y) (L := σ.live) hB hvr hpr (by omega) (by omega) l0 (by simp [h38])
    (by simp [h39]) (by simp [hVR]) (by simp [hPR]) (by simp) (by simp)
    (by rw [HState.used_alloc _ l0]; rfl)).mono
    fun k₁ ρ ⟨hk₁, hE, h34, hus, h24, hkp, hlv⟩ => ?_
  have hk₁' : k₁ ≤ 8 * gadgetSize u (u ^ 2 + 1) + 14 := by
    rw [hNB]
    exact hk₁.trans (edges_cost_le u (by omega))
  have v38 : ρ.var (t + 38) = u := by rw [hkp.var _ (by omega)]; simp [h38]
  have v39 : ρ.var (t + 39) = u * u := by rw [hkp.var _ (by omega)]; simp [h39]
  have v73 : ρ.var (t + 73) = 1 := by rw [hkp.var _ (by omega)]; simp [h73]
  rw [hpairs] at hE h34 hus
  wp_simp [v38, v39, v73, h24, h34]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  refine build_wp (t := t + 40) (a := a) (n := gadgetSize u (u ^ 2 + 1)) (es := vals es)
    (fun e he => by
      simp only [vals, List.mem_map] at he
      obtain ⟨f, -, rfl⟩ := he
      exact ⟨f.1.2, f.2.2⟩) (by simp [hus]; omega) (by simp [hNB]) (by simp) (by simp [hE])
    (by simp [hlv, l1]) (by simp [hlv, l2]) (by simp [hlv, l3]) fun τ hb => ?_
  have w40 : τ.var (t + 40) = gadgetSize u (u ^ 2 + 1) := by
    rw [hb.var _ (by omega)]; simp [hNB]
  have w73 : τ.var (t + 73) = 1 := by rw [hb.var _ (by omega)]; simp [v73]
  wp_simp [w40, w73]
  refine ⟨by omega, ?_⟩
  refine canonize_wp (v := t + 49) (a := a) hW hes hwW (by omega) (by omega)
    (by rw [HState.used_setVar, hb.used]; simp [hus]; omega) (by simp) hb.offs hb.placed
    (by simp [hb.live, hlv, l4]) (by simp [hb.live, hlv, l6])
    (by
      rw [HState.setVar_arr, hb.arr _ (by omega) (by omega) (by omega)]
      simp only [HState.setVar_arr]
      rw [hkp.arr _ (by omega)]
      simp [hM])
    (by
      rw [HState.setVar_tape, hb.tape]
      simp only [HState.setVar_tape]
      rw [hkp.tape]
      simp [hT])
    (by
      rw [HState.setVar_head, hb.head]
      simp only [HState.setVar_head]
      rw [hkp.head]
      simp [hh]) fun τ₂ hD => ?_
  have x38 : τ₂.var (t + 38) = u := by
    rw [hD.var _ (by omega), HState.setVar_var, Function.update_of_ne (by omega),
      hb.var _ (by omega)]
    simp [v38]
  have x24 : τ₂.var (t + 24) = B := by
    rw [hD.var _ (by omega), HState.setVar_var, Function.update_of_ne (by omega),
      hb.var _ (by omega)]
    simp [h24]
  have x73 : τ₂.var (t + 60 + 13) = 1 := by
    rw [hD.var _ (by omega), HState.setVar_var, Function.update_of_ne (by omega), w73]
  have xR : (τ₂.arr RES).length = u := by
    rw [hD.arr _ (by omega), HState.setVar_arr, hb.arr _ (by omega) (by omega) (by omega)]
    simp only [HState.setVar_arr]
    rw [hkp.arr _ (by omega)]
    simp [show RES ≠ a by omega, hR]
  refine (readLabels_wp (r := t + 60) (nv := t + 38) (bv := t + 24) (P := a + 4)
    (G := a + 14) (RES := RES) (u := u) (B := B) (N := gadgetSize u (u ^ 2 + 1))
    (lab := permTab (tapeLabel w W (gadget (u ^ 2 + 1) Y)))
    (fun y hy => by
      have : y * B + B ≤ u * B := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hy
      omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [hD.used, HState.used_setVar, hb.used]; simp [hus]; omega)
    (by simp [hD.live, hb.live, hlv, l14]) x38 x24 x73 hD.perm xR).mono
    fun c₃ τ₃ ⟨hc₃, hRES', hkp₃, _, _⟩ => ?_
  refine ⟨by omega, ?_, ?_, ?_⟩
  · simp [show RES ≠ a by omega, show RES ≠ a + 1 by omega, show RES ≠ a + 2 by omega,
      show RES ≠ a + 3 by omega, show RES ≠ a + 4 by omega, hRES', hBS]
  · simp [hkp₃.tape, hD.tape]
  · simp [hkp₃.head, hD.head]

/-- Unfold the pieces of `gadgetCall` in a hypothesis. -/
local macro "unfold_call" " at " h:ident : tactic =>
  `(tactic| simp only [gadgetCall, edges, origRound, pairRound, leaves, leafStep, build,
    Incidence.countPass, Incidence.countRound, Incidence.prefixPass, Incidence.prefixRound,
    copyPass, copyRound, fillPass, fillRound, place, canonize, encode, encHead, headRound,
    encRows, encRound, markRow, markRound, scanRow, Tape.scanRound, back, backRound, decode,
    readRows, readRow, readCells, readRound, readLabels, gather, labelRound, countRank,
    cntRound, cntInner] at $h:ident)

theorem gadgetCall_assigns {W : Program} {t a RES x : ℕ}
    (h : (gadgetCall W t a RES).Assigns x) : t + 22 ≤ x ∧ x ≤ t + 72 := by
  unfold_call at h
  simp only [Stmt.Assigns, false_or, or_false] at h
  omega

theorem gadgetCall_writes {W : Program} {t a RES B : ℕ}
    (h : (gadgetCall W t a RES).Writes B) : B = RES ∨ (a ≤ B ∧ B ≤ a + 14) := by
  unfold_call at h
  simp only [Stmt.Writes, false_or, or_false] at h
  omega

theorem gadgetCall_pushes {W : Program} {t a RES B : ℕ}
    (h : (gadgetCall W t a RES).Pushes B) : B = a ∨ B = a + 3 := by
  unfold_call at h
  simp only [Stmt.Pushes, false_or, or_false, or_self] at h
  omega

theorem gadgetCall_reads {W : Program} {t a RES : ℕ} : ¬ (gadgetCall W t a RES).Reads := by
  intro h
  unfold_call at h
  simp only [Stmt.Reads, or_self] at h

theorem gadgetCall_prints {W : Program} {t a RES : ℕ} : ¬ (gadgetCall W t a RES).Prints := by
  intro h
  unfold_call at h
  simp only [Stmt.Prints, or_self] at h

/-- **Canonizing the gadget of a small coloured structure.** Let `Y` be a coloured structure
on `[u]` with colours below `u² + 1`, given by the arrays `a + 8` and `a + 10`, let `N` be the
order of its gadget, the word length be admissible for `W` on graphs of order `N`,
`N² + N + 9` be a word, `7 N + u + 1` further cells be available and the tape be blank with
the head at `0`. Then `gadgetCall W t a RES` leaves in `RES[x]`, for every original vertex
`x`, the number of original vertices whose label under `tapeLabel w W (gadget (u² + 1) Y)` is
smaller, at a cost of at most
`tapeTime w W (gadget (u² + 1) Y) + regBound W + 21 N² + 89 N + 6 u² + 16 u + 74`. It changes
nothing else but the variables `t + 22, …, t + 72` and the arrays `a, …, a + 14`, which are
released; the tape is blank again with the head at `0`. -/
theorem gadgetCall_wp (hW : WiebkingSpec A j W κW F) {t a RES u N : ℕ} {Y : Coloured u}
    (hY : Y.Bounded (u ^ 2 + 1)) (hN : N = gadgetSize u (u ^ 2 + 1))
    (hwW : κW * Scales.b N ≤ w) (hw : N * N + N + 9 < 2 ^ w)
    (hRES : RES < a ∨ a + 14 < RES) {σ : HState} (hcap : σ.used + 7 * N + u + 1 < 2 ^ w)
    (hl : ∀ B ∈ [a, a + 1, a + 2, a + 3, a + 4, a + 6, a + 14], B ∉ σ.live)
    (h38 : σ.var (t + 38) = u) (h39 : σ.var (t + 39) = u * u) (h73 : σ.var (t + 73) = 1)
    (h74 : σ.var (t + 74) = 0) (hVR : σ.arr (a + 8) = tab u (vcN Y))
    (hPR : σ.arr (a + 10) = tab (u * u) (pcTab Y)) (hM : σ.arr (a + 6) = [])
    (hT : σ.tape = fun _ => false) (hh : σ.head = 0) (hR : (σ.arr RES).length = u) :
    WP w (gadgetCall W t a RES) (fun c σ' =>
      c ≤ tapeTime w W (gadget (u ^ 2 + 1) Y) + Program.regBound W + 21 * N * N + 89 * N +
        6 * u * u + 16 * u + 74 ∧
      σ'.arr RES = tab u (lessCount (fun y => permTab (tapeLabel w W (gadget (u ^ 2 + 1) Y))
        (y * blockSize (u ^ 2 + 1))) u) ∧
      Keeps (fun x => t + 22 ≤ x ∧ x ≤ t + 72) (fun B => B = RES ∨ (a ≤ B ∧ B ≤ a + 14)) σ σ' ∧
      σ'.live = σ.live ∧ σ'.used = σ.used) σ := by
  refine (((gadgetCall_core hW hY hN hwW hw hRES hcap hl h38 h39 h73 h74 hVR hPR hM hT hh
    hR).frame').used_frame fun B hB hp => ?_).mono
    fun c σ' ⟨⟨⟨hc, hres, ht, hhd⟩, hf⟩, hu⟩ => ?_
  · rcases gadgetCall_pushes hp with rfl | rfl
    · exact hl B (by simp) hB
    · exact hl (a + 3) (by simp) hB
  · exact ⟨hc, hres, ⟨fun x hx => hf.var x fun h => hx (gadgetCall_assigns h),
      fun B hB => hf.arr B fun h => hB (gadgetCall_writes h), hf.inp gadgetCall_reads,
      hf.out gadgetCall_prints, by rw [ht, hT], by rw [hhd, hh]⟩, hf.live, hu⟩

end GraphLinear.Routines.Local
