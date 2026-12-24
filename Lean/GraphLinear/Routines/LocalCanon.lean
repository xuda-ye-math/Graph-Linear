import GraphLinear.Routines.LocalCall
import GraphLinear.Routines.LocalCompress

/-!
# The local canonization of a small coloured structure on the word RAM

`localCall W t uv VC PC RES a` computes the canonical labelling of a coloured structure `X` on
`[u]` whose vertex colours and pair colours are arbitrary numbers stored in the arrays `VC`
(`u` cells) and `PC` (`u²` cells, the pair `(x, y)` at the index `x * u + y`), by one call of
the tape program `W` of the Wiebking hypothesis (`model lem::relations`,
`records lem::local_ranks`): it compresses the colours (`compressCols`) and canonizes the
gadget of the compressed structure (`gadgetCall`).

`localCall_wp`: the array `RES` receives the labels `Relations.localCanon C X` for the
canonizer `C = hW.canonizerAt w` of the word length `w` of the run. The relation
`ρ = Relations.localCanon C Y` is the canonical labelling relation of the residual completion
(`Residual.localCanon_isCanonicalRel`). With `N = gadgetOrder u = (u + 3 u²) (4 u² + 9)` the
order of the gadget, the cost is at most
`tapeTime w W (gadget (u² + 1) (compress X)) + regBound W + 21 N² + 100 N + 139`, which is at
most `localCost A j W u = f A j N + regBound W + 21 N² + 100 N + 139` and at most
`18009 (u + 1)⁸ + f A j (27 (u + 1)⁴) + regBound W + 139` (`localCost_le`). The tape is blank
again with the head at `0`, and nothing else changes but the variables `t, …, t + 74` and the
arrays `a, …, a + 14`, which are released.

The word conditions: the word length is admissible for `W` on graphs of order `N`, the number
`N² + N + 9` is a word, and `8 N + 1` further cells are available. On words of
`wordSize κ n` bits with `u ≤ n` the first two hold once `κ ≥ 18` and `κ ≥ 9 κW`
(`localCall_wordSize`).
-/

namespace GraphLinear.Routines.Local

open Machine Structured Relations Tape

variable {w : ℕ}

/-! ### The order of the gadget -/

/-- The order of the gadget of a compressed structure on `[u]`. -/
def gadgetOrder (u : ℕ) : ℕ := gadgetSize u (u ^ 2 + 1)

theorem gadgetOrder_eq (u : ℕ) : gadgetOrder u = (u + 3 * u ^ 2) * (4 * u ^ 2 + 9) := by
  unfold gadgetOrder gadgetSize coreCount blockSize
  ring

theorem gadgetOrder_le (u : ℕ) : gadgetOrder u ≤ 27 * (u + 1) ^ 4 := gadgetSize_le u

theorem le_gadgetOrder (u : ℕ) : 27 * (u * u) + 9 * u ≤ gadgetOrder u := by
  rw [gadgetOrder_eq]
  exact Nat.le.intro (k := 12 * u ^ 4 + 4 * u ^ 3) (by ring)

theorem poly_le_gadgetOrder (u : ℕ) :
    6 * (u * u) * (u * u) + 69 * (u * u) + 73 * u ≤ 11 * gadgetOrder u := by
  rw [gadgetOrder_eq]
  exact Nat.le.intro (k := 126 * u ^ 4 + 44 * u ^ 3 + 228 * u ^ 2 + 26 * u) (by ring)

/-! ### The routine -/

/-- Compress the colours `VC` and `PC` of a coloured structure on `[u]` (`u` in the variable
`uv`), canonize the gadget of the compressed structure with the tape program `W` and store the
canonical labelling in `RES`. -/
def localCall (W : Program) (t uv VC PC RES a : ℕ) : Stmt :=
  compressCols t uv VC PC a <| .seq (.const (t + 73) 1) <|
    .seq (.alu .mul (t + 38) uv (t + 73)) <| .seq (.alu .mul (t + 39) (t + 21) (t + 73)) <|
      .seq (.const (t + 74) 0) (gadgetCall W t a RES)

variable {A j κW : ℕ} {F : ∀ u, Graph u → Graph u} {W : Program}

theorem localCall_core (hW : WiebkingSpec A j W κW F) {t uv VC PC RES a u : ℕ}
    (X : Coloured u) (hwW : κW * Scales.b (gadgetOrder u) ≤ w)
    (hw : gadgetOrder u * gadgetOrder u + gadgetOrder u + 9 < 2 ^ w)
    (huv : uv < t ∨ t + 74 < uv) (hVC : VC < a ∨ a + 14 < VC) (hPC : PC < a ∨ a + 14 < PC)
    (hRES : RES < a ∨ a + 14 < RES) {σ : HState}
    (hcap : σ.used + 8 * gadgetOrder u + 1 < 2 ^ w)
    (hl : ∀ B, a ≤ B → B ≤ a + 14 → B ∉ σ.live) (hM : σ.arr (a + 6) = [])
    (h0 : σ.var uv = u) (hV : σ.arr VC = tab u (vcN X))
    (hP : σ.arr PC = tab (u * u) (pcTab X)) (hR : (σ.arr RES).length = u)
    (hT : σ.tape = fun _ => false) (hh : σ.head = 0) :
    WP w (localCall W t uv VC PC RES a) (fun c σ' =>
      c ≤ tapeTime w W (gadget (u ^ 2 + 1) (compress X)) + Program.regBound W +
        21 * gadgetOrder u * gadgetOrder u + 100 * gadgetOrder u + 139 ∧
      σ'.arr RES = tab u (permTab (localCanon (hW.canonizerAt w) X)) ∧
      Keeps (fun x => t ≤ x ∧ x ≤ t + 74) (fun B => B = RES ∨ (a ≤ B ∧ B ≤ a + 14)) σ σ' ∧
      σ'.live = σ.live) σ := by
  have hge := le_gadgetOrder u
  have hsm := poly_le_gadgetOrder u
  have e6 : 6 * u * u = 6 * (u * u) := by ring
  unfold gadgetOrder at hwW hw hcap hge hsm ⊢
  unfold localCall
  refine compressCols_wp (X := X) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun B h1 h2 => hl B (by omega) (by omega)) h0 hV hP fun τ hC => ?_
  have c0 : τ.var uv = u := by rw [hC.keeps.var _ (by omega), h0]
  wp_simp [c0, hC.uu, show uv ≠ t + 73 by omega]
  refine ⟨by omega, by omega, by omega, ?_⟩
  refine (gadgetCall_wp hW (Y := compress X) (compress_bounded X) rfl hwW hw hRES
    (by simp only [HState.used_setVar, hC.used]; omega)
    (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      simp only [HState.setVar_live, hC.live, List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, by omega, hl B (by omega) (by omega)⟩)
    (by simp) (by simp) (by simp) (by simp) (by simpa using hC.vr) (by simpa using hC.pr)
    (by simp only [HState.setVar_arr]; rw [hC.keeps.arr _ (by omega), hM])
    (by simp only [HState.setVar_tape]; rw [hC.keeps.tape, hT])
    (by simp only [HState.setVar_head]; rw [hC.keeps.head, hh])
    (by simp only [HState.setVar_arr]; rw [hC.keeps.arr _ (by omega), hR])).mono
    fun c τ' ⟨hc, hres, hkp, hlv, _⟩ => ?_
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [← tab_lessCount_label hW X hwW, ← hres]
    simp [show RES ≠ a + 7 by omega, show RES ≠ a + 8 by omega, show RES ≠ a + 9 by omega,
      show RES ≠ a + 10 by omega]
  · have k1 : Keeps (fun x => t ≤ x ∧ x ≤ t + 74) (fun B => B = RES ∨ (a ≤ B ∧ B ≤ a + 14)) σ τ :=
      hC.keeps.mono (fun x (h : t ≤ x ∧ x ≤ t + 21) => ⟨h.1, by omega⟩)
        fun B (h : a + 7 ≤ B ∧ B ≤ a + 13) => Or.inr ⟨by omega, by omega⟩
    have k2 := (((k1.setVar (x := t + 73) ⟨by omega, by omega⟩ 1).setVar (x := t + 38)
      ⟨by omega, by omega⟩ (u * 1)).setVar (x := t + 39) ⟨by omega, by omega⟩
      (u * u * 1)).setVar (x := t + 74) ⟨by omega, by omega⟩ 0
    have k3 := k2.trans (hkp.mono (fun x (h : t + 22 ≤ x ∧ x ≤ t + 72) => ⟨by omega, by omega⟩)
      fun B h => h)
    exact (((k3.free (B := a + 10) (Or.inr ⟨by omega, by omega⟩)).free (B := a + 9)
      (Or.inr ⟨by omega, by omega⟩)).free (B := a + 8) (Or.inr ⟨by omega, by omega⟩)).free
      (B := a + 7) (Or.inr ⟨by omega, by omega⟩)
  · simp only [hlv, HState.setVar_live, hC.live, List.tail_cons]

/-- **The local canonization on the word RAM.** Let the arrays `VC` and `PC` hold the vertex
colours and the pair colours of a coloured structure `X` on `[u]`, with `u` in the variable
`uv`, let `RES` be an array of `u` cells, the arrays `a, …, a + 14` be dead with `a + 6`
empty, and the tape be blank with the head at `0`. If the word length is admissible for `W` on
graphs of the order `N = gadgetOrder u` of the gadget, `N² + N + 9` is a word and `8 N + 1`
further cells are available, then `localCall W t uv VC PC RES a` stores in `RES` the labels of
`Relations.localCanon (hW.canonizerAt w) X`, at a cost of at most
`tapeTime w W (gadget (u² + 1) (compress X)) + regBound W + 21 N² + 100 N + 139`. It changes
nothing else but the variables `t, …, t + 74` and the arrays `a, …, a + 14`; the tape is
blank again with the head at `0`, and the live arrays and the used cells are as before. -/
theorem localCall_wp (hW : WiebkingSpec A j W κW F) {t uv VC PC RES a u : ℕ}
    (X : Coloured u) (hwW : κW * Scales.b (gadgetOrder u) ≤ w)
    (hw : gadgetOrder u * gadgetOrder u + gadgetOrder u + 9 < 2 ^ w)
    (huv : uv < t ∨ t + 74 < uv) (hVC : VC < a ∨ a + 14 < VC) (hPC : PC < a ∨ a + 14 < PC)
    (hRES : RES < a ∨ a + 14 < RES) {σ : HState}
    (hcap : σ.used + 8 * gadgetOrder u + 1 < 2 ^ w)
    (hl : ∀ B, a ≤ B → B ≤ a + 14 → B ∉ σ.live) (hM : σ.arr (a + 6) = [])
    (h0 : σ.var uv = u) (hV : σ.arr VC = tab u (vcN X))
    (hP : σ.arr PC = tab (u * u) (pcTab X)) (hR : (σ.arr RES).length = u)
    (hT : σ.tape = fun _ => false) (hh : σ.head = 0) :
    WP w (localCall W t uv VC PC RES a) (fun c σ' =>
      c ≤ tapeTime w W (gadget (u ^ 2 + 1) (compress X)) + Program.regBound W +
        21 * gadgetOrder u * gadgetOrder u + 100 * gadgetOrder u + 139 ∧
      σ'.arr RES = tab u (permTab (localCanon (hW.canonizerAt w) X)) ∧
      Keeps (fun x => t ≤ x ∧ x ≤ t + 74) (fun B => B = RES ∨ (a ≤ B ∧ B ≤ a + 14)) σ σ' ∧
      σ'.live = σ.live ∧ σ'.used = σ.used) σ := by
  refine ((localCall_core hW X hwW hw huv hVC hPC hRES hcap hl hM h0 hV hP hR hT
    hh).used_frame fun B hB hp => ?_).mono fun c σ' ⟨⟨hc, hres, hk, hlv⟩, hu⟩ =>
      ⟨hc, hres, hk, hlv, hu⟩
  have hp' := compressCols_pushes hp
  simp only [Stmt.Pushes, false_or] at hp'
  rcases gadgetCall_pushes hp' with rfl | rfl
  · exact hl B le_rfl (by omega) hB
  · exact hl (a + 3) (by omega) (by omega) hB

/-! ### The cost and the word length -/

/-- The cost bound of the local canonization of a structure on `[u]`. -/
def localCost (A j : ℕ) (W : Program) (u : ℕ) : ℕ :=
  Scales.f A j (gadgetOrder u) + Program.regBound W + 21 * gadgetOrder u * gadgetOrder u +
    100 * gadgetOrder u + 139

/-- The tape program runs within the bound of the hypothesis, so the cost of `localCall` is at
most `localCost A j W u`. -/
theorem tapeTime_add_le_localCost (hW : WiebkingSpec A j W κW F) {u : ℕ} (X : Coloured u)
    (hwW : κW * Scales.b (gadgetOrder u) ≤ w) :
    tapeTime w W (gadget (u ^ 2 + 1) (compress X)) + Program.regBound W +
      21 * gadgetOrder u * gadgetOrder u + 100 * gadgetOrder u + 139 ≤ localCost A j W u := by
  have h := (hW.writes hwW (gadget (u ^ 2 + 1) (compress X))).2.1
  unfold localCost
  unfold gadgetOrder at h ⊢
  omega

/-- The cost bound in terms of `u`: `18009 (u + 1)⁸ + f A j (27 (u + 1)⁴) + regBound W + 139`. -/
theorem localCost_le (A j : ℕ) (W : Program) (u : ℕ) :
    localCost A j W u ≤
      18009 * (u + 1) ^ 8 + Scales.f A j (27 * (u + 1) ^ 4) + Program.regBound W + 139 := by
  have hN := gadgetOrder_le u
  have hf := Scales.f_mono A j hN
  have h4 : (u + 1) ^ 4 ≤ (u + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : gadgetOrder u * gadgetOrder u ≤ 729 * (u + 1) ^ 8 := by
    calc gadgetOrder u * gadgetOrder u ≤ (27 * (u + 1) ^ 4) * (27 * (u + 1) ^ 4) :=
          Nat.mul_le_mul hN hN
      _ = 729 * (u + 1) ^ 8 := by ring
  have e : 21 * gadgetOrder u * gadgetOrder u = 21 * (gadgetOrder u * gadgetOrder u) := by
    ring
  unfold localCost
  rw [e]
  omega

/-- **The word conditions on the machine.** On words of `wordSize κ n` bits with `u ≤ n`,
the word length is admissible for the tape program on the gadget once `κ ≥ 9 κW`, and
`N² + N + 9` is a word once `κ ≥ 18`. -/
theorem localCall_wordSize {κ n u : ℕ} (hu : u ≤ n) (hκ : 18 ≤ κ) (hκW : 9 * κW ≤ κ) :
    κW * Scales.b (gadgetOrder u) ≤ wordSize κ n ∧
      gadgetOrder u * gadgetOrder u + gadgetOrder u + 9 < 2 ^ wordSize κ n := by
  have hN : gadgetOrder u ≤ 27 * (n + 1) ^ 4 :=
    (gadgetOrder_le u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))
  have h1 : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h32 : 32 ≤ (n + 2) ^ 5 :=
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ (n + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h04 : 1 ≤ (n + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h1024 : 1024 ≤ (n + 2) ^ 10 :=
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  constructor
  · have hb : Scales.b (gadgetOrder u) ≤ 9 * Scales.b n := by
      refine Nat.clog_le_of_le_pow ?_
      calc gadgetOrder u + 2 ≤ 32 * (n + 2) ^ 4 := by omega
        _ ≤ (n + 2) ^ 5 * (n + 2) ^ 4 := Nat.mul_le_mul_right _ h32
        _ = (n + 2) ^ 9 := by ring
        _ ≤ (2 ^ Scales.b n) ^ 9 := Nat.pow_le_pow_left (Scales.add_two_le_two_pow_b n) 9
        _ = 2 ^ (9 * Scales.b n) := by rw [← pow_mul, Nat.mul_comm]
    calc κW * Scales.b (gadgetOrder u) ≤ κW * (9 * Scales.b n) := Nat.mul_le_mul_left _ hb
      _ = 9 * κW * Scales.b n := by ring
      _ ≤ κ * Scales.b n := Nat.mul_le_mul_right _ hκW
  · refine lt_two_pow_wordSize_of_lt_pow ?_
    have h8 : (n + 1) ^ 8 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    have h48 : (n + 2) ^ 4 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h08 : 1 ≤ (n + 2) ^ 8 := Nat.one_le_pow _ _ (by omega)
    have hsq : gadgetOrder u * gadgetOrder u ≤ 729 * (n + 1) ^ 8 := by
      calc gadgetOrder u * gadgetOrder u ≤ (27 * (n + 1) ^ 4) * (27 * (n + 1) ^ 4) :=
            Nat.mul_le_mul hN hN
        _ = 729 * (n + 1) ^ 8 := by ring
    calc gadgetOrder u * gadgetOrder u + gadgetOrder u + 9 < 1024 * (n + 2) ^ 8 := by omega
      _ ≤ (n + 2) ^ 10 * (n + 2) ^ 8 := Nat.mul_le_mul_right _ h1024
      _ = (n + 2) ^ 18 := by ring
      _ ≤ (n + 2) ^ κ := Nat.pow_le_pow_right (by omega) hκ

end GraphLinear.Routines.Local
