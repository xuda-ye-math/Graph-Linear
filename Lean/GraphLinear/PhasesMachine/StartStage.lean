import GraphLinear.PhasesMachine.Code
import GraphLinear.PhasesMachine.Compact
import GraphLinear.BlocksMachine.ThinStage

/-!
# The start of the phases on the machine

`startStage_wp`: three counting rounds on the compact `J` (`COL → T1 → T2 → COLP`, the colours
`P` of components def::phases, step 1) and `Thin` with the colours `P` give the rows of the
compact first matrix `A = Thin(J, P)` and the compact colours `P⁺⁺` of the first state; the
number of ones of `A` is copied into `h`. At most `3 · 600 (u + h + 1) + 2200 (u + h + 1) + 1`
operations.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured BlocksMachine Phases

/-- **The start of the phases** (written): the rows of the compact first matrix
`compressMat (startMat J V c₀) V` into `OFFA = d + 104`, `ADJA = d + 105`, the compact colours of
the first state into `COL = d + 102`, its number of ones into `h = v + 1001`, in at most
`4100 (u + h + 1)` operations. -/
theorem startStage_wp {BP : BlocksMachine.Procs} (hB : BlocksMachine.Contracts BP)
    {w v d n : ℕ} {J : Graph n} {V : Finset (Fin n)} {c₀ : Fin n → ℕ} {σ : HState}
    (hu : σ.var (v + 1000) = #V) (hh : σ.var (v + 1001) = onesOn (matJ J V) univ)
    (h1 : σ.var (v + 204) = 1) (hrows : RowsAt (matJ J V) (d + 114) (d + 115) σ)
    (hcol : ColAt (colJ V c₀) (d + 102) σ) (hlt : ∀ x, colJ V c₀ x < #V)
    (hl : ∀ i ∈ [102, 116, 117, 118], #V ≤ (σ.arr (d + i)).length)
    (hl1 : #V + 1 ≤ (σ.arr (d + 104)).length)
    (hl2 : 2 * onesOn (matJ J V) univ ≤ (σ.arr (d + 105)).length)
    (hdead : Dead (d + 200) 80 σ)
    (hcap : σ.used + 80 * (#V + onesOn (matJ J V) univ + 1) < 2 ^ w) :
    WP w (startStage BP v d) (fun c τ => c ≤ 4100 * (#V + onesOn (matJ J V) univ + 1) ∧
      RowsAt (compressMat (startMat J V c₀) V rfl) (d + 104) (d + 105) τ ∧
      ColAt (compressCol (start J V c₀).col V rfl) (d + 102) τ ∧
      τ.var (v + 1001) = onesOn (compressMat (startMat J V c₀) V rfl) univ ∧
      Fr (fun x => win v 1001 1200 x)
        (fun B => B = d + 102 ∨ B = d + 104 ∨ B = d + 105 ∨ B = d + 116 ∨ B = d + 117 ∨
          B = d + 118 ∨ d + 200 ≤ B ∧ B < d + 280) σ τ) σ := by
  have l102 := hl 102 (by simp)
  have l116 := hl 116 (by simp)
  have l117 := hl 117 (by simp)
  have l118 := hl 118 (by simp)
  have hh' : σ.var (v + 1000 + 1) = onesOn (matJ J V) univ := hh
  have hd64 : Dead (d + 216) 64 σ := hdead.mono (by omega) (by omega)
  have hcap64 : σ.used + 64 * (#V + onesOn (matJ J V) univ + 1) < 2 ^ w := by omega
  have hout : ∀ C D E F : ℕ, C < 200 → D < 200 → E < 200 → F < 200 →
      ∀ B ∈ [d + C, d + D, d + E, d + F], B < d + 216 ∨ d + 216 + 64 ≤ B := by
    intro C D E F hC hD hE hF B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    omega
  -- what the rounds keep
  have hkeep : ∀ τ : HState, Fr (win (v + 1000) 40 200) (fun B => B = d + 116 ∨ B = d + 117 ∨
      B = d + 118 ∨ d + 216 ≤ B ∧ B < d + 280) σ τ →
      τ.var (v + 1000) = #V ∧ τ.var (v + 1000 + 1) = onesOn (matJ J V) univ ∧
      τ.var (v + 204) = 1 ∧ RowsAt (matJ J V) (d + 114) (d + 115) τ ∧ τ.used = σ.used ∧
      Dead (d + 216) 64 τ := by
    intro τ F
    refine ⟨(F.var _ (by simp only [win]; omega)).trans hu,
      (F.var _ (by simp only [win]; omega)).trans hh',
      (F.var _ (by simp only [win]; omega)).trans h1,
      hrows.of_eq (F.arr _ (by omega)) (F.arr _ (by omega)), F.used, hd64.of_fr F⟩
  unfold startStage
  -- the first round: `COL → T1`
  rw [wp_seq]
  refine (hB.round w (v + 1000) (d + 216) (d + 114) (d + 115) (d + 102) (d + 117) #V (matJ J V)
    (colJ V c₀) σ hu hh' hrows hcol hlt l117 (by omega) (by omega) (by omega)
    (hout _ _ _ _ (by omega) (by omega) (by omega) (by omega)) hd64 hcap64).mono
    fun k₁ σ₁ ⟨hk₁, hc₁, f₁⟩ => ?_
  have F₁ : Fr (win (v + 1000) 40 200) (fun B => B = d + 116 ∨ B = d + 117 ∨
      B = d + 118 ∨ d + 216 ≤ B ∧ B < d + 280) σ σ₁ :=
    f₁.mono (fun _ h => h) (fun B hB => by omega)
  obtain ⟨a₁, a₂, -, a₄, a₅, a₆⟩ := hkeep σ₁ F₁
  -- the second round: `T1 → T2`
  rw [wp_seq]
  refine (hB.round w (v + 1000) (d + 216) (d + 114) (d + 115) (d + 117) (d + 118) #V (matJ J V)
    _ σ₁ a₁ a₂ a₄ hc₁ (round_lt _ _) (by rw [F₁.len]; exact l118) (by omega) (by omega)
    (by omega) (hout _ _ _ _ (by omega) (by omega) (by omega) (by omega)) a₆
    (by rw [a₅]; exact hcap64)).mono fun k₂ σ₂ ⟨hk₂, hc₂, f₂⟩ => ?_
  have F₂ : Fr (win (v + 1000) 40 200) (fun B => B = d + 116 ∨ B = d + 117 ∨
      B = d + 118 ∨ d + 216 ≤ B ∧ B < d + 280) σ σ₂ :=
    F₁.trans (f₂.mono (fun _ h => h) (fun B hB => by omega))
  obtain ⟨b₁, b₂, -, b₄, b₅, b₆⟩ := hkeep σ₂ F₂
  -- the third round: `T2 → COLP`
  rw [wp_seq]
  refine (hB.round w (v + 1000) (d + 216) (d + 114) (d + 115) (d + 118) (d + 116) #V (matJ J V)
    _ σ₂ b₁ b₂ b₄ hc₂ (round_lt _ _) (by rw [F₂.len]; exact l116) (by omega) (by omega)
    (by omega) (hout _ _ _ _ (by omega) (by omega) (by omega) (by omega)) b₆
    (by rw [b₅]; exact hcap64)).mono fun k₃ σ₃ ⟨hk₃, hc₃, f₃⟩ => ?_
  have F₃ : Fr (win (v + 1000) 40 200) (fun B => B = d + 116 ∨ B = d + 117 ∨
      B = d + 118 ∨ d + 216 ≤ B ∧ B < d + 280) σ σ₃ :=
    F₂.trans (f₃.mono (fun _ h => h) (fun B hB => by omega))
  obtain ⟨g₁, g₂, g₃, g₄, g₅, -⟩ := hkeep σ₃ F₃
  -- `Thin` with the colours `P` of three rounds
  have hc₃' : ColAt (compressCol (prepCol J V c₀ 3) V rfl) (d + 116) σ₃ := by
    rw [← rounds_matJ]; exact hc₃
  have hlt₃ : ∀ x, compressCol (prepCol J V c₀ 3) V rfl x < #V := by
    intro x; rw [← rounds_matJ]; exact roundsOn_lt _ hlt 3 x
  have hpre : StagePre (v + 1000) (d + 200) (d + 114) (d + 115) (d + 116) (d + 104) (d + 105)
      (d + 102) (matJ J V) (compressCol (prepCol J V c₀ 3) V rfl) σ₃ := by
    refine ⟨g₁, g₂, g₄, hc₃', hlt₃, by rw [F₃.len]; exact hl1, by rw [F₃.len]; exact hl2,
      by rw [F₃.len]; exact l102, by simp, ?_, hdead.of_fr F₃⟩
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    omega
  rw [wp_seq]
  refine (thinStage_wp hB (matJ_isSymmOn J V) hpre (by rw [g₅]; exact hcap)).mono
    fun k₄ σ₄ ⟨hk₄, hr₄, hv₄, hcol₄, f₄⟩ => ?_
  have hle := onesOn_thin_le (matJ J V) univ (compressCol (prepCol J V c₀ 3) V rfl)
  rw [thin_matJ] at hr₄ hv₄ hle
  rw [kept_matJ] at hcol₄
  -- `h :=` the ones of the first matrix
  have e204 : σ₄.var (v + 204) = 1 := (f₄.var _ (by simp only [win]; omega)).trans g₃
  have e1003 : σ₄.var (v + 1003) = onesOn (compressMat (startMat J V c₀) V rfl) univ := hv₄
  rw [wp_alu]
  simp only [Machine.AluOp.eval, e204, e1003, Nat.mul_one]
  refine ⟨by omega, by unfold thinCost at hk₄; omega, hr₄.of_eq rfl rfl,
    hcol₄.of_eq rfl, by simp, ?_⟩
  exact ((F₃.mono (fun x hx => by simp only [win] at hx ⊢; omega) (fun B hB => by omega)).trans
    (f₄.mono (fun x hx => by simp only [win] at hx ⊢; omega) (fun B hB => by omega))).trans
    (Fr.setVar _ (x := v + 1001) (by simp only [win]; omega) _)

end GraphLinear.PhasesMachine
