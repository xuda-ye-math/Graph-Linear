import GraphLinear.BlocksMachine.BlockFind
import GraphLinear.BlocksMachine.BlockDecide

/-!
# The scan over the buckets of a block change

The scan runs over the sorted pair indices bucket by bucket. Its invariant `SI` at a separating
position `j`: the output so far lists the ones of the block change whose (row, cell) is the key
of a pair before `j` (`Got`), the stamps are at most `j`, and the frame of the scan holds. One
bucket advances `j` to the end `j₁` of its run in at most `60 (j₁ - j)` operations with its
test (`bucket_wp`); the whole scan writes a pair form of `blockMat b M q` in at most
`60 N + 4` operations (`scan_wp`).
-/

namespace GraphLinear.BlocksMachine.BlockRun

open Finset Blocks Structured Routines Machine

variable {w v e D nO S' D' u : ℕ} {q : Fin u → ℕ} {P : List (ℕ × ℕ)} {O CL : List ℕ}
  {en : ℕ → ℕ} {σ : HState}

/-- The invariant of the scan at the separating position `j` with the output `W`. -/
structure SI (b : Bool) (v e nO S' D' : ℕ) (M : Mat u) (q : Fin u → ℕ) (P : List (ℕ × ℕ))
    (O : List ℕ) (σ : HState) (j : ℕ) (W : List (ℕ × ℕ)) (ρ : HState) : Prop where
  pos : ρ.var (v + 80) = j
  jN : j ≤ P.length
  bd : Bd O (ckey q P) j
  flag : ρ.var (v + 81) = if j < P.length then 1 else 0
  got : Got b M q P O j W
  out : Out nO S' D' W ρ
  st : ∃ st : ℕ → ℕ, ρ.arr (e + 11) = tab u st ∧ ∀ z, st z ≤ j
  fr : Fr (SW v nO) (SB e S' D') σ ρ

/-- The output so far has at most `N` pairs. -/
theorem Got.length_le {b : Bool} {M : Mat u} {j : ℕ} {W : List (ℕ × ℕ)} (hP : PairsOf M P)
    (h : Got b M q P O j W) : W.length ≤ P.length := by
  rw [hP.length_eq]
  exact (length_le_onesOn _ h.1 fun p hp => ((h.2 p).1 hp).1).trans (onesOn_blockMat_le b M q)

/-- **One bucket.** -/
theorem bucket_wp {b : Bool} {M : Mat u} {ρ : HState} {j₀ : ℕ} {W : List (ℕ × ℕ)}
    (hC : Ctx v e D q P O CL en σ) (hL : Lay v e D nO S' D') (hq : ∀ x, q x < u)
    (hP : PairsOf M P) (hcl : CL.length = u) (hNS : P.length ≤ (σ.arr S').length)
    (hND : P.length ≤ (σ.arr D').length) (hw : 3 * P.length + 2 * u + 1 < 2 ^ w)
    (hI : SI b v e nO S' D' M q P O σ j₀ W ρ) (hj : j₀ < P.length) :
    WP w (bucket b v e D nO S' D') (fun c ρ' => ∃ j₁ W', j₀ < j₁ ∧ c + 1 ≤ 60 * (j₁ - j₀) ∧
      SI b v e nO S' D' M q P O σ j₁ W' ρ') ρ := by
  have hC' := hC.of_fr hL hI.fr
  have hn : ∀ i, 40 ≤ i → i < 200 → v + i ≠ nO := fun i h1 h2 e =>
    hL.n (by rw [← e]; simp only [win]; omega)
  have hjO : j₀ < O.length := by rw [hC.oLen]; exact hj
  have hi₀ : O[j₀] < P.length := lt_of_mem_O hC hjO
  have hWl := hI.got.length_le hP
  obtain ⟨st, hst, hstj⟩ := hI.st
  unfold bucket
  wp_simp [hI.pos, hC'.one, hC'.o, getD_eq hjO, hC'.ks, hC'.kq, getD_tab _ hi₀, length_tab]
  refine ⟨by omega, hjO, hi₀, hi₀, ?_⟩
  set ρ₁ := (((ρ.setVar (v + 83) (j₀ + 1)).setVar (v + 84) O[j₀]).setVar (v + 85)
    (rowK P O[j₀])).setVar (v + 86) (colK q P O[j₀]) with hρ₁
  have hf₁ : Fr (SW v nO) (SB e S' D') σ ρ₁ :=
    fr_setVar (fr_setVar (fr_setVar (fr_setVar hI.fr (by simp only [win]; omega) _)
      (by simp only [win]; omega) _) (by simp only [win]; omega) _) (by simp only [win]; omega) _
  refine (runEnd_wp (w := w) hC hL hf₁ hq hP (by simp [hρ₁, hI.pos]) hj
    (by simp [hρ₁, getD_eq hjO]) (by simp [hρ₁, getD_eq hjO]) (by omega)).mono
    fun c₁ ρ₂ ⟨j₁, h01, h1N, hc₁, hp₂, hrun, hend, hf₂, hv₂, ha₂⟩ => ?_
  have hC₂ := hC.of_fr hL hf₂
  have hv₂' : ∀ y, ¬ win v 83 93 y → ρ₂.var y = ρ.var y := fun y hy => by
    rw [hv₂ y (by simp only [win] at hy ⊢; omega)]
    simp only [win] at hy
    simp only [hρ₁, HState.setVar_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  have hJ₂ : ρ₂.var (v + 80) = j₀ := by rw [hv₂' _ (by simp only [win]; omega), hI.pos]
  have hm₂ : ρ₂.var (v + 83) = j₀ + 1 := by rw [hv₂ _ (by simp only [win]; omega)]; simp [hρ₁]
  have hx₂ : ρ₂.var (v + 85) = rowK P O[j₀] := by
    rw [hv₂ _ (by simp only [win]; omega)]; simp [hρ₁]
  have ha₂' : ρ₂.var (v + 86) = colK q P O[j₀] := by
    rw [hv₂ _ (by simp only [win]; omega)]; simp [hρ₁]
  have hal : colK q P O[j₀] < u := colK_lt hq hP hi₀
  have hxl : rowK P O[j₀] < u := rowK_lt hP hi₀
  have hlen : j₁ ≤ O.length := by rw [hC.oLen]; exact h1N
  have hend' : j₁ = O.length ∨ ckey q P (O[j₁]?.getD 0) ≠ ckey q P (O[j₀]?.getD 0) := by
    rw [hC.oLen]; exact hend
  have hmem := mem_run hC.oMono hI.bd h01 hlen hrun hend' hC.oMem
  have hBk : ∀ i, i ∈ bkt O j₀ (j₁ - j₀) ↔ i < P.length ∧
      rowK P i = (⟨rowK P O[j₀], hxl⟩ : Fin u) ∧ colK q P i = colK q P O[j₀] := fun i => by
    rw [bkt, hmem i, getD_eq hjO]
    constructor
    · rintro ⟨hi, e⟩
      exact ⟨hi, (ckey_eq_iff (colK_lt hq hP hi) hal).1 e⟩
    · rintro ⟨hi, e⟩
      exact ⟨hi, (ckey_eq_iff (colK_lt hq hP hi) hal).2 e⟩
  have hnd : (bkt O j₀ (j₁ - j₀)).Nodup :=
    hC.oNodup.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  have hstep : ∀ Wb, BOut b M q (rowK P O[j₀]) (colK q P O[j₀]) Wb →
      Got b M q P O j₁ (W ++ Wb) := fun Wb hB =>
    Got.step hq hP hC.oMem hI.bd h01 hlen hrun hI.got
      (by simpa [getD_eq hjO] using hB)
  have hst₂ : ρ₂.arr (e + 11) = tab u st := by rw [ha₂]; simp [hρ₁, hst]
  have ho₂ : Out nO S' D' W ρ₂ :=
    ⟨by rw [hv₂ _ (fun h => hL.n (by simp only [win] at h ⊢; omega))]; simp [hρ₁,
      (hn 83 (by omega) (by omega)).symm, (hn 84 (by omega) (by omega)).symm,
      (hn 85 (by omega) (by omega)).symm, (hn 86 (by omega) (by omega)).symm, hI.out.n],
      by rw [ha₂]; simpa [hρ₁] using hI.out.s, by rw [ha₂]; simpa [hρ₁] using hI.out.d⟩
  wp_simp [hp₂, hJ₂, hC₂.cs, length_tab, getD_tab _ hal, ha₂']
  refine ⟨by omega, hal, ?_⟩
  set ρ₃ := (ρ₂.setVar (v + 93) (j₁ - j₀)).setVar (v + 94) (cellL q (colK q P O[j₀])).length
    with hρ₃
  have hf₃ : Fr (SW v nO) (SB e S' D') σ ρ₃ :=
    fr_setVar (fr_setVar hf₂ (by simp only [win]; omega) _) (by simp only [win]; omega) _
  refine (decide_wp (b := b) (M := M) (w := w) (st := st) (xF := ⟨rowK P O[j₀], hxl⟩) hC hL hf₃
    hP hal
    (by simp [hρ₃, hJ₂]) (by simp [hρ₃, hm₂]) (by simp [hρ₃, hx₂]) (by simp [hρ₃, ha₂'])
    (by simp [hρ₃]) (by simp [hρ₃]) (by omega) (by omega) hBk hnd
    ((ho₂.setVar (hn 93 (by omega) (by omega)) _).setVar (hn 94 (by omega) (by omega)) _)
    (fun Wb hB => ?_) (by simp [hρ₃, hst₂]) (fun z => by have := hstj z; omega)
    (by omega) hcl).mono fun c₃ ρ₄ ⟨Wb, st', hc₃, hB, ho₄, hst₄, hst'j, hf₄, hv₄⟩ => ?_
  · have h := (hstep Wb hB).length_le hP
    omega
  have hJ₄ : ρ₄.var (v + 80) = j₀ := by
    rw [hv₄ _ (by simp only [win]; omega) (hn 80 (by omega) (by omega))]; simp [hρ₃, hJ₂]
  have hk₄ : ρ₄.var (v + 93) = j₁ - j₀ := by
    rw [hv₄ _ (by simp only [win]; omega) (hn 93 (by omega) (by omega))]; simp [hρ₃]
  have hN₄ : ρ₄.var (v + 48) = P.length := (hC.of_fr hL hf₄).n
  wp_simp [hJ₄, hk₄, hN₄]
  refine ⟨by omega, by split_ifs <;> omega, j₁, W ++ Wb, h01, by omega, ⟨by simp; omega, h1N,
    Bd.next hC.oMono hI.bd h01 hlen hrun hend', by simp; split_ifs <;> omega, hstep Wb hB,
    (ho₄.setVar (hn 80 (by omega) (by omega)) _).setVar (hn 81 (by omega) (by omega)) _,
    ⟨st', by simpa using hst₄, fun z => by have := hst'j z; omega⟩,
    fr_setVar (fr_setVar hf₄ (by simp only [win]; omega) _) (by simp only [win]; omega) _⟩⟩

/-- **The scan**: a pair form of `blockMat b M q` in `S'`, `D'`, its count in `nO`. -/
theorem scan_wp {b : Bool} {M : Mat u}
    (hC : Ctx v e D q P O CL en σ) (hL : Lay v e D nO S' D') (hq : ∀ x, q x < u)
    (hP : PairsOf M P) (hcl : CL.length = u) (hNS : P.length ≤ (σ.arr S').length)
    (hND : P.length ≤ (σ.arr D').length) (hw : 3 * P.length + 2 * u + 1 < 2 ^ w)
    (hst : σ.arr (e + 11) = tab u fun _ => 0) :
    WP w (scan b v e D nO S' D') (fun c ρ' => c ≤ 60 * P.length + 4 ∧
      ∃ W, PairsOf (blockMat b M q) W ∧ Out nO S' D' W ρ' ∧
        Fr (SW v nO) (SB e S' D') σ ρ') σ := by
  have hn : ∀ i, 40 ≤ i → i < 200 → v + i ≠ nO := fun i h1 h2 e =>
    hL.n (by rw [← e]; simp only [win]; omega)
  unfold scan
  wp_simp [(hn 80 (by omega) (by omega)).symm, (hn 48 (by omega) (by omega)).symm, hC.n,
    hn 48 (by omega) (by omega), hn 80 (by omega) (by omega)]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop (fun k ρ => ∃ j W, SI b v e nO S' D' M q P O σ j W ρ ∧ k ≤ 60 * j)
    (fun ρ => P.length - ρ.var (v + 80)) ?_ ?_ ?_
  · rintro k ρ ⟨j, W, hI, hk⟩ hne
    have hj : j < P.length := by
      by_contra h
      rw [hI.flag, ite_eq_right h] at hne
      exact hne rfl
    refine (bucket_wp hC hL hq hP hcl hNS hND hw hI hj).mono
      fun c ρ' ⟨j₁, W', h01, hc, hI'⟩ => ⟨⟨j₁, W', hI', by omega⟩, ?_⟩
    rw [hI'.pos, hI.pos]
    have := hI'.jN
    omega
  · rintro k ρ ⟨j, W, hI, hk⟩ hz
    have hjN : j = P.length := by
      by_contra h
      rw [hI.flag, ite_eq_left (by have := hI.jN; omega)] at hz
      exact one_ne_zero hz
    subst hjN
    exact ⟨by omega, W, hI.got.pairsOf hP hC.oMem hC.oLen, hI.out, hI.fr⟩
  · refine ⟨0, [], ⟨by simp, by omega, bd_zero, by simp, got_zero b O,
      ⟨by simp [(hn 80 (by omega) (by omega)).symm, (hn 81 (by omega) (by omega)).symm], by simp,
        by simp⟩, ⟨fun _ => 0, by simpa using hst, fun _ => le_rfl⟩, ?_⟩, le_rfl⟩
    exact fr_setVar (fr_setVar (Fr.setVar σ (Or.inl rfl) 0)
      (by simp only [win]; omega) _) (by simp only [win]; omega) _

end GraphLinear.BlocksMachine.BlockRun
