import GraphLinear.KernelMachine.FPass
import GraphLinear.KernelMachine.WordsLink

/-!
# The kernel procedure on the machine: the pass over the arcs of the stage `words`

`arcPass` reads, for every arc `j`, its tail, head and opposite arc, the rank of its word and
of the word of the opposite arc, and for a loop the first internal vertices of both arcs; it
writes the rank of the stored word `svOf`, the flag `f24Of` and the flag `f25Of` of the arc
(`arcPass_wp`, at most `24 N + 3` operations for `N` arcs, variables `t, …, t + 12`).
-/

namespace GraphLinear.KernelMachine

open Structured Routines

variable {w : ℕ}

/-- The body of the pass over the arcs, for the arc in the variable `t`. -/
def arcBody (t one T H O R1 OFF E S F24 F25 : ℕ) : Stmt :=
  .seq (.load (t + 2) T t) <| .seq (.load (t + 3) H t) <| .seq (.alu .eq (t + 4) (t + 2) (t + 3)) <|
  .seq (.load (t + 5) R1 t) <| .seq (.load (t + 6) O t) <| .seq (.load (t + 7) R1 (t + 6)) <|
  .ite (t + 4)
    (.seq (.alu .lt (t + 8) (t + 7) (t + 5)) <|
      .seq (.ite (t + 8) (.store S t (t + 7)) (.store S t (t + 5))) <|
      .seq (.alu .sub (t + 9) one (t + 8)) <| .seq (.store F24 t (t + 9)) <|
      .seq (.load (t + 10) OFF t) <| .seq (.load (t + 10) E (t + 10)) <|
      .seq (.load (t + 11) OFF (t + 6)) <| .seq (.load (t + 11) E (t + 11)) <|
      .seq (.alu .lt (t + 12) (t + 10) (t + 11)) (.store F25 t (t + 12)))
    (.seq (.store S t (t + 5)) <| .seq (.store F24 t one) (.store F25 t one))

/-- **The pass over the arcs** of the stage `words` (`N` arcs in the variable `nv`). -/
def arcPass (t nv one T H O R1 OFF E S F24 F25 : ℕ) : Stmt :=
  forLoop t nv (t + 1) one (arcBody t one T H O R1 OFF E S F24 F25)

/-- A table updated at the next index. -/
theorem tab_step {N k : ℕ} (g d : ℕ → ℕ) (v : ℕ) (hv : v = g k) :
    (tab N fun i => if i < k then g i else d i).set k v =
      tab N fun i => if i < k + 1 then g i else d i := by
  rw [set_tab, hv, FPass.update_tab_step]

/-- One round of the pass over the arcs. -/
theorem arcBody_wp {t one T H O R1 OFF E S F24 F25 N k : ℕ} {tl hd op r off : ℕ → ℕ}
    {EL : List ℕ} {ρ : HState} (hi : ρ.var t = k) (hk : k < N) (h1 : ρ.var one = 1)
    (hT : ρ.arr T = tab N tl) (hH : ρ.arr H = tab N hd) (hO : ρ.arr O = tab N op)
    (hR : ρ.arr R1 = tab N r) (hOFF : ρ.arr OFF = tab (N + 1) off) (hE : ρ.arr E = EL)
    (hopk : op k < N) (hoff : tl k = hd k → off k < EL.length ∧ off (op k) < EL.length)
    (hS : (ρ.arr S).length = N) (h24 : (ρ.arr F24).length = N) (h25 : (ρ.arr F25).length = N)
    (hND : [F25, F24, S, T, H, O, R1, OFF, E].Nodup) (hw : 1 < 2 ^ w)
    (hone : one < t ∨ t + 12 < one) :
    WP w (arcBody t one T H O R1 OFF E S F24 F25) (fun c ρ' => c ≤ 21 ∧
      ρ'.arr S = (ρ.arr S).set k (svOf tl hd op r k) ∧
      ρ'.arr F24 = (ρ.arr F24).set k (f24Of tl hd op r k) ∧
      ρ'.arr F25 = (ρ.arr F25).set k (f25Of tl hd op (fun j => EL[off j]?.getD 0) k) ∧
      ρ'.arr T = ρ.arr T ∧ ρ'.arr H = ρ.arr H ∧ ρ'.arr O = ρ.arr O ∧ ρ'.arr R1 = ρ.arr R1 ∧
      ρ'.arr OFF = ρ.arr OFF ∧ ρ'.arr E = ρ.arr E) ρ := by
  have g1 := getD_tab tl hk
  have g2 := getD_tab hd hk
  have g3 := getD_tab op hk
  have g4 := getD_tab r hk
  have g5 := getD_tab r hopk
  have g6 := getD_tab off (show k < N + 1 by omega)
  have g7 := getD_tab off (show op k < N + 1 by omega)
  have n2 : one ≠ t + 2 := by omega
  have n3 : one ≠ t + 3 := by omega
  have n4 : one ≠ t + 4 := by omega
  have n5 : one ≠ t + 5 := by omega
  have n6 : one ≠ t + 6 := by omega
  have n7 : one ≠ t + 7 := by omega
  have n8 : one ≠ t + 8 := by omega
  have n9 : one ≠ t + 9 := by omega
  have n10 : one ≠ t + 10 := by omega
  have n11 : one ≠ t + 11 := by omega
  have n12 : one ≠ t + 12 := by omega
  have hw' : 0 < 2 ^ w := Nat.two_pow_pos w
  have hite : ∀ (c : Prop) [Decidable c], (if c then 1 else 0) < 2 ^ w := fun c _ => by
    split <;> omega
  have hk' : k ≤ N := hk.le
  have hopk' : op k ≤ N := hopk.le
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hND
  obtain ⟨⟨vS, v24, vT, vH, vO, vR, vF, vE⟩, ⟨uS, uT, uH, uO, uR, uF, uE⟩,
    ⟨sT, sH, sO, sR, sF, sE⟩, -⟩ := hND
  have syms := And.intro (Ne.symm vS) <| And.intro (Ne.symm v24) <| And.intro (Ne.symm vT) <|
    And.intro (Ne.symm vH) <| And.intro (Ne.symm vO) <| And.intro (Ne.symm vR) <|
    And.intro (Ne.symm vF) <| And.intro (Ne.symm vE) <| And.intro (Ne.symm uS) <|
    And.intro (Ne.symm uT) <| And.intro (Ne.symm uH) <| And.intro (Ne.symm uO) <|
    And.intro (Ne.symm uR) <| And.intro (Ne.symm uF) <| And.intro (Ne.symm uE) <|
    And.intro (Ne.symm sT) <| And.intro (Ne.symm sH) <| And.intro (Ne.symm sO) <|
    And.intro (Ne.symm sR) <| And.intro (Ne.symm sF) (Ne.symm sE)
  simp only [ne_eq] at syms
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19,
    y20, y21⟩ := syms
  by_cases hlp : tl k = hd k
  · obtain ⟨ho1, ho2⟩ := hoff hlp
    by_cases hlt : r (op k) < r k
    · wp_simp [arcBody, hi, hT, hH, hO, hR, hOFF, hE, g1, g2, g3, g4, g5, g6, g7, hlp, hlt, hw, hw',
        h1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, y1, y2, y3, y4, y5, y6, y7, y8,
        y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, sT, sH, sO, sR, sF, sE,
          uT, uH, uO, uR, uF, uE, uS, vT, vH, vO, vR,
        vF, vE, vS, v24, length_tab, hk, hopk, ho1, ho2, hS, h24, h25, hite, hk', hopk']
      refine ⟨Nat.lt_succ_of_lt hk, Nat.lt_succ_of_lt hopk, by norm_num, ?_⟩
      simp [svOf, f24Of, f25Of, hlp, hlt]
    · wp_simp [arcBody, hi, hT, hH, hO, hR, hOFF, hE, g1, g2, g3, g4, g5, g6, g7, hlp, hlt, hw, hw',
        h1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, y1, y2, y3, y4, y5, y6, y7, y8,
        y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, sT, sH, sO, sR, sF, sE,
          uT, uH, uO, uR, uF, uE, uS, vT, vH, vO, vR,
        vF, vE, vS, v24, length_tab, hk, hopk, ho1, ho2, hS, h24, h25, hite, hk', hopk']
      refine ⟨Nat.lt_succ_of_lt hk, Nat.lt_succ_of_lt hopk, by norm_num, ?_⟩
      simp [svOf, f24Of, f25Of, hlp, hlt]
  · wp_simp [arcBody, hi, hT, hH, hO, hR, g1, g2, g3, g4, g5, hlp, hw, hw',
      h1, n2, n3, n4, n5, n6, n7, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14,
      y15, y16, y17, y18, y19, y20, y21, sT, sH, sO, sR, sF, sE, uT, uH, uO, uR, uF, uE, uS, vT,
        vH, vO, vR,
      vF, vE, vS, v24, length_tab, hk, hopk, hS, h24, h25, hite, hk', hopk']
    refine ⟨by norm_num, ?_⟩
    simp [svOf, f24Of, f25Of, hlp]

/-- **The pass over the arcs**: for `N` arcs, the ranks of the stored words `svOf`, the flags
`f24Of` and the flags `f25Of` (with the first internal vertices read at the offsets `off`), in
at most `24 N + 3` operations. -/
theorem arcPass_wp {t nv one T H O R1 OFF E S F24 F25 N : ℕ} {tl hd op r off : ℕ → ℕ}
    {EL : List ℕ} {σ : HState} (hn : σ.var nv = N) (h1 : σ.var one = 1)
    (hT : σ.arr T = tab N tl) (hH : σ.arr H = tab N hd) (hO : σ.arr O = tab N op)
    (hR : σ.arr R1 = tab N r) (hOFF : σ.arr OFF = tab (N + 1) off) (hE : σ.arr E = EL)
    (hop : ∀ j < N, op j < N)
    (hoff : ∀ j < N, tl j = hd j → off j < EL.length ∧ off (op j) < EL.length)
    (hS : (σ.arr S).length = N) (h24 : (σ.arr F24).length = N) (h25 : (σ.arr F25).length = N)
    (hND : [F25, F24, S, T, H, O, R1, OFF, E].Nodup) (hw : N + 1 < 2 ^ w)
    (hnv : nv < t ∨ t + 12 < nv) (hone : one < t ∨ t + 12 < one) :
    WP w (arcPass t nv one T H O R1 OFF E S F24 F25) (fun c τ => c ≤ 24 * N + 3 ∧
      τ.arr S = tab N (svOf tl hd op r) ∧ τ.arr F24 = tab N (f24Of tl hd op r) ∧
      τ.arr F25 = tab N (f25Of tl hd op fun j => EL[off j]?.getD 0) ∧
      Keeps (win t 0 13) (fun B => B = S ∨ B = F24 ∨ B = F25) σ τ ∧ τ.live = σ.live ∧
      τ.used = σ.used) σ := by
  refine (((?_ : WP w (arcPass t nv one T H O R1 OFF E S F24 F25) (fun c τ => c ≤ 24 * N + 3 ∧
    τ.arr S = tab N (svOf tl hd op r) ∧ τ.arr F24 = tab N (f24Of tl hd op r) ∧
    τ.arr F25 = tab N (f25Of tl hd op fun j => EL[off j]?.getD 0)) σ).frame').used_frame
    fun B _ => by simp [arcPass, arcBody, forLoop, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, h₁, h₂, h₃⟩, hf⟩, hu⟩ => ⟨hc, h₁, h₂, h₃, hf.keeps (fun x h => by
        simp [arcPass, arcBody, forLoop, Stmt.Assigns] at h
        simp only [win]; omega)
      (fun B h => by
        simp only [arcPass, arcBody, forLoop, Stmt.Writes, false_or, or_false] at h
        tauto)
      (by simp [arcPass, arcBody, forLoop, Stmt.Reads])
      (by simp [arcPass, arcBody, forLoop, Stmt.Prints])
      (by simp [arcPass, arcBody, forLoop, Stmt.Moves]), hf.live, hu⟩
  have hw1 : 1 < 2 ^ w := by omega
  refine forLoop_wp_const N (fun k ρ => ρ.arr T = tab N tl ∧ ρ.arr H = tab N hd ∧
      ρ.arr O = tab N op ∧ ρ.arr R1 = tab N r ∧ ρ.arr OFF = tab (N + 1) off ∧ ρ.arr E = EL ∧
      ρ.arr S = tab N (fun i => if i < k then svOf tl hd op r i else (σ.arr S)[i]?.getD 0) ∧
      ρ.arr F24 = tab N (fun i => if i < k then f24Of tl hd op r i
        else (σ.arr F24)[i]?.getD 0) ∧
      ρ.arr F25 = tab N (fun i => if i < k then f25Of tl hd op (fun j => EL[off j]?.getD 0) i
        else (σ.arr F25)[i]?.getD 0)) 21
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [arcBody, Stmt.Assigns]) (by simp [arcBody, Stmt.Assigns]; omega)
    (by simp [arcBody, Stmt.Assigns]; omega) hn h1 hw
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨hT, hH, hO, hR, hOFF, hE, ?_, ?_, ?_⟩ (fun k ρ hk hP hi _ hone' => ?_)
    (fun c ρ hc hP _ _ _ _ => ⟨by omega, ?_, ?_, ?_⟩)
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab hS
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab h24
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab h25
  · obtain ⟨pT, pH, pO, pR, pOFF, pE, pS, p24, p25⟩ := hP
    refine (arcBody_wp hi hk hone' pT pH pO pR pOFF pE (hop k hk) (hoff k hk)
      (by rw [pS, length_tab]) (by rw [p24, length_tab]) (by rw [p25, length_tab]) hND hw1
      hone).mono fun c ρ' ⟨hc, eS, e24, e25, eT, eH, eO, eR, eOFF, eE⟩ => ⟨hc, ?_⟩
    rw [eT, eH, eO, eR, eOFF, eE, eS, e24, e25, pS, p24, p25]
    exact ⟨pT, pH, pO, pR, pOFF, pE, tab_step _ _ _ rfl, tab_step _ _ _ rfl,
      tab_step _ _ _ rfl⟩
  · rw [hP.2.2.2.2.2.2.1]
    exact tab_congr fun i hi => by simp [hi]
  · rw [hP.2.2.2.2.2.2.2.1]
    exact tab_congr fun i hi => by simp [hi]
  · rw [hP.2.2.2.2.2.2.2.2]
    exact tab_congr fun i hi => by simp [hi]

end GraphLinear.KernelMachine
