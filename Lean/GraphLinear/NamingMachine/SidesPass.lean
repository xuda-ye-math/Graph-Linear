import GraphLinear.NamingMachine.RecordPass
import GraphLinear.Routines.CountingSortRun
import GraphLinear.Dense.Init

/-!
# The sides on the word RAM

`sidesPassImpl` computes the side `deg x mod 2` of every vertex from the offsets of the incidence
lists into `d`, sets the marks `d + 4` to `1` and counts the side `0` into `v + 22`; it tests
`n ≤ 4 min(|V₀|, |V₁|)` into `v + 4`, sets the number of names `v + 6` to `0`, and sorts the
indices stably by side (`sortIdxProg`, `sortIdx_sideTab`), copying the result into `VS = d + 20`.
At most `40 n + 49` operations (`sidesPassImpl_spec`).
-/

namespace GraphLinear.NamingMachine

open Finset Machine Input Structured Routines
open Naming (sideOf sideSet)
open scoped Classical

variable {w n : ℕ}

namespace SidesPass

/-- One vertex `x` in `v + 31`: `d[x] := (off[x + 1] - off[x]) mod 2`, `(d + 4)[x] := 1`, and
`v + 22` counts the vertices of side `0`. -/
def sidesRound (t a v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 33) (v + 31) (t + 4)) <| .seq (.load (v + 34) (a + 3) (v + 33)) <|
  .seq (.load (v + 35) (a + 3) (v + 31)) <| .seq (.alu .sub (v + 34) (v + 34) (v + 35)) <|
  .seq (.alu .mod (v + 34) (v + 34) (v + 30)) <| .seq (.store d (v + 31) (v + 34)) <|
  .seq (.store (d + 4) (v + 31) (t + 4)) <| .seq (.alu .lt (v + 36) (v + 34) (t + 4))
    (.alu .add (v + 22) (v + 22) (v + 36))

/-- The outer test `n ≤ 4 |V₀|` and `n ≤ 4 (n - |V₀|)` into `v + 4`, with `2` in `v + 30`. -/
def outerTest (t v : ℕ) : Stmt :=
  .seq (.alu .add (v + 36) (v + 30) (v + 30)) <| .seq (.alu .sub (v + 33) t (v + 22)) <|
  .seq (.alu .mul (v + 35) (v + 22) (v + 36)) <| .seq (.alu .lt (v + 37) (v + 35) t) <|
  .seq (.alu .mul (v + 35) (v + 33) (v + 36)) <| .seq (.alu .lt (v + 38) (v + 35) t) <|
  .seq (.alu .add (v + 39) (v + 37) (v + 38)) (.alu .lt (v + 4) (v + 39) (t + 4))

/-- One entry of `VS`: `(d + 20)[k] := (d + 32)[k]`. -/
def copyRound (v d : ℕ) : Stmt :=
  .seq (.load (v + 33) (d + 32) (v + 31)) (.store (d + 20) (v + 31) (v + 33))

/-- The outer test in terms of `|V₀|`. -/
theorem outerOK_iff (X : Graph n) :
    Naming.OuterOK X ↔ n ≤ 4 * #(sideSet X 0) ∧ n ≤ 4 * (n - #(sideSet X 0)) := by
  have h := GlueFacts.card_sides X
  unfold Naming.OuterOK
  rcases le_total #(sideSet X 0) #(sideSet X 1) with hle | hle
  · rw [min_eq_left hle]; omega
  · rw [min_eq_right hle]; omega

/-- The table of the sides is the table of its values. -/
theorem sideTab_eq_tab (X : Graph n) : sideTab X = tab n fun i => (sideTab X).getD i 0 :=
  tab_congr fun i hi => by rw [sideTab_getD X hi]; simp [hi]

theorem tab_one (n : ℕ) : tab n (fun _ => 1) = List.replicate n 1 := by simp [tab]

/-- The count of the indices of key `0` below `k + 1`. -/
theorem count_succ (f : ℕ → ℕ) (k : ℕ) :
    ((List.range (k + 1)).filter (fun i => f i = 0)).length =
      ((List.range k).filter (fun i => f i = 0)).length + if f k = 0 then 1 else 0 := by
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : f k = 0 <;> simp [h]

/-- **The copy of the sorted indices into `VS`** in at most `5 n + 3` operations. -/
theorem copy_wp {t v d : ℕ} {X : Graph n} {τ : HState} {Q : ℕ → HState → Prop}
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (ht : τ.var t = n) (h1 : τ.var (t + 4) = 1)
    (h32 : τ.arr (d + 32) = sideOrder X) (h20 : (τ.arr (d + 20)).length = n)
    (hw : n + 1 < 2 ^ w)
    (hQ : ∀ c τ', c ≤ n * (2 + 3) + 3 → τ'.arr (d + 20) = sideOrder X →
      Frame (forLoop (v + 31) t (v + 32) (t + 4) (copyRound v d)) τ τ' → Q c τ') :
    WP w (forLoop (v + 31) t (v + 32) (t + 4) (copyRound v d)) Q τ := by
  set g : ℕ → ℕ := fun i => (τ.arr (d + 20))[i]?.getD 0 with hg
  have hlO := GlueFacts.length_sideOrder X
  refine (forLoop_wp_const (Q := fun c ρ => c ≤ n * (2 + 3) + 3 ∧
      ρ.arr (d + 20) = tab n (fun i => if i < n then (sideOrder X)[i]?.getD 0 else g i)) n
    (fun k ρ => ρ.arr (d + 32) = sideOrder X ∧
      ρ.arr (d + 20) = tab n (fun i => if i < k then (sideOrder X)[i]?.getD 0 else g i)) 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [copyRound, Stmt.Assigns]) (by simp [copyRound, Stmt.Assigns]; omega)
    (by simp [copyRound, Stmt.Assigns]; omega) ht h1 hw
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨h32, by simp only [Nat.not_lt_zero, ↓reduceIte]; exact eq_tab h20⟩
    (fun k ρ hk ⟨h32', h20'⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨_, h20'⟩ _ _ _ _ => ⟨by omega, h20'⟩)).frame'.mono
      fun c τ' ⟨⟨hc, h20'⟩, hfr⟩ => hQ c τ' hc ?_ hfr
  · wp_simp [copyRound, hi, h32', h20', length_tab, hlO]
    exact ⟨hk, hk, le_rfl, Dense.InitLoops.set_tab_lt _ _ rfl⟩
  · rw [h20']
    exact (tab_congr fun i hi => by simp [hi]).trans (eq_tab hlO).symm

end SidesPass

open SidesPass

/-- **The sides**, `VS`, `|V₀|`, the marks `1`, no names and the outer test. -/
def sidesPassImpl (t a v d : ℕ) : Stmt :=
  .seq (.const (v + 30) 2) <| .seq (.const (v + 22) 0) <|
  .seq (forLoop (v + 31) t (v + 32) (t + 4) (sidesRound t a v d)) <|
  .seq (outerTest t v) <| .seq (.const (v + 6) 0) <|
    sortIdxProg (v + 140) t (v + 30) d (d + 30) (d + 31) (d + 32)
      (forLoop (v + 31) t (v + 32) (t + 4) (copyRound v d))

/-- The sides cost at most `40 n + 49` operations. -/
theorem sidesPassImpl_spec : SidesPassSpec sidesPassImpl := by
  intro w t a v d n X es σ hes hR hsep hW hl0 hl4 hl20 hdead hcap
  obtain ⟨hs1, hs2⟩ := hsep
  set H := Incidence.half (Incidence.vals es) with hH
  set S : ℕ → ℕ := fun i => (sideTab X).getD i 0 with hS
  set O : ℕ → ℕ := fun i => (sideOrder X)[i]?.getD 0 with hO
  set c0 := #(sideSet X 0) with hc0
  set g0 : ℕ → ℕ := fun i => (σ.arr d)[i]?.getD 0 with hg0
  set g4 : ℕ → ℕ := fun i => (σ.arr (d + 4))[i]?.getD 0 with hg4
  set g20 : ℕ → ℕ := fun i => (σ.arr (d + 20))[i]?.getD 0 with hg20
  have hn : σ.var t = n := hR.var_n
  have h1 : σ.var (t + 4) = 1 := hR.var_one
  have hHl : H.length = 2 * es.length := by
    rw [hH, Incidence.length_half, Incidence.vals, List.length_map]
  have hfst : ∀ p ∈ H, p.1 < n := RecordPass.fst_lt es
  have hW2 := hW.2.1
  have hnw : n + 2 < 2 ^ w := by nlinarith
  have hHw : H.length + 2 < 2 ^ w := by omega
  have hv : ∀ i, i < 196 → t ≠ v + i := fun i hi => by omega
  have hc0n : c0 ≤ n := by have := GlueFacts.card_sides X; omega
  have hlO := GlueFacts.length_sideOrder X
  have hkey : ∀ i < n, i < n ∧ S i < 2 := fun i hi => ⟨hi, by
    simp only [hS]; rw [sideTab_getD X hi]; exact sideOf_lt_two X _⟩
  suffices hres : WP w (sidesPassImpl t a v d) (fun c τ => (c ≤ 80 * (n + 1) ∧
      τ.arr d = sideTab X ∧ τ.arr (d + 20) = sideOrder X ∧ τ.var (v + 22) = c0 ∧
      τ.var (v + 6) = 0 ∧ τ.arr (d + 4) = List.replicate n 1 ∧
      τ.var (v + 4) = (if Naming.OuterOK X then 1 else 0)) ∧
      τ.arr (d + 30) = [] ∧ τ.arr (d + 31) = [] ∧ τ.arr (d + 32) = []) σ by
    refine (GlueFacts.wp_frm (Q := fun c τ => c ≤ 80 * (n + 1) ∧
        τ.arr d = sideTab X ∧ τ.arr (d + 20) = sideOrder X ∧ τ.var (v + 22) = c0 ∧
        τ.var (v + 6) = 0 ∧ τ.arr (d + 4) = List.replicate n 1 ∧
        τ.var (v + 4) = (if Naming.OuterOK X then 1 else 0))
      (V := fun x => x = v + 4 ∨ x = v + 6 ∨ v + 22 ≤ x ∧ x < v + 200)
      (As := fun B => B = d ∨ B = d + 4 ∨ B = d + 20 ∨ d + 30 ≤ B ∧ B < d + 100)
      (hres.mono fun c τ ⟨h, h30, h31, h32⟩ => ⟨h, fun B hB => by
        simp [sidesPassImpl, sidesRound, outerTest, copyRound, forLoop, sortIdxProg, csortProg,
          csortBody, iotaPass, iotaRound, countPass, countRound, prefixPass, prefixRound,
          placePass, placeRound, Stmt.Writes] at hB
        by_cases e0 : B = d
        · subst e0; rw [h.2.1, hl0, sideTab, length_tab]
        by_cases e4 : B = d + 4
        · subst e4; rw [h.2.2.2.2.2.1, hl4, List.length_replicate]
        by_cases e20 : B = d + 20
        · subst e20; rw [h.2.2.1, hl20, hlO]
        by_cases e30 : B = d + 30
        · subst e30; rw [h30, (hdead 30 le_rfl (by omega)).2]
        by_cases e31 : B = d + 31
        · subst e31; rw [h31, (hdead 31 (by omega) (by omega)).2]
        by_cases e32 : B = d + 32
        · subst e32; rw [h32, (hdead 32 (by omega) (by omega)).2]
        omega⟩)
      (fun x hx => by
        simp [sidesPassImpl, sidesRound, outerTest, copyRound, forLoop, sortIdxProg, csortProg,
          csortBody, iotaPass, iotaRound, countPass, countRound, prefixPass, prefixRound,
          placePass, placeRound, Stmt.Assigns] at hx
        omega)
      (fun B hB => by
        simp [sidesPassImpl, sidesRound, outerTest, copyRound, forLoop, sortIdxProg, csortProg,
          csortBody, iotaPass, iotaRound, countPass, countRound, prefixPass, prefixRound,
          placePass, placeRound, Stmt.Writes] at hB
        omega)
      (by simp [sidesPassImpl, sidesRound, outerTest, copyRound, forLoop, sortIdxProg, csortProg,
          csortBody, iotaPass, iotaRound, countPass, countRound, prefixPass, prefixRound,
          placePass, placeRound, Stmt.Reads])
      (by simp [sidesPassImpl, sidesRound, outerTest, copyRound, forLoop, sortIdxProg, csortProg,
          csortBody, iotaPass, iotaRound, countPass, countRound, prefixPass, prefixRound,
          placePass, placeRound, Stmt.Prints])
      (by simp [sidesPassImpl, sidesRound, outerTest, copyRound, forLoop, sortIdxProg, csortProg,
          csortBody, iotaPass, iotaRound, countPass, countRound, prefixPass, prefixRound,
          placePass, placeRound, Stmt.Moves])).mono
        fun c τ ⟨⟨hc, h0, h20, h22, h6, h4, h4'⟩, hf⟩ => ⟨hc, h0, h20, h22, h6, h4, h4', hf⟩
  have hoff : ∀ k, k ≤ n → Incidence.off H k ≤ H.length := fun k hk =>
    Incidence.off_le_length hfst hk
  rw [sidesPassImpl, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq]
  refine ((forLoop_wp_const (Q := fun c ρ => c ≤ n * (9 + 3) + 3 ∧ ρ.var (v + 30) = 2 ∧
      ρ.var (v + 22) = ((List.range n).filter (fun i => S i = 0)).length ∧
      ρ.arr d = tab n (fun i => if i < n then S i else g0 i) ∧
      ρ.arr (d + 4) = tab n (fun i => if i < n then 1 else g4 i)) n
    (fun k ρ => ρ.var (v + 30) = 2 ∧
      ρ.var (v + 22) = ((List.range k).filter (fun i => S i = 0)).length ∧
      ρ.arr d = tab n (fun i => if i < k then S i else g0 i) ∧
      ρ.arr (d + 4) = tab n (fun i => if i < k then 1 else g4 i) ∧
      ρ.arr (a + 3) = tab (n + 1) (Incidence.off H)) 9
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [sidesRound, Stmt.Assigns]) (by simp [sidesRound, Stmt.Assigns]; omega)
    (by simp [sidesRound, Stmt.Assigns]; omega)
    (by simp [hn, hv, Nat.reduceLT]) (by simp [h1, hv, Nat.reduceLT]) (by omega)
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h) ?_ ?_
    (fun c ρ hc ⟨h30, h22, hd, hd4, _⟩ _ _ _ _ => ⟨by omega, h30, h22, hd, hd4⟩)).frame'.used_frame
      (fun B _ => by simp [forLoop, sidesRound, Stmt.Pushes])).mono
      fun c₁ ρ ⟨⟨⟨hc₁, h30, h22, hd, hd4⟩, hfr⟩, hu⟩ => ?_
  · refine ⟨by simp, by simp, ?_, ?_, by simp [hR.offs, hH]⟩ <;>
      simp only [Nat.not_lt_zero, ↓reduceIte, HState.setVar_arr]
    · exact eq_tab hl0
    · exact eq_tab hl4
  · intro k ρ hk ⟨h30, h22, hd, hd4, hA3⟩ hi hl ho
    have g1 := getD_tab (Incidence.off H) (show k < n + 1 by omega)
    have g2 := getD_tab (Incidence.off H) (show k + 1 < n + 1 by omega)
    have hSk : (Incidence.off H (k + 1) - Incidence.off H k) % 2 = S k :=
      (GlueFacts.sideTab_getD_off hes hk).symm
    have hok := hoff (k + 1) (by omega)
    wp_simp [sidesRound, hi, ho, h30, h22, hd, hd4, hA3, g1, g2, hSk, length_tab, hv,
      Nat.reduceLT]
    have hcl : ((List.range k).filter (fun i => S i = 0)).length ≤ k :=
      (List.length_filter_le _ _).trans (by simp)
    refine ⟨by omega, by omega, by omega, by omega, by have := (hkey k hk).2; omega, hk, hk,
      by split_ifs <;> omega, by split_ifs <;> omega, le_rfl,
      by rw [count_succ]; split_ifs <;> omega,
      Dense.InitLoops.set_tab_lt _ _ rfl, Dense.InitLoops.set_tab_lt _ _ rfl,
      by simp [show a ≠ d + 1 by omega, show a + 3 ≠ d by omega]⟩
  have hρt : ρ.var t = n := by
    rw [hfr.var t (by simp [forLoop, sidesRound, Stmt.Assigns]; omega)]
    simp [hn, hv, Nat.reduceLT]
  have hρ1 : ρ.var (t + 4) = 1 := by
    rw [hfr.var (t + 4) (by simp [forLoop, sidesRound, Stmt.Assigns]; omega)]
    simp [h1, hv, Nat.reduceLT]
  have hρ20 : ρ.arr (d + 20) = σ.arr (d + 20) := by
    rw [hfr.arr _ (by simp [forLoop, sidesRound, Stmt.Writes])]
    simp
  have hρdead : ∀ i, 30 ≤ i → i < 100 → d + i ∉ ρ.live ∧ ρ.arr (d + i) = [] := fun i h₁ h₂ => by
    rw [hfr.live, hfr.arr _ (by simp [forLoop, sidesRound, Stmt.Writes]; omega)]
    simpa using hdead i h₁ h₂
  have hρu : ρ.used = σ.used := by rw [hu]; simp
  have hρlive : ρ.live = σ.live := by rw [hfr.live]; simp
  have h22' : ρ.var (v + 22) = c0 := by rw [h22]; exact GlueFacts.card_side0_eq X
  have h4n : 4 * n + 8 < 2 ^ w := by nlinarith
  have hcs := GlueFacts.card_sides X
  have hOK := outerOK_iff X
  wp_simp [outerTest, hρt, hρ1, h30, h22', hv, Nat.reduceLT]
  refine ⟨by omega, by omega, by omega, by split_ifs <;> omega, by omega, by split_ifs <;> omega,
    by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
  refine sortIdxProg_wp (key := S) (m := n) (N := n) (K := 2) hkey (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [hρu]; omega) (by simp [hρlive, (hdead 30 le_rfl (by omega)).1])
    (by simp [hρlive, (hdead 32 (by omega) (by omega)).1])
    (by simp [hρlive, (hdead 31 (by omega) (by omega)).1])
    (by simp [hρt, hv, Nat.reduceLT]) (by simp [h30])
    (by simp only [HState.setVar_arr, hd]; exact tab_congr fun i hi => by simp [hi])
    fun τ hτ => ?_
  have nS : ∀ x, x < v + 140 → ¬ Scratch (v + 140) x := fun x hx => by unfold Scratch; omega
  have hτt : τ.var t = n := by
    rw [hτ.keeps.var t (by unfold Scratch; omega)]; simp [hρt, hv, Nat.reduceLT]
  have hτ1 : τ.var (t + 4) = 1 := by
    rw [hτ.keeps.var (t + 4) (by unfold Scratch; omega)]
    simp [hρ1, hv, Nat.reduceLT, show t ≠ v by omega]
  refine copy_wp hs1 hτt hτ1 (hτ.out.trans (sortIdx_sideTab X))
    (by rw [hτ.keeps.arr _ (by omega)]; simp [hρ20, hl20]) (by omega)
    fun c₂ τ' hc₂ h20' hfr₂ => ?_
  have e : ∀ B, B ≠ d + 20 → τ'.arr B = τ.arr B := fun B hB =>
    hfr₂.arr B (by simp [forLoop, copyRound, Stmt.Writes]; exact hB)
  have ev : ∀ x, x < v + 31 → τ'.var x = τ.var x := fun x hx =>
    hfr₂.var x (by simp [forLoop, copyRound, Stmt.Assigns]; omega)
  have kd : τ.arr d = ρ.arr d := by rw [hτ.keeps.arr _ (by omega)]; simp
  have k4 : τ.arr (d + 4) = ρ.arr (d + 4) := by rw [hτ.keeps.arr _ (by omega)]; simp
  have k22 : τ.var (v + 22) = c0 := by rw [hτ.keeps.var _ (nS _ (by omega))]; simp [h22']
  have k6 : τ.var (v + 6) = 0 := by rw [hτ.keeps.var _ (nS _ (by omega))]; simp
  have k4v : τ.var (v + 4) = if Naming.OuterOK X then 1 else 0 := by
    rw [hτ.keeps.var _ (nS _ (by omega))]
    simp only [HState.setVar_apply, Nat.reduceEqDiff, ↓reduceIte]
    by_cases hX : Naming.OuterOK X
    · have := hOK.1 hX
      simp only [hX, ↓reduceIte]
      split_ifs <;> omega
    · have : ¬ (n ≤ 4 * c0 ∧ n ≤ 4 * (n - c0)) := fun h => hX (hOK.2 h)
      simp only [hX, ↓reduceIte]
      split_ifs <;> omega
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, by simp, by simp⟩
  · rw [show (((τ'.free (d + 31)).free (d + 32)).free (d + 30)).arr d = τ'.arr d by simp]
    rw [e d (by omega), kd, hd, sideTab_eq_tab X]
    exact tab_congr fun i hi => by simp [hi, hS, List.getD_eq_getElem?_getD]
  · simpa using h20'
  · simp only [HState.free_var]; rw [ev _ (by omega), k22]
  · simp only [HState.free_var]; rw [ev _ (by omega), k6]
  · rw [show (((τ'.free (d + 31)).free (d + 32)).free (d + 30)).arr (d + 4) = τ'.arr (d + 4) by
      simp]
    rw [e _ (by omega), k4, hd4, ← tab_one]
    exact tab_congr fun i hi => by simp [hi]
  · simp only [HState.free_var]; rw [ev _ (by omega), k4v]

end GraphLinear.NamingMachine
