import GraphLinear.KernelMachine.ColWork
import GraphLinear.KernelMachine.ColFill
import GraphLinear.KernelMachine.ColTest

/-!
# The kernel procedure on the machine: the program of the stage of the colours

`colProg` sets its constants (`A + 1`, `S + 1`, `B = A + n + 1`, `5 B`, `4 B`, zero), allocates
the arrays `1016`, `1017`, `1018` of `n` cells, runs the work (`workP`), allocates the array
`1019` with one cell per rank with one vertex and the empty array `1020`, writes the named list
(`fill19P`), pushes the flagged vertices (`fill20P`), decides the second test (`testP`) and runs
its continuation. `col_wp` is its contract on tables of numbers (`Tabs`); the named list `L` is
a parameter, with the properties that make the array `1019` equal to it.
-/

namespace GraphLinear.KernelMachine.ColPasses

open Structured Machine Routines ColKeys ColKey ColIns

variable {w : ℕ}

/-- **The program of the stage `colours`.** -/
def colProg (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (t + 1829) 0) <|
  .seq (.alu .add (t + 1803) (t + 1000) (t + 4)) <|
  .seq (.alu .add (t + 1804) (t + 1400) (t + 4)) <|
  .seq (.alu .add (t + 1805) (t + 1000) t) <|
  .seq (.alu .add (t + 1805) (t + 1805) (t + 4)) <|
  .seq (.alu .add (t + 1807) (t + 1805) (t + 1805)) <|
  .seq (.alu .add (t + 1807) (t + 1807) (t + 1807)) <|
  .seq (.alu .add (t + 1806) (t + 1807) (t + 1805)) <|
  .scope (a + 1016) t <| .scope (a + 1017) t <| .scope (a + 1018) t <|
  .seq (workP t a) <|
  .seq (.const (t + 1829) 0) <|
  .seq (.alu .add (t + 1802) (t + 1835) (t + 1829)) <|
  .scope (a + 1019) (t + 1802) <| .scope (a + 1020) (t + 1829) <|
  .seq (fill19P t a) <| .seq (fill20P t a) <| .seq (ColTest.testP t) k

theorem workP_reads {t a : ℕ} : ¬ (workP t a).Reads := by
  simp [workP, midP, tailP, denseRank2Prog, radix2Prog, sortIdxProg, csortProg, csortBody,
    countPass, countRound, prefixPass, prefixRound, placePass, placeRound, iotaPass, iotaRound,
    scanPass, scanRound, keysP, keyBody, msgCase, innerP, innerBody, insP, countP, prefP, outP,
    forLoop, Stmt.Reads]

/-- The tables read by the stage. -/
structure Tabs where
  /-- The number of vertices. -/
  n : ℕ
  /-- The number of kernel arcs. -/
  A : ℕ
  /-- The number of seeds. -/
  S : ℕ
  /-- The branch flags. -/
  br : ℕ → ℕ
  /-- The offsets of the kernel incidence lists. -/
  ko : ℕ → ℕ
  /-- The opposite arcs. -/
  op : ℕ → ℕ
  /-- The lengths of the messages. -/
  len : ℕ → ℕ
  /-- The names of the messages. -/
  nm : ℕ → ℕ
  /-- The seed names plus one. -/
  sn : ℕ → ℕ

namespace Tabs

variable (T : Tabs)

/-- The ranks of the keys. -/
def ch : ℕ → ℕ := chF T.n (T.A + T.n + 1) T.br T.sn T.ko T.op T.len (mrF T.A T.len T.nm)

/-- The number of kernel vertices of each rank. -/
def cnt : ℕ → ℕ := cntK T.br T.ch T.n

/-- The ranks at the kernel vertices. -/
def cv (v : ℕ) : ℕ := if v < T.n ∧ T.br v ≠ 0 then T.ch v else 0

/-- The flags of the kernel vertices whose rank has at least two vertices. -/
def fl (v : ℕ) : ℕ := if v < T.n ∧ T.br v ≠ 0 then flagOf T.cnt T.ch v else 0

/-- The positions at the kernel vertices. -/
def np (v : ℕ) : ℕ := if v < T.n ∧ T.br v ≠ 0 then pc T.cnt (T.ch v) else 0

/-- The number of flagged vertices. -/
def u : ℕ := numF T.br T.cnt T.ch T.n

end Tabs

/-- The arrays of the stage. -/
def AsS (a B : ℕ) : Prop := AsC a B ∨ B = a + 1019 ∨ B = a + 1020

/-- What the stage gives to its continuation. -/
structure Gives (t a : ℕ) (T : Tabs) (ℓ : ℕ) (L : List ℕ) (σ τ : HState) : Prop where
  arr_c : τ.arr (a + 1016) = tab T.n T.cv
  arr_f : τ.arr (a + 1017) = tab T.n T.fl
  arr_p : τ.arr (a + 1018) = tab T.n T.np
  arr_L : τ.arr (a + 1019) = L
  arr_Q : τ.arr (a + 1020) = flagged T.fl T.n
  var_u : τ.var (t + 1800) = T.u
  var_test : τ.var (t + 1801) = if T.u ≤ 2 ^ ℓ ^ 10 then 1 else 0
  var_named : τ.var (t + 1802) = pc T.cnt T.n
  inp : τ.inp = σ.inp
  ext : Ext (win t 1800 2000) (AsS a) [a + 1020, a + 1019, a + 1018, a + 1017, a + 1016]
    (3 * T.n + L.length + (flagged T.fl T.n).length) σ τ

/-- **The contract of the program of the stage** on tables of numbers. -/
theorem col_wp {t a ℓ : ℕ} {T : Tabs} {L : List ℕ} {σ : HState} {k : Stmt}
    {Q : ℕ → List ℕ → Prop} (hQ : CostAntitone Q)
    (hn : σ.var t = T.n) (h1 : σ.var (t + 4) = 1) (hl : σ.var (t + 999) = ℓ)
    (hA : σ.var (t + 1000) = T.A) (hS : σ.var (t + 1400) = T.S)
    (hbr : σ.arr (a + 1001) = tab T.n T.br) (hko : σ.arr (a + 1004) = tab (T.n + 1) T.ko)
    (hop : σ.arr (a + 1007) = tab T.A T.op) (hsn : σ.arr (a + 1013) = tab T.n T.sn)
    (hlen : σ.arr (a + 1014) = tab T.A T.len) (hnm : σ.arr (a + 1015) = tab T.A T.nm)
    (hd : ∀ i, (1100 ≤ i ∧ i < 1300) ∨ (1016 ≤ i ∧ i ≤ 1020) → a + i ∉ σ.live)
    (hcap : σ.used + 30 * (T.n + T.A + T.S + 1) < 2 ^ w)
    (hmono : Monotone T.ko) (hkoA : T.ko T.n ≤ T.A) (hopA : ∀ j < T.A, T.op j < T.A)
    (hlenA : ∀ i < T.A, T.len i ≤ T.A) (hnmS : ∀ i < T.A, T.nm i ≤ T.S)
    (hsnB : ∀ v < T.n, T.sn v ≤ T.A + T.n + 1)
    (hw : 10 * (T.n + T.A + T.S + 1) < 2 ^ w) (hℓ : ℓ ^ 10 < 2 ^ w)
    (hLlen : L.length = pc T.cnt T.n)
    (hnamed : ∀ v < T.n, T.br v ≠ 0 → T.fl v = 0 → T.np v < L.length ∧ L.getD (T.np v) 0 = v)
    (hmem : ∀ i < L.length, L.getD i 0 < T.n ∧ T.br (L.getD i 0) ≠ 0 ∧ T.fl (L.getD i 0) = 0)
    (hnd : L.Nodup)
    (hk : ∀ τ, Gives t a T ℓ L σ τ →
      WP w k (fun c τ' => Q (200 * T.n + 130 * T.A + 10 * T.S + 300 + c) τ'.out) τ) :
    WP w (colProg t a k) (fun c τ' => Q c τ'.out) σ := by
  have d16 := hd 1016 (by omega)
  have d17 := hd 1017 (by omega)
  have d18 := hd 1018 (by omega)
  unfold colProg
  wp_simp [hn, h1, hA, hS, d16]
  have hu1 : ∀ (ρ : HState) (A e : ℕ), A ∉ ρ.live → (ρ.alloc A e).used = ρ.used + e :=
    fun ρ A e h => HState.used_alloc ρ h e
  and_intros
  all_goals try omega
  all_goals try (rw [hu1 _ _ _ (by simp; omega)]; simp; omega)
  all_goals try (rw [hu1 _ _ _ (by simp; omega), hu1 _ _ _ (by simp; omega)]; simp; omega)
  refine (work_wp (n := T.n) (A := T.A) (S := T.S) (B := T.A + T.n + 1) (br := T.br)
    (ko := T.ko) (op := T.op) (len := T.len) (nm := T.nm) (sn := T.sn)
    (by simp [hn]) (by simp [h1]) (by simp [hA]) (by simp) (by simp) (by simp)
    (by simp; omega) (by simp; omega) (by simp)
    (by simp [hbr]) (by simp [hko]) (by simp [hop]) (by simp [hsn]) (by simp [hlen])
    (by simp [hnm]) (by simp [replicate_eq_tab]) (by simp [replicate_eq_tab])
    (by simp [replicate_eq_tab])
    (fun i h₁ h₂ => by simp; exact ⟨by omega, by omega, by omega, hd i (by omega)⟩)
    (by rw [hu1 _ _ _ (by simp; omega), hu1 _ _ _ (by simp; omega), hu1 _ _ _ (by simp; omega)]
        simp; omega)
    hmono hkoA hopA hlenA hnmS hsnB (by omega) (by omega) (by omega)).frame'.mono
    fun c1 τ1 ⟨⟨hc1, a16, a17, a18, v1800, v1835, X1⟩, hfrW⟩ => ?_
  have hpc : pc T.cnt T.n ≤ T.n := pc_le _ _
  have d19 := hd 1019 (by omega)
  have d20 := hd 1020 (by omega)
  have lv1 : τ1.live = (a + 1018) :: (a + 1017) :: (a + 1016) :: σ.live := by
    rw [X1.live]; simp
  have us1 : τ1.used = σ.used + 3 * T.n := by
    rw [X1.used, hu1 _ _ _ (by simp; omega), hu1 _ _ _ (by simp; omega),
      hu1 _ _ _ (by simp; omega)]
    simp
    omega
  have tv' : ∀ x, ¬ win t 1800 2000 x → τ1.var x = σ.var x := fun x hx => by
    simp only [win] at hx
    rw [X1.var x (by simp only [win]; omega)]
    simp [show x ≠ t + 1806 by omega, show x ≠ t + 1807 by omega, show x ≠ t + 1805 by omega,
      show x ≠ t + 1804 by omega, show x ≠ t + 1803 by omega, show x ≠ t + 1829 by omega]
  have ta' : ∀ B, ¬ AsS a B → τ1.arr B = σ.arr B := fun B hB => by
    simp only [AsS, AsC, not_or] at hB
    rw [X1.arr B (by unfold AsC; omega)]
    simp [show B ≠ a + 1016 by omega, show B ≠ a + 1017 by omega, show B ≠ a + 1018 by omega]
  have tv : ∀ x, x < t + 1800 → τ1.var x = σ.var x := fun x hx => by
    rw [X1.var x (by simp only [win]; omega)]
    simp [show x ≠ t + 1806 by omega, show x ≠ t + 1807 by omega, show x ≠ t + 1805 by omega,
      show x ≠ t + 1804 by omega, show x ≠ t + 1803 by omega, show x ≠ t + 1829 by omega]
  have ta : ∀ B, B < a + 1016 → τ1.arr B = σ.arr B := fun B hB => by
    rw [X1.arr B (by unfold AsC; omega)]
    simp [show B ≠ a + 1016 by omega, show B ≠ a + 1017 by omega, show B ≠ a + 1018 by omega]
  have v1835' : τ1.var (t + 1835) = pc T.cnt T.n := v1835
  rw [v1835']
  and_intros
  all_goals try omega
  · simp [lv1, d19]
  · simp [lv1, d20]
  · rw [hu1 _ _ _ (by simp [lv1, d19])]
    simp [us1]
    omega
  set ρ0 := (((τ1.setVar (t + 1829) 0).setVar (t + 1802) (pc T.cnt T.n)).alloc (a + 1019)
    (pc T.cnt T.n)).alloc (a + 1020) 0 with hρ0
  have hd19 : a + 1019 ∉ τ1.live := by simp [lv1, d19]
  have hd20 : a + 1020 ∉ (((τ1.setVar (t + 1829) 0).setVar (t + 1802)
      (pc T.cnt T.n)).alloc (a + 1019) (pc T.cnt T.n)).live := by simp [lv1, d20]
  have us0 : ρ0.used = σ.used + 3 * T.n + pc T.cnt T.n := by
    rw [hρ0, hu1 _ _ _ hd20, hu1 _ _ _ (by simpa using hd19)]
    simp [us1]
  refine ((fill19_wp (w := w) (t := t) (a := a) (n := T.n) (L := L) (br := T.br) (fl := T.fl)
    (np := T.np) (ρ := ρ0)
    (by simp [hρ0, tv t (by omega), hn]) (by simp [hρ0, tv (t + 4) (by omega), h1])
    (by simp [hρ0, ta _ (show a + 1001 < a + 1016 by omega), hbr]) (by simp [hρ0]; exact a17)
    (by simp [hρ0]; exact a18) (by simp [hρ0, hLlen, replicate_eq_tab]) hnamed hmem hnd
    (by omega)).frame'.used_frame (fun _ _ => by simp [fill19P, forLoop, Stmt.Pushes])).mono
    fun c2 τ2 ⟨⟨⟨hc2, hL2⟩, hfr2⟩, hu2⟩ => ?_
  have v2 : ∀ x, x < t + 1850 ∨ t + 1854 < x → τ2.var x = ρ0.var x := fun x hx =>
    hfr2.var x fun h => by have := fill19P_assigns h; omega
  have f2 : ∀ B, B ≠ a + 1019 → τ2.arr B = ρ0.arr B := fun B hB =>
    hfr2.arr B fun h => hB (fill19P_writes h)
  have a17' : τ1.arr (a + 1017) = tab T.n T.fl := a17
  refine (fill20_wp (w := w) (t := t) (a := a) (n := T.n) (fl := T.fl) (ρ := τ2)
    (by simp [v2 t (by omega), hρ0, tv t (by omega), hn])
    (by simp [v2 (t + 4) (by omega), hρ0, tv (t + 4) (by omega), h1])
    (by simp [f2 (a + 1017) (by omega), hρ0, a17'])
    (by simp [f2 (a + 1020) (by omega), hρ0])
    (by rw [hfr2.live]; simp [hρ0]) (by rw [hfr2.live]; simp [hρ0, lv1, d20])
    (by rw [hu2, us0]; omega)).frame'.mono
    fun c3 τ3 ⟨⟨hc3, hQ3, hlv3, hu3⟩, hfr3⟩ => ?_
  have v3 : ∀ x, x < t + 1855 ∨ t + 1857 < x → τ3.var x = τ2.var x := fun x hx =>
    hfr3.var x fun h => by have := fill20P_assigns h; omega
  have f3 : ∀ B, B ≠ a + 1020 → τ3.arr B = τ2.arr B := fun B hB =>
    hfr3.arr B fun h => hB (fill20P_writes h)
  have hu3' : T.u ≤ T.n := numF_le _ _ _ _
  have v1800' : τ1.var (t + 1800) = T.u := v1800
  refine ((ColTest.test_wp (w := w) (t := t) (u := T.u) (ℓ := ℓ) (ρ := τ3)
    (by simp [v3 (t + 1800) (by omega), v2 (t + 1800) (by omega), hρ0, v1800'])
    (by simp [v3 (t + 999) (by omega), v2 (t + 999) (by omega), hρ0, tv (t + 999) (by omega),
      hl])
    (by simp [v3 (t + 4) (by omega), v2 (t + 4) (by omega), hρ0, tv (t + 4) (by omega), h1])
    (by omega) hℓ).frame'.used_frame
    (fun _ _ => by simp [ColTest.testP, ColTest.dblP, Stmt.Pushes])).mono
    fun c4 τ4 ⟨⟨⟨hc4, hbit⟩, hfr4⟩, hu4⟩ => ?_
  have v4 : ∀ x, x ≠ t + 1801 → x < t + 1860 ∨ t + 1866 < x → τ4.var x = τ3.var x :=
    fun x h₁ h₂ => hfr4.var x fun h => by have := ColTest.testP_assigns h; omega
  have f4 : ∀ B, τ4.arr B = τ3.arr B := fun B => hfr4.arr B ColTest.testP_writes
  have a16' : τ1.arr (a + 1016) = tab T.n T.cv := a16
  have a18' : τ1.arr (a + 1018) = tab T.n T.np := a18
  have hv : ∀ x, ¬ win t 1800 2000 x → τ4.var x = σ.var x := fun x hx => by
    simp only [win] at hx
    rw [v4 x (by omega) (by omega), v3 x (by omega), v2 x (by omega)]
    simp [hρ0, show x ≠ t + 1802 by omega, show x ≠ t + 1829 by omega]
    exact tv' x (by simp only [win]; omega)
  have ha : ∀ B, ¬ AsS a B → τ4.arr B = σ.arr B := fun B hB => by
    have hB' := hB
    simp only [AsS, AsC, not_or] at hB'
    rw [f4, f3 B (by omega), f2 B (by omega)]
    simp [hρ0, show B ≠ a + 1019 by omega, show B ≠ a + 1020 by omega]
    exact ta' B hB
  have hlv : τ4.live = (a + 1020) :: (a + 1019) :: (a + 1018) :: (a + 1017) :: (a + 1016) ::
      σ.live := by
    rw [hfr4.live, hlv3, hfr2.live]
    simp [hρ0, lv1]
  have hus : τ4.used = σ.used + (3 * T.n + L.length + (flagged T.fl T.n).length) := by
    rw [hu4, hu3, hu2, us0, hLlen]
    omega
  have hinp : τ4.inp = σ.inp := by
    rw [hfr4.inp (by simp [ColTest.testP, ColTest.dblP, Stmt.Reads]),
      hfr3.inp (by simp [fill20P, forLoop, Stmt.Reads]),
      hfr2.inp (by simp [fill19P, forLoop, Stmt.Reads])]
    simp [hρ0, hfrW.inp workP_reads]
  have hout : τ4.out = σ.out := by
    rw [hfr4.out (by simp [ColTest.testP, ColTest.dblP, Stmt.Prints]),
      hfr3.out (by simp [fill20P, forLoop, Stmt.Prints]),
      hfr2.out (by simp [fill19P, forLoop, Stmt.Prints])]
    simp [hρ0, X1.out]
  have htape : τ4.tape = σ.tape ∧ τ4.head = σ.head := by
    rw [(hfr4.tape (by simp [ColTest.testP, ColTest.dblP, Stmt.Moves])).1,
      (hfr4.tape (by simp [ColTest.testP, ColTest.dblP, Stmt.Moves])).2,
      (hfr3.tape (by simp [fill20P, forLoop, Stmt.Moves])).1,
      (hfr3.tape (by simp [fill20P, forLoop, Stmt.Moves])).2,
      (hfr2.tape (by simp [fill19P, forLoop, Stmt.Moves])).1,
      (hfr2.tape (by simp [fill19P, forLoop, Stmt.Moves])).2]
    simp [hρ0, X1.tape, X1.head]
  refine (hk τ4 ⟨?_, ?_, ?_, ?_, ?_, ?_, hbit, ?_, hinp,
    ⟨hv, ha, by rw [hlv]; rfl, hus, hout, htape.1, htape.2⟩⟩).mono
    fun c τ' hq => hQ _ _ _ ?_ hq
  · rw [f4, f3 _ (by omega), f2 _ (by omega)]
    simp [hρ0, a16']
  · rw [f4, f3 _ (by omega), f2 _ (by omega)]
    simp [hρ0, a17']
  · rw [f4, f3 _ (by omega), f2 _ (by omega)]
    simp [hρ0, a18']
  · rw [f4, f3 _ (by omega)]
    exact hL2
  · rw [f4]
    exact hQ3
  · rw [v4 _ (by omega) (by omega), v3 _ (by omega), v2 _ (by omega)]
    simp [hρ0, v1800']
  · rw [v4 _ (by omega) (by omega), v3 _ (by omega), v2 _ (by omega)]
    simp [hρ0]
  · have := length_flagged_le T.fl T.n
    omega

end GraphLinear.KernelMachine.ColPasses
