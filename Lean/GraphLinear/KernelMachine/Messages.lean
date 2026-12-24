import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.MsgKernel
import GraphLinear.KernelMachine.MsgLoop

/-!
# The kernel procedure on the machine: the stage of the messages

The program `messagesP` of the stage `messages` (`kernel lem::queue`): it computes the cap
`R = ℓ ^ 8` in the variable `1700`, allocates the arrays `1014` (lengths) and `1015` (names) of
`A` cells each, runs the breadth-first search of the messages `MsgProg.bfsP` when `R ≠ 0`, and
runs its continuation. The search leaves tables that satisfy the equation of the messages
(`MsgQueue.good_isMsgTable`), which determines them (`msg_of_isMsgTable`); with `ℓ = 0` there
is no message at all. The stage meets its contract with the cost `400 (n + m + 1)`
(`messages_spec`).
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input External Structured Structured.Incidence Decomp HEGraph Kernel
open Routines MsgQueue MsgProg

/-- The program of the stage `messages`. -/
def messagesP (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.alu .mul (t + 1700) (t + 999) (t + 999)) <|
  .seq (.alu .mul (t + 1700) (t + 1700) (t + 1700)) <|
  .seq (.alu .mul (t + 1700) (t + 1700) (t + 1700)) <|
  .scope (a + 1014) (t + 1000) <| .scope (a + 1015) (t + 1000) <|
  .seq (.ite (t + 1700) (bfsP t a) .skip) k

namespace MessagesStage

/-- The variables assigned by the search lie in the window of the stage. -/
theorem bfsP_assigns {t a x : ℕ} (h : (bfsP t a).Assigns x) : t + 1700 ≤ x ∧ x < t + 1800 := by
  simp only [bfsP, scatP, seedsP, mainP, stepP, firstP, secondP, blockP, fwdP, forLoop, enq, deq,
    Stmt.Assigns, or_false, false_or] at h
  omega

/-- The arrays written by the search. -/
theorem bfsP_writes {t a B : ℕ} (h : (bfsP t a).Writes B) :
    B = a + 1014 ∨ B = a + 1015 ∨ B = a + 1100 ∨ B = a + 1101 ∨ B = a + 1102 := by
  simp only [bfsP, scatP, seedsP, mainP, stepP, firstP, secondP, blockP, fwdP, forLoop, enq, deq,
    Stmt.Writes, or_false, false_or] at h
  omega

theorem bfsP_pushes {t a B : ℕ} : ¬ (bfsP t a).Pushes B := by
  simp [bfsP, scatP, seedsP, mainP, stepP, firstP, secondP, blockP, fwdP, forLoop, enq, deq,
    Stmt.Pushes]

theorem bfsP_reads {t a : ℕ} : ¬ (bfsP t a).Reads := by
  simp [bfsP, scatP, seedsP, mainP, stepP, firstP, secondP, blockP, fwdP, forLoop, enq, deq,
    Stmt.Reads]

theorem bfsP_prints {t a : ℕ} : ¬ (bfsP t a).Prints := by
  simp [bfsP, scatP, seedsP, mainP, stepP, firstP, secondP, blockP, fwdP, forLoop, enq, deq,
    Stmt.Prints]

theorem bfsP_moves {t a : ℕ} : ¬ (bfsP t a).Moves := by
  simp [bfsP, scatP, seedsP, mainP, stepP, firstP, secondP, blockP, fwdP, forLoop, enq, deq,
    Stmt.Moves]

theorem mul_le_pow_ten (ℓ : ℕ) : ℓ * ℓ * (ℓ * ℓ) * (ℓ * ℓ * (ℓ * ℓ)) = ℓ ^ 8 ∧
    ℓ * ℓ ≤ ℓ ^ 10 ∧ ℓ * ℓ * (ℓ * ℓ) ≤ ℓ ^ 10 ∧ ℓ ^ 8 ≤ ℓ ^ 10 := by
  refine ⟨by ring, ?_⟩
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · refine ⟨?_, ?_, Nat.pow_le_pow_right hℓ (by omega)⟩
    · rw [← pow_two]
      exact Nat.pow_le_pow_right hℓ (by omega)
    · rw [show ℓ * ℓ * (ℓ * ℓ) = ℓ ^ 4 by ring]
      exact Nat.pow_le_pow_right hℓ (by omega)

end MessagesStage

open MessagesStage in
/-- The contract of the stage `messages`. -/
theorem messages_spec (R : Procs) (hR : R.messages = messagesP) :
    StageSpec (fun G _ es _ _ t a => messages G es R t a) fun G _ ℓ => FirstTest G ℓ := by
  intro n G _ es ℓ U loc t a w hes _ hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, hT, hh⟩ := hp
  have hG : Peel.IsRowsOf G (rows es) := Peel.isRowsOf_row_half hes
  set A := (arcs G (rows es)).length with hAdef
  -- the facts of the table
  have hV : ∀ x v, (x, v) ∈ VL G es ℓ U → x ∈ messagesShape.needV → σ.var (t + x) = v :=
    fun x v hx hn => hH.var_eq hx hn
  have hn : σ.var t = n := hV 0 n (by unfold VL; mem_tac) (by simp [messagesShape])
  have hone : σ.var (t + 4) = 1 := hV 4 1 (by unfold VL; mem_tac) (by simp [messagesShape])
  have hl : σ.var (t + 999) = ℓ := hV 999 ℓ (by unfold VL; mem_tac) (by simp [messagesShape])
  have hA : σ.var (t + 1000) = A :=
    hV 1000 A (by unfold VL; mem_tac) (by simp [messagesShape])
  have hS : σ.var (t + 1400) = #(seeds G ℓ) :=
    hV 1400 _ (by unfold VL; mem_tac) (by simp [messagesShape])
  have hF : ∀ i c, is i c ∈ FLK G es ℓ loc → i ∈ messagesShape.needA → σ.arr (a + i) = c :=
    fun i c hi hn => hH.arr_eq (mem_FLK hi) hn
  have hko : σ.arr (a + 1004) = tab (n + 1) (koff G (rows es)) :=
    hF 1004 _ (by unfold FLK; mem_tac) (by simp [messagesShape])
  have hhd : σ.arr (a + 1006) = tab A (anum G (rows es) fun h => vnum G ((kernel G).head h)) := by
    rw [hF 1006 _ (by unfold FLK; mem_tac) (by simp [messagesShape]), MsgKernel.atab_eq_tab]
  have hop : σ.arr (a + 1007) =
      tab A (anum G (rows es) fun h => arcIdx G (rows es) ((kernel G).opp h)) := by
    rw [hF 1007 _ (by unfold FLK; mem_tac) (by simp [messagesShape]), MsgKernel.atab_eq_tab]
  have hsn : σ.arr (a + 1013) = tab n fun v =>
      (ktab G fun x => bit (x ∈ seeds G ℓ) * (seedName G ℓ x + 1))[v]?.getD 0 := by
    rw [hF 1013 _ (by unfold FLK; mem_tac) (by simp [messagesShape]), ← MsgKernel.ktab_eq_tab]
  -- sizes
  have hes2 : ∀ e ∈ vals es, e.1 < n ∧ e.2 < n := by
    intro e he
    simp only [vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  have hofs : Peel.ofs (rows es) n = 2 * es.length := by
    rw [rows, show Peel.ofs (row (half (vals es))) = off (half (vals es)) from rfl,
      off_eq_length (fst_mem_half hes2), length_half]
    simp [vals]
  have hA2 : A ≤ 2 * es.length := by
    have := MsgKernel.koff_le_ofs G (rows es) n
    rw [MsgKernel.koff_n, hofs] at this
    exact this
  have hSn : #(seeds G ℓ) ≤ n := by
    have := Finset.card_le_univ (seeds G ℓ)
    have h2 : Fintype.card (KVert G) ≤ n := by
      have := Fintype.card_subtype_le (fun v : Fin n => (coreHE G).Kept v)
      simpa using this
    omega
  obtain ⟨hR8, hR2, hR4, hR10⟩ := mul_le_pow_ten ℓ
  -- dead arrays
  have hd14 : a + 1014 ∉ σ.live := hdead _ ⟨1014, Or.inr (by simp [messages, messagesShape]), rfl⟩
  have hd15 : a + 1015 ∉ σ.live := hdead _ ⟨1015, Or.inr (by simp [messages, messagesShape]), rfl⟩
  have hdsc : ∀ i, 1100 ≤ i → i < 1300 → a + i ∉ σ.live := fun i h1 h2 =>
    hdead _ ⟨i, Or.inl (by simp [messages, messagesShape, sc]; omega), rfl⟩
  have hpk : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  change WP w (R.messages t a k) _ σ
  rw [hR]
  have hgive : ∀ τ : HState,
      τ.arr (a + 1014) = atab G (rows es) (fun h => (msgVal (msg G ℓ h)).1) →
      τ.arr (a + 1015) = atab G (rows es) (fun h => (msgVal (msg G ℓ h)).2) →
      Holds t a (FL G es ℓ loc) (VL G es ℓ U) [1014, 1015] [] τ := by
    intro τ h1 h2
    refine ⟨fun p hp hi => ?_, fun p _ hx => by simp at hx⟩
    have h14 : is 1014 (atab G (rows es) (fun h => (msgVal (msg G ℓ h)).1)) ∈ FL G es ℓ loc :=
      mem_FLK (by unfold FLK; mem_tac)
    have h15 : is 1015 (atab G (rows es) (fun h => (msgVal (msg G ℓ h)).2)) ∈ FL G es ℓ loc :=
      mem_FLK (by unfold FLK; mem_tac)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi
    · obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp h14 hi
      exact h1
    · obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp h15 hi
      exact h2
  have hfin : ∀ τ : HState,
      Holds t a (FL G es ℓ loc) (VL G es ℓ U) [1014, 1015] [] τ → τ.inp = σ.inp →
      Ext (win t 1700 1800) ((messages G es R t a).arrs a) [a + 1015, a + 1014] (2 * A) σ τ →
      WP w k (fun c τ' => Q (400 * (n + es.length + 1) + c) τ'.out) τ :=
    fun τ h1 h2 h3 => hk (by simp [messages]) τ ⟨h1, h2, h3⟩
  have harrs : ∀ B, B = a + 1014 ∨ B = a + 1015 ∨ B = a + 1100 ∨ B = a + 1101 ∨ B = a + 1102 →
      (messages G es R t a).arrs a B := by
    rintro B (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1014, Or.inr (by simp [messages, messagesShape]), rfl⟩
    · exact ⟨1015, Or.inr (by simp [messages, messagesShape]), rfl⟩
    · exact ⟨1100, Or.inl (by simp [messages, messagesShape, sc]), rfl⟩
    · exact ⟨1101, Or.inl (by simp [messages, messagesShape, sc]), rfl⟩
    · exact ⟨1102, Or.inl (by simp [messages, messagesShape, sc]), rfl⟩
  wp_simp [messagesP, hl, hA, hd14, hd15]
  have hu1 := HState.used_alloc ((((σ.setVar (t + 1700) (ℓ * ℓ)).setVar (t + 1700)
    (ℓ * ℓ * (ℓ * ℓ))).setVar (t + 1700) (ℓ * ℓ * (ℓ * ℓ) * (ℓ * ℓ * (ℓ * ℓ))))) (A := a + 1014)
    (by simpa using hd14) A
  simp only [HState.used_setVar] at hu1
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  set τ0 := ((((σ.setVar (t + 1700) (ℓ * ℓ)).setVar (t + 1700) (ℓ * ℓ * (ℓ * ℓ))).setVar
    (t + 1700) (ℓ * ℓ * (ℓ * ℓ) * (ℓ * ℓ * (ℓ * ℓ)))).alloc (a + 1014) A).alloc (a + 1015) A
    with hτ0
  have hu0 : τ0.used = σ.used + 2 * A := by
    rw [hτ0, HState.used_alloc _ (by simpa using hd15), hu1]
    omega
  have hvar0 : ∀ x, ¬ win t 1700 1800 x → τ0.var x = σ.var x := by
    intro x hx
    simp only [win] at hx
    simp [hτ0, show x ≠ t + 1700 by omega]
  have harr0 : ∀ B, ¬ (messages G es R t a).arrs a B → τ0.arr B = σ.arr B := by
    intro B hB
    have h1 : B ≠ a + 1014 := fun e => hB (harrs B (Or.inl e))
    have h2 : B ≠ a + 1015 := fun e => hB (harrs B (Or.inr (Or.inl e)))
    simp [hτ0, h1, h2]
  have hcost : ∀ c c', c ≤ 8 * n + 15 * #(seeds G ℓ) + 61 * A + 20 →
      1 + (1 + (1 + (c + 1 + c' + A + 1 + A + 1))) ≤ 400 * (n + es.length + 1) + c' := by
    intro c c' hc
    omega
  split_ifs with h0
  · -- the cap is zero: there is no message
    have hℓ0 : ℓ = 0 := by
      rw [hR8] at h0
      exact pow_eq_zero_iff (by norm_num) |>.1 h0
    subst hℓ0
    have hz : ∀ i : Bool, atab G (rows es) (fun h => if i then (msgVal (msg G 0 h)).1
        else (msgVal (msg G 0 h)).2) = tab A fun _ => 0 := by
      intro i
      rw [MsgKernel.atab_eq_tab]
      refine tab_congr fun j hj => ?_
      rw [MsgKernel.anum_lt G hj, MsgKernel.msg_zero]
      cases i <;> rfl
    refine (hfin τ0 (hgive τ0 ?_ ?_) (by simp [hτ0]) ⟨hvar0, harr0, by simp [hτ0],
      hu0, by simp [hτ0], by simp [hτ0], by simp [hτ0]⟩).mono fun c τ' hq => hQ _ _ _ ?_ hq
    · have := hz true
      simp only [↓reduceIte] at this
      rw [this]
      simp [hτ0, replicate_eq_tab]
    · have := hz false
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [this]
      simp [hτ0, replicate_eq_tab]
    · omega
  · -- the search of the messages
    have hℓ0 : 0 < ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | h
      · simp at h0
      · exact h
    have hNet := MsgKernel.net_kernel G hG hℓ0 (ℓ := ℓ)
    have hRw : messageRadius ℓ < 2 ^ w := by unfold messageRadius; omega
    have hlive : ∀ i, 1100 ≤ i → i < 1300 → a + i ∉ τ0.live := by
      intro i h1 h2
      simp only [hτ0, HState.alloc_live, HState.setVar_live, List.mem_cons, not_or]
      exact ⟨by omega, by omega, hdsc i h1 h2⟩
    have hl0 : a + 1100 ∉ τ0.live := hlive 1100 le_rfl (by norm_num)
    have hl1 : a + 1101 ∉ τ0.live := hlive 1101 (by norm_num) (by norm_num)
    have hl2 : a + 1102 ∉ τ0.live := hlive 1102 (by norm_num) (by norm_num)
    refine ((bfs_wp hNet (by simp [hτ0, hn]) (by simp [hτ0, hone]) (by simp [hτ0, hA, hAdef])
      (by simp [hτ0, hS]) (by simp [hτ0, messageRadius, hR8]) (by simp [hτ0, hko])
      (by simp [hτ0, hhd, hAdef]) (by simp [hτ0, hop, hAdef]) (by simp [hτ0, hsn])
      (by simp [hτ0, replicate_eq_tab, hAdef]) (by simp [hτ0, replicate_eq_tab, hAdef])
      ⟨hl0, hl1, hl2⟩ (by omega) (by omega)
      hRw).frame'.used_frame fun B _ => bfsP_pushes).mono
      fun c τ ⟨⟨⟨hc, s', hG', hlen', hnm'⟩, hfr⟩, hu⟩ => ?_
    have hT := good_isMsgTable hG' rfl
    have hmsg := msg_of_isMsgTable G hG hℓ0 hT
    refine (hfin τ (hgive τ ?_ ?_) ?_ ⟨fun x hx => ?_, fun B hB => ?_, ?_, ?_, ?_, ?_, ?_⟩).mono
      fun c' τ' hq => hQ _ _ _ (hcost c c' hc) hq
    · rw [hlen', MsgKernel.atab_eq_tab]
      exact tab_congr fun j hj => (hmsg j hj).1
    · rw [hnm', MsgKernel.atab_eq_tab]
      exact tab_congr fun j hj => (hmsg j hj).2
    · rw [hfr.inp bfsP_reads]
      simp [hτ0]
    · rw [hfr.var x fun h => hx ⟨(bfsP_assigns h).1, (bfsP_assigns h).2⟩]
      exact hvar0 x hx
    · rw [hfr.arr B fun h => hB (harrs B (bfsP_writes h))]
      exact harr0 B hB
    · rw [hfr.live]
      simp [hτ0]
    · rw [hu, hu0]
    · rw [hfr.out bfsP_prints]
      simp [hτ0]
    · rw [(hfr.tape bfsP_moves).1]
      simp [hτ0]
    · rw [(hfr.tape bfsP_moves).2]
      simp [hτ0]

end GraphLinear.KernelMachine
