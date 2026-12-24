import GraphLinear.KernelMachine.ColTail
import GraphLinear.KernelMachine.ColKeysRun
import GraphLinear.Routines.DenseRank2

/-!
# The kernel procedure on the machine: the work of the stage of the colours

* `midP`: in two scopes of `n` cells (`1106`, `1107`), the keys of the vertices (`keysP`), their
  dense ranks (array `1108`, `Routines.denseRank2Prog` with the arrays `1101, …, 1105`), then the
  last passes (`tailP`); `mid_wp`;
* `workP`: the dense ranks of the pairs (length, name) of the messages of the arcs (array `1100`)
  and then `midP`; `work_wp`.

Both leave only the arrays `1016`, `1017`, `1018` changed among the arrays outside the scratch
arrays, and the variables outside the window `1800, …, 1999` unchanged.
-/

namespace GraphLinear.KernelMachine.ColPasses

open Structured Machine Routines ColKeys ColKey ColIns

variable {w : ℕ}

theorem keysP_assigns {t a x : ℕ} (h : (keysP t a).Assigns x) : t + 1810 ≤ x ∧ x ≤ t + 1829 := by
  simp only [keysP, keyBody, msgCase, innerP, innerBody, forLoop, insP, Stmt.Assigns,
    or_false] at h
  omega

theorem keysP_writes {t a B : ℕ} (h : (keysP t a).Writes B) : B = a + 1106 ∨ B = a + 1107 := by
  simp only [keysP, keyBody, msgCase, innerP, innerBody, forLoop, insP, Stmt.Writes,
    or_false, false_or] at h
  omega

/-- The arrays that `midP` writes. -/
def AsM (a B : ℕ) : Prop :=
  B = a + 1016 ∨ B = a + 1017 ∨ B = a + 1018 ∨ a + 1101 ≤ B ∧ B < a + 1111

/-- The keys, their ranks and the last passes. -/
def midP (t a : ℕ) : Stmt :=
  .scope (a + 1106) t <| .scope (a + 1107) t <| .seq (keysP t a) <|
  denseRank2Prog (t + 1900) t (t + 1806) (t + 1805) (a + 1106) (a + 1107) (a + 1108)
    (a + 1101) (a + 1102) (a + 1103) (a + 1104) (a + 1105) (tailP t a)

/-- The ranks of the keys of the vertices. -/
def chF (n B : ℕ) (br sn ko op len mr : ℕ → ℕ) (v : ℕ) : ℕ :=
  rankBy (fun v => toLex (key1 B br sn (tops ko op len mr) v, key2 br sn (tops ko op len mr) v))
    (List.range n) v

/-- **The keys, their ranks and the last passes.** -/
theorem mid_wp {t a n A B : ℕ} {br ko op len mr sn : ℕ → ℕ} {σ : HState}
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (hB : σ.var (t + 1805) = B)
    (hB5 : σ.var (t + 1806) = 5 * B) (hB4 : σ.var (t + 1807) = 4 * B)
    (hz : σ.var (t + 1829) = 0) (hbr : σ.arr (a + 1001) = tab n br)
    (hko : σ.arr (a + 1004) = tab (n + 1) ko) (hop : σ.arr (a + 1007) = tab A op)
    (hsn : σ.arr (a + 1013) = tab n sn) (hlen : σ.arr (a + 1014) = tab A len)
    (hmr : σ.arr (a + 1100) = tab A mr) (hc : σ.arr (a + 1016) = tab n fun _ => 0)
    (hf : σ.arr (a + 1017) = tab n fun _ => 0) (hp : σ.arr (a + 1018) = tab n fun _ => 0)
    (hl : ∀ i, 1101 ≤ i → i < 1111 → a + i ∉ σ.live) (hcap : σ.used + 16 * B < 2 ^ w)
    (hmono : Monotone ko) (hkoA : ko n ≤ A) (hopA : ∀ j < A, op j < A)
    (hmB : ∀ i < A, mr i < B) (hsnB : ∀ v < n, sn v ≤ B) (hBn : n < B)
    (hw : 7 * B + n + A + 1 < 2 ^ w) :
    WP w (midP t a) (fun c τ => c ≤ 120 * n + 18 * A + 42 * B + 70 ∧
      τ.arr (a + 1016) =
        (tab n fun v => if v < n ∧ br v ≠ 0 then chF n B br sn ko op len mr v else 0) ∧
      τ.arr (a + 1017) = (tab n fun v => if v < n ∧ br v ≠ 0 then
        flagOf (cntK br (chF n B br sn ko op len mr) n) (chF n B br sn ko op len mr) v
        else 0) ∧
      τ.arr (a + 1018) = (tab n fun v => if v < n ∧ br v ≠ 0 then
        pc (cntK br (chF n B br sn ko op len mr) n) (chF n B br sn ko op len mr v) else 0) ∧
      τ.var (t + 1800) = numF br (cntK br (chF n B br sn ko op len mr) n)
        (chF n B br sn ko op len mr) n ∧
      τ.var (t + 1835) = pc (cntK br (chF n B br sn ko op len mr) n) n ∧
      Ext (win t 1800 2000) (AsM a) [] 0 σ τ) σ := by
  have hl6 := hl 1106 (by omega) (by omega)
  have hl7 := hl 1107 (by omega) (by omega)
  have hl8 := hl 1108 (by omega) (by omega)
  have hl7' : a + 1107 ∉ (σ.alloc (a + 1106) n).live := by simp [hl7]
  unfold midP
  rw [wp_scope, hn]
  refine ⟨hl6, by omega, ?_⟩
  rw [wp_scope]
  refine ⟨hl7', by simp [HState.used_alloc _ hl6, hn]; omega, ?_⟩
  simp only [HState.alloc_var, hn]
  set σ0 := (σ.alloc (a + 1106) n).alloc (a + 1107) n with hσ0
  have hu0 : σ0.used = σ.used + 2 * n := by
    rw [hσ0, HState.used_alloc _ hl7', HState.used_alloc _ hl6]
    omega
  rw [wp_seq]
  have hK0 : KeyAt t a n A B br ko op len mr sn 0 σ0 :=
    ⟨by simp [hσ0, hn], by simp [hσ0, h1], by simp [hσ0, hB], by simp [hσ0, hB4],
      by simp [hσ0, hz], by simp [hσ0, hbr], by simp [hσ0, hko], by simp [hσ0, hop],
      by simp [hσ0, hsn], by simp [hσ0, hlen], by simp [hσ0, hmr],
      by simp [hσ0, replicate_eq_tab], by simp [hσ0, replicate_eq_tab]⟩
  refine ((keys_wp hK0 hmono hkoA hopA hmB (by omega) hsnB (by omega)).frame'.used_frame
    (fun _ _ => by simp [keysP, keyBody, msgCase, innerP, innerBody, forLoop, insP,
      Stmt.Pushes])).mono fun c1 ρ1 ⟨⟨⟨hc1, hK⟩, hfr1⟩, hu1⟩ => ?_
  have hk1 : ρ1.arr (a + 1106) = tab n (key1 B br sn (tops ko op len mr)) := by
    rw [hK.arr_k1]
    exact tab_congr fun v hv => by simp [hv]
  have hk2 : ρ1.arr (a + 1107) = tab n (key2 br sn (tops ko op len mr)) := by
    rw [hK.arr_k2]
    exact tab_congr fun v hv => by simp [hv]
  have e1 : ∀ x, x < t + 1810 ∨ t + 1829 < x → ρ1.var x = σ.var x := fun x hx => by
    rw [hfr1.var x fun h => by have := keysP_assigns h; omega]
    simp [hσ0]
  have f1 : ∀ B', B' ≠ a + 1106 → B' ≠ a + 1107 → ρ1.arr B' = σ.arr B' := fun B' b1 b2 => by
    rw [hfr1.arr B' fun h => by have := keysP_writes h; omega]
    simp [hσ0, b1, b2]
  have hlv1 : ρ1.live = (a + 1107) :: (a + 1106) :: σ.live := by rw [hfr1.live]; simp [hσ0]
  have hkey : ∀ i < n, key1 B br sn (tops ko op len mr) i < 5 * B ∧
      key2 br sn (tops ko op len mr) i < B := by
    intro i hi
    have hkk : ko (i + 1) ≤ A := (hmono (show i + 1 ≤ n by omega)).trans hkoA
    have g0 := getD_tops_lt (len := len) (by omega) hkk hopA hmB 0 (v := i)
    have g1 := getD_tops_lt (len := len) (by omega) hkk hopA hmB 1 (v := i)
    have hl2 := length_top2_le (arrG ko op len mr i)
    have hm : (1 + (tops ko op len mr i).length) * B ≤ 3 * B :=
      Nat.mul_le_mul_right _ (by unfold tops; omega)
    have := hsnB i hi
    constructor
    · unfold key1
      split_ifs <;> omega
    · unfold key2
      split_ifs <;> omega
  refine denseRank2Prog_wp (m := n) (N := n) (K₁ := 5 * B) (K₂ := B)
    (k₁ := key1 B br sn (tops ko op len mr)) (k₂ := key2 br sn (tops ko op len mr))
    (fun i hi => ⟨hi, (hkey i hi).1, (hkey i hi).2⟩) (by omega) (by omega) (by omega)
    (by omega) (by simp) (by simp) (by simp) (by rw [hu1, hu0]; omega)
    (fun A' hA' => by
      rw [hlv1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA'
      rcases hA' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hl _ (show 1101 ≤ 1108 by omega) (by omega),
          hl _ (show 1101 ≤ 1101 by omega) (by omega), hl _ (show 1101 ≤ 1102 by omega) (by omega),
          hl _ (show 1101 ≤ 1103 by omega) (by omega), hl _ (show 1101 ≤ 1104 by omega) (by omega),
          hl _ (show 1101 ≤ 1105 by omega) (by omega)])
    (by rw [e1 _ (by omega), hn]) (by rw [e1 _ (by omega), hB5]) (by rw [e1 _ (by omega), hB])
    hk1 hk2 fun τ hR => ?_
  have e2 : ∀ x, x < t + 1900 ∨ t + 1911 < x → τ.var x = ρ1.var x := fun x hx =>
    hR.keeps.var x (by unfold ScanVars; omega)
  have f2 : ∀ B', B' ≠ a + 1108 → B' < a + 1101 ∨ a + 1105 < B' → τ.arr B' = ρ1.arr B' :=
    fun B' b1 b2 => hR.keeps.arr B' (by omega)
  have hl9 := hl 1109 (by omega) (by omega)
  have hl10 := hl 1110 (by omega) (by omega)
  refine (tail_wp (σ := τ) (br := br) (ch := chF n B br sn ko op len mr)
    (by rw [e2 _ (by omega), e1 _ (by omega), hn]) (by rw [e2 _ (by omega), e1 _ (by omega), h1])
    (by rw [f2 _ (by omega) (by omega), f1 _ (by omega) (by omega), hbr])
    (by rw [hR.rk]; rfl)
    (by rw [f2 _ (by omega) (by omega), f1 _ (by omega) (by omega), hc])
    (by rw [f2 _ (by omega) (by omega), f1 _ (by omega) (by omega), hf])
    (by rw [f2 _ (by omega) (by omega), f1 _ (by omega) (by omega), hp])
    (by rw [hR.live, hlv1]; simp [hl9]) (by rw [hR.live, hlv1]; simp [hl10])
    (by rw [hR.used, hu1, hu0]; omega)
    (fun v hv _ => (rankBy_lt_length (List.mem_range.2 hv)).trans_eq List.length_range)
    (by omega)).mono fun c2 τ' ⟨hc2, a16, a17, a18, v1800, v1835, X2⟩ => ?_
  have X1 : Ext (win t 1800 2000) (AsM a) [] 0 σ0 ρ1 :=
    ext_of_frame hfr1 hu1 (fun x h => by have := keysP_assigns h; simp only [win]; omega)
      (fun B' h => by have := keysP_writes h; unfold AsM; omega)
      (by simp [keysP, keyBody, msgCase, innerP, innerBody, forLoop, insP, Stmt.Prints])
      (by simp [keysP, keyBody, msgCase, innerP, innerBody, forLoop, insP, Stmt.Moves])
  have X2' : Ext (win t 1800 2000) (AsM a) [] 0 τ τ' :=
    X2.mono (fun x h => h) fun B' h => by unfold AsT at h; unfold AsM; omega
  have h108 : (τ'.arr (a + 1108)).length = n := by
    rw [X2.arr _ (by unfold AsT; omega), hR.rk, length_tab]
  have X3 := ext_of_ranked hR X2' (fun x h => by unfold ScanVars at h; simp only [win]; omega)
    (fun B' h => by unfold AsM; omega) (by rw [hlv1]; simp [hl8]) h108
  have h107 : ((τ'.free (a + 1108)).arr (a + 1107)).length = n := by
    rw [HState.free_arr, ite_eq_right (by omega), X2.arr _ (by unfold AsT; omega),
      f2 _ (by omega) (by omega), hk2, length_tab]
  have h106 : (((τ'.free (a + 1108)).free (a + 1107)).arr (a + 1106)).length = n := by
    rw [HState.free_arr, ite_eq_right (by omega), HState.free_arr, ite_eq_right (by omega),
      X2.arr _ (by unfold AsT; omega), f2 _ (by omega) (by omega), hk1, length_tab]
  have X := ext_free_scope (ext_free_scope (A := a + 1107) (ext_trans0 X1 X3)
    (by unfold AsM; omega) hl7' h107) (by unfold AsM; omega) hl6 h106
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, X⟩
  · simp [a16]
  · simp [a17]
  · simp [a18]
  · simp [v1800]
  · simp [v1835]

/-- The ranks of the pairs (length, name) of the messages of the arcs. -/
def mrF (A : ℕ) (len nm : ℕ → ℕ) (i : ℕ) : ℕ :=
  rankBy (fun i => toLex (len i, nm i)) (List.range A) i

/-- **The work of the stage of the colours.** -/
def workP (t a : ℕ) : Stmt :=
  denseRank2Prog (t + 1900) (t + 1000) (t + 1803) (t + 1804) (a + 1014) (a + 1015) (a + 1100)
    (a + 1101) (a + 1102) (a + 1103) (a + 1104) (a + 1105) (midP t a)

/-- **The work of the stage of the colours**: the ranks of the pairs of the messages, the keys,
their ranks and the last passes. -/
theorem work_wp {t a n A S B : ℕ} {br ko op len nm sn : ℕ → ℕ} {σ : HState}
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (hA : σ.var (t + 1000) = A)
    (hA1 : σ.var (t + 1803) = A + 1) (hS1 : σ.var (t + 1804) = S + 1)
    (hB : σ.var (t + 1805) = B) (hB5 : σ.var (t + 1806) = 5 * B)
    (hB4 : σ.var (t + 1807) = 4 * B) (hz : σ.var (t + 1829) = 0)
    (hbr : σ.arr (a + 1001) = tab n br) (hko : σ.arr (a + 1004) = tab (n + 1) ko)
    (hop : σ.arr (a + 1007) = tab A op) (hsn : σ.arr (a + 1013) = tab n sn)
    (hlen : σ.arr (a + 1014) = tab A len) (hnm : σ.arr (a + 1015) = tab A nm)
    (hc : σ.arr (a + 1016) = tab n fun _ => 0) (hf : σ.arr (a + 1017) = tab n fun _ => 0)
    (hp : σ.arr (a + 1018) = tab n fun _ => 0)
    (hl : ∀ i, 1100 ≤ i → i < 1111 → a + i ∉ σ.live)
    (hcap : σ.used + 16 * B + 6 * A + S + 2 < 2 ^ w)
    (hmono : Monotone ko) (hkoA : ko n ≤ A) (hopA : ∀ j < A, op j < A)
    (hlenA : ∀ i < A, len i ≤ A) (hnmS : ∀ i < A, nm i ≤ S) (hsnB : ∀ v < n, sn v ≤ B)
    (hBn : n < B) (hAB : A < B) (hw : 7 * B + n + 3 * A + S + 3 < 2 ^ w) :
    WP w (workP t a) (fun c τ => c ≤ 120 * n + 83 * A + 42 * B + 7 * S + 130 ∧
      τ.arr (a + 1016) = (tab n fun v => if v < n ∧ br v ≠ 0 then
        chF n B br sn ko op len (mrF A len nm) v else 0) ∧
      τ.arr (a + 1017) = (tab n fun v => if v < n ∧ br v ≠ 0 then
        flagOf (cntK br (chF n B br sn ko op len (mrF A len nm)) n)
          (chF n B br sn ko op len (mrF A len nm)) v else 0) ∧
      τ.arr (a + 1018) = (tab n fun v => if v < n ∧ br v ≠ 0 then
        pc (cntK br (chF n B br sn ko op len (mrF A len nm)) n)
          (chF n B br sn ko op len (mrF A len nm) v) else 0) ∧
      τ.var (t + 1800) = numF br (cntK br (chF n B br sn ko op len (mrF A len nm)) n)
        (chF n B br sn ko op len (mrF A len nm)) n ∧
      τ.var (t + 1835) = pc (cntK br (chF n B br sn ko op len (mrF A len nm)) n) n ∧
      Ext (win t 1800 2000) (AsC a) [] 0 σ τ) σ := by
  have hl0 := hl 1100 (by omega) (by omega)
  refine denseRank2Prog_wp (m := A) (N := A) (K₁ := A + 1) (K₂ := S + 1) (k₁ := len) (k₂ := nm)
    (fun i hi => ⟨hi, by have := hlenA i hi; omega, by have := hnmS i hi; omega⟩) (by omega)
    (by omega) (by omega) (by omega) (by simp) (by simp) (by simp) (by omega)
    (fun A' hA' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA'
      rcases hA' with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hl0, hl 1101 (by omega) (by omega), hl 1102 (by omega) (by omega),
        hl 1103 (by omega) (by omega), hl 1104 (by omega) (by omega),
        hl 1105 (by omega) (by omega)])
    hA hA1 hS1 hlen hnm fun τ hR => ?_
  have e1 : ∀ x, x < t + 1900 ∨ t + 1911 < x → τ.var x = σ.var x := fun x hx =>
    hR.keeps.var x (by unfold ScanVars; omega)
  have f1 : ∀ B', B' < a + 1100 ∨ a + 1105 < B' → τ.arr B' = σ.arr B' :=
    fun B' b => hR.keeps.arr B' (by omega)
  have hmB : ∀ i < A, mrF A len nm i < B := fun i hi =>
    ((rankBy_lt_length (List.mem_range.2 hi)).trans_eq List.length_range).trans hAB
  refine (mid_wp (σ := τ) (A := A) (B := B) (mr := mrF A len nm) (br := br) (len := len)
    (ko := ko) (op := op) (sn := sn)
    (by rw [e1 _ (by omega), hn]) (by rw [e1 _ (by omega), h1]) (by rw [e1 _ (by omega), hB])
    (by rw [e1 _ (by omega), hB5]) (by rw [e1 _ (by omega), hB4]) (by rw [e1 _ (by omega), hz])
    (by rw [f1 _ (by omega), hbr]) (by rw [f1 _ (by omega), hko]) (by rw [f1 _ (by omega), hop])
    (by rw [f1 _ (by omega), hsn]) (by rw [f1 _ (by omega), hlen]) hR.rk
    (by rw [f1 _ (by omega), hc]) (by rw [f1 _ (by omega), hf]) (by rw [f1 _ (by omega), hp])
    (fun i h₁ h₂ => by rw [hR.live]; simp [hl i (by omega) h₂]; omega)
    (by rw [hR.used]; omega) hmono hkoA hopA hmB hsnB hBn (by omega)).mono
    fun c τ' ⟨hc', a16, a17, a18, v1800, v1835, X⟩ => ?_
  have h100 : (τ'.arr (a + 1100)).length = A := by
    rw [X.arr _ (by unfold AsM; omega), hR.rk, length_tab]
  have X' := ext_of_ranked (As := AsC a) hR
    (X.mono (fun x h => h) fun B' h => by unfold AsM at h; unfold AsC; omega)
    (fun x h => by unfold ScanVars at h; simp only [win]; omega)
    (fun B' h => by unfold AsC; omega) hl0 h100
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, X'⟩
  · simp [a16]
  · simp [a17]
  · simp [a18]
  · simp [v1800]
  · simp [v1835]

end GraphLinear.KernelMachine.ColPasses
