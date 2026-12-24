import GraphLinear.Routines.Keeps
import GraphLinear.Structured.Loops

/-!
# Preorder traversals with an explicit stack

`dfsProg T one CH EN STK OUT` writes into the array `OUT`, from the position in the variable
`T + 1`, the preorder traversal of the tree at the vertex in the variable `T`, for children lists
given by a flat array `CH` and a table of block ends `EN`: the children of `v` are the entries of
`CH` at the positions `EN[v], …, EN[v + 1] - 1`, visited in this order. The vertices waiting to
be written are kept on a stack in the array `STK` (top last); a popped vertex is written and its
children are pushed in reverse order.

The traversal is any function `Tr` with `Tr v = v :: (K v).flatMap Tr` on a set of vertices
closed under children (`dfsProg_wp`); the invariant is `written ++ (stack.reverse.flatMap Tr) =
Tr r`, and the cost is paid from the potential `16 R - 6 |stack|` of the `R` vertices still to be
written: at most `16 |Tr r| + 4` operations.
-/

namespace GraphLinear.KernelMachine

open Structured Routines

namespace CycDfs

theorem take_set_succ {l : List ℕ} {i x : ℕ} (h : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  refine List.ext_getElem (by simp [List.length_take]; omega) fun j h₁ h₂ => ?_
  simp only [List.length_take, List.length_set] at h₁
  rw [List.getElem_take, List.getElem_set]
  by_cases hj : j < i
  · simp only [show i ≠ j by omega, ↓reduceIte]
    rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
  · simp only [show i = j by omega, ↓reduceIte]
    rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
    simp

theorem take_set_of_le {l : List ℕ} {i j x : ℕ} (h : j ≤ i) : (l.set i x).take j = l.take j := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  simp only [List.length_take, List.length_set] at h₁
  rw [List.getElem_take, List.getElem_take, List.getElem_set]
  simp only [show i ≠ k by omega, ↓reduceIte]

theorem take_take_of_le {l : List ℕ} {i j : ℕ} (h : j ≤ i) : (l.take i).take j = l.take j := by
  rw [List.take_take, Nat.min_eq_left h]

theorem length_le_flatMap {Tr : ℕ → List ℕ} :
    ∀ l : List ℕ, (∀ v ∈ l, Tr v ≠ []) → l.length ≤ (l.flatMap Tr).length
  | [], _ => le_rfl
  | v :: l, hT => by
    have h1 := length_le_flatMap l fun x hx => hT x (by simp [hx])
    have h2 : 0 < (Tr v).length := List.length_pos_iff.2 (hT v (by simp))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

end CycDfs

open CycDfs

/-- One round of pushing children: `i := i - 1; STK[sp] := CH[i]; sp := sp + 1`, and the flag
`EN[v] < i` (variables: `sp` at `T + 2`, `i` at `T + 4`, the block start at `T + 5`). -/
def pushRound (T one CH STK : ℕ) : Stmt :=
  .seq (.alu .sub (T + 4) (T + 4) one) <| .seq (.load (T + 6) CH (T + 4)) <|
  .seq (.store STK (T + 2) (T + 6)) <| .seq (.alu .add (T + 2) (T + 2) one)
    (.alu .lt (T + 7) (T + 5) (T + 4))

/-- One round of the traversal: pop `v`, write it at the position `p` (`T + 1`), and push its
children in reverse order. -/
def popRound (T one CH EN STK OUT : ℕ) : Stmt :=
  .seq (.alu .sub (T + 2) (T + 2) one) <| .seq (.load (T + 3) STK (T + 2)) <|
  .seq (.store OUT (T + 1) (T + 3)) <| .seq (.alu .add (T + 1) (T + 1) one) <|
  .seq (.alu .add (T + 8) (T + 3) one) <| .seq (.load (T + 4) EN (T + 8)) <|
  .seq (.load (T + 5) EN (T + 3)) <| .seq (.alu .lt (T + 7) (T + 5) (T + 4)) <|
    .loop (T + 7) (pushRound T one CH STK)

/-- **The preorder traversal** of the tree at the vertex in `T`, written into `OUT` from the
position in `T + 1` (variables `T + 1, …, T + 8`). -/
def dfsProg (T one CH EN STK OUT : ℕ) : Stmt :=
  .seq (.const (T + 2) 0) <| .seq (.store STK (T + 2) T) <|
  .seq (.alu .add (T + 2) (T + 2) one) <| .loop (T + 2) (popRound T one CH EN STK OUT)

variable {w : ℕ}

/-- The children lists in a flat array with a table of block ends. -/
structure ChildTab (K : ℕ → List ℕ) (L E : List ℕ) (D : ℕ → Prop) : Prop where
  /-- Every vertex of `D` has a block. -/
  lt : ∀ v, D v → v + 1 < E.length
  /-- The block ends increase. -/
  le : ∀ v, D v → E[v]?.getD 0 ≤ E[v + 1]?.getD 0
  /-- The blocks lie inside the flat array. -/
  le_len : ∀ v, D v → E[v + 1]?.getD 0 ≤ L.length
  /-- The block of `v` lists its children. -/
  blk : ∀ v, D v → K v = (L.drop (E[v]?.getD 0)).take (E[v + 1]?.getD 0 - E[v]?.getD 0)
  /-- `D` is closed under children. -/
  closed : ∀ v, D v → ∀ c ∈ K v, D c

/-- The inner loop pushes the children of `v` in reverse order. -/
theorem pushLoop_wp {T one CH STK : ℕ} {L Q : List ℕ} {b e : ℕ} {σ : HState}
    (hd : STK ≠ CH) (hone : one < T ∨ T + 8 < one) (h1 : σ.var one = 1)
    (hL : σ.arr CH = L) (hbe : b ≤ e) (heL : e ≤ L.length)
    (hb : σ.var (T + 5) = b) (hi : σ.var (T + 4) = e) (hsp : σ.var (T + 2) = Q.length)
    (hS : (σ.arr STK).take Q.length = Q) (hcap : Q.length + (e - b) ≤ (σ.arr STK).length)
    (hf : σ.var (T + 7) = if b < e then 1 else 0) (hw : (σ.arr STK).length + 1 < 2 ^ w)
    (hwL : L.length < 2 ^ w) :
    WP w (.loop (T + 7) (pushRound T one CH STK)) (fun c τ =>
      c = 6 * (e - b) + 1 ∧ τ.var (T + 2) = Q.length + (e - b) ∧
      (τ.arr STK).take (Q.length + (e - b)) = Q ++ ((L.drop b).take (e - b)).reverse ∧
      (τ.arr STK).length = (σ.arr STK).length ∧
      Keeps (fun x => x = T + 2 ∨ x = T + 4 ∨ x = T + 6 ∨ x = T + 7) (· = STK) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set N := e - b
  set LS := (σ.arr STK).length
  have hone' : one ≠ T + 2 ∧ one ≠ T + 4 ∧ one ≠ T + 5 ∧ one ≠ T + 6 ∧ one ≠ T + 7 := by
    omega
  refine (wp_loop_count_const N (fun j ρ => ρ.var (T + 4) = e - j ∧
      ρ.var (T + 2) = Q.length + j ∧
      (ρ.arr STK).take (Q.length + j) = Q ++ ((L.drop (e - j)).take j).reverse ∧
      (ρ.arr STK).length = LS ∧ ρ.var (T + 7) = (if j < N then 1 else 0) ∧
      Keeps (fun x => x = T + 2 ∨ x = T + 4 ∨ x = T + 6 ∨ x = T + 7) (· = STK) σ ρ ∧
      ρ.live = σ.live ∧ ρ.used = σ.used) 5 ?_ ?_ ?_ ?_)
  · rintro j ρ hj ⟨-, -, -, -, hf', -⟩
    rw [hf']
    split_ifs <;> simp <;> omega
  · rintro j ρ hj ⟨hi', hsp', hS', hlen', -, hK, hlive, hused⟩
    have hb' : ρ.var (T + 5) = b := by rw [hK.var _ (by omega), hb]
    have h1' : ρ.var one = 1 := by rw [hK.var _ (by omega), h1]
    have hL' : ρ.arr CH = L := by rw [hK.arr _ (Ne.symm hd), hL]
    have hidx : e - j - 1 < L.length := by omega
    wp_simp [pushRound, hi', hsp', hb', h1', hL', hone'.1, hone'.2.1, hone'.2.2.1,
      hone'.2.2.2.1, hone'.2.2.2.2, hd]
    refine ⟨by omega, hidx, by omega, by omega, by split_ifs <;> omega, by omega, by omega, ?_,
      by simp [hlen'], ?_, ?_, by simp [hlive], ?_⟩
    · rw [show Q.length + (j + 1) = Q.length + j + 1 by omega,
        take_set_succ (by omega), hS']
      rw [List.append_assoc]
      congr 1
      have e1 : e - (j + 1) = e - j - 1 := by omega
      rw [e1]
      have hdrop : L.drop (e - j - 1) = L[e - j - 1] :: L.drop (e - j) := by
        rw [List.drop_eq_getElem_cons hidx]
        congr 2
        omega
      rw [hdrop, List.take_succ_cons, List.reverse_cons]
      simp [List.getElem?_eq_getElem hidx]
    · simp only [show e - j - 1 = e - (j + 1) by omega]
      split_ifs <;> first | rfl | omega
    · exact ((hK.setVar (by omega) _).setVar (by omega) _ |>.setArr rfl _ |>.setVar
        (by omega) _ |>.setVar (by omega) _)
    · rw [HState.used_setArr _ (by simp)]
      simp [hused]
  · rintro τ ⟨hi', hsp', hS', hlen', -, hK, hlive, hused⟩
    refine ⟨by ring, hsp', ?_, hlen', hK, hlive, hused⟩
    rw [hS', show e - N = b by omega]
  · refine ⟨hi.trans (by simp), by simp [hsp], by simp [hS], rfl, ?_, Keeps.refl σ, rfl, rfl⟩
    rw [hf]
    simp [N]

/-- **The contract of the preorder traversal**: the traversal `Tr r` of the root `r` is written
after the prefix `A` of `OUT`, in at most `16 |Tr r| + 4` operations. -/
theorem dfsProg_wp {T one CH EN STK OUT : ℕ} {K Tr : ℕ → List ℕ} {D : ℕ → Prop}
    {L E A : List ℕ} {r : ℕ} {σ : HState}
    (hK : ChildTab K L E D) (hTr : ∀ v, D v → Tr v = v :: (K v).flatMap Tr) (hr : D r)
    (hSC : STK ≠ CH) (hSE : STK ≠ EN) (hOC : OUT ≠ CH) (hOE : OUT ≠ EN) (hSO : STK ≠ OUT)
    (hone : one < T ∨ T + 8 < one) (h1 : σ.var one = 1)
    (hL : σ.arr CH = L) (hE : σ.arr EN = E) (hroot : σ.var T = r)
    (hp : σ.var (T + 1) = A.length) (hA : (σ.arr OUT).take A.length = A)
    (hOUT : A.length + (Tr r).length ≤ (σ.arr OUT).length)
    (hSTK : (Tr r).length ≤ (σ.arr STK).length)
    (hw : L.length + E.length + (σ.arr OUT).length + (σ.arr STK).length + 1 < 2 ^ w) :
    WP w (dfsProg T one CH EN STK OUT) (fun c τ => c ≤ 16 * (Tr r).length + 4 ∧
      τ.var (T + 1) = A.length + (Tr r).length ∧
      (τ.arr OUT).take (A.length + (Tr r).length) = A ++ Tr r ∧
      (τ.arr OUT).length = (σ.arr OUT).length ∧
      Keeps (fun x => T + 1 ≤ x ∧ x ≤ T + 8) (fun B => B = STK ∨ B = OUT) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set LO := (σ.arr OUT).length
  set LS := (σ.arr STK).length
  set R := (Tr r).length
  have hne : ∀ v, D v → Tr v ≠ [] := fun v hv => by rw [hTr v hv]; simp
  have hR1 : 1 ≤ R := List.length_pos_iff.2 (hne r hr)
  have hone' : one ≠ T + 1 ∧ one ≠ T + 2 ∧ one ≠ T + 3 ∧ one ≠ T + 8 ∧ one ≠ T + 4 ∧
      one ≠ T + 5 ∧ one ≠ T + 7 := by omega
  -- the invariant of the outer loop
  let I : HState → Prop := fun ρ => ∃ wr Q : List ℕ,
    ρ.var (T + 1) = A.length + wr.length ∧
    (ρ.arr OUT).take (A.length + wr.length) = A ++ wr ∧ (ρ.arr OUT).length = LO ∧
    ρ.var (T + 2) = Q.length ∧ (ρ.arr STK).take Q.length = Q.reverse ∧
    (ρ.arr STK).length = LS ∧ wr ++ Q.flatMap Tr = Tr r ∧ (∀ s ∈ Q, D s) ∧
    ρ.arr CH = L ∧ ρ.arr EN = E ∧ ρ.var one = 1
  let Φ : HState → ℕ := fun ρ =>
    10 * (A.length + R - ρ.var (T + 1)) + 6 * (A.length + R - ρ.var (T + 1) - ρ.var (T + 2))
  have hstep : ∀ ρ, I ρ → ρ.var (T + 2) ≠ 0 →
      WP w (popRound T one CH EN STK OUT) (fun k ρ' => I ρ' ∧ k + 1 + Φ ρ' ≤ Φ ρ) ρ := by
    rintro ρ ⟨wr, Q, hp', hA', hLO, hsp, hS, hLS, hinv, hD, hL', hE', h1'⟩ hsp0
    obtain ⟨v, Q', rfl⟩ : ∃ v Q', Q = v :: Q' := by
      cases Q with
      | nil => simp at hsp; exact absurd hsp hsp0
      | cons v Q' => exact ⟨v, Q', rfl⟩
    have hv := hD v (by simp)
    have hTv := hTr v hv
    have hlenR : R = wr.length + (Tr v).length + (Q'.flatMap Tr).length := by
      simp only [R, ← hinv]; simp; omega
    have hTvl : (Tr v).length = 1 + ((K v).flatMap Tr).length := by rw [hTv]; simp; omega
    have hKD : ∀ c ∈ K v, D c := hK.closed v hv
    have hKl := length_le_flatMap (K v) fun c hc => hne c (hKD c hc)
    have hQl := length_le_flatMap Q' fun c hc => hne c (hD c (by simp [hc]))
    have hvE := hK.lt v hv
    have hbe := hK.le v hv
    have heL := hK.le_len v hv
    have hKlen : (K v).length = E[v + 1]?.getD 0 - E[v]?.getD 0 := by
      rw [hK.blk v hv, List.length_take, List.length_drop]; omega
    have hsp' : ρ.var (T + 2) = Q'.length + 1 := by rw [hsp]; simp
    have hvS : (ρ.arr STK)[Q'.length]?.getD 0 = v := by
      have h := congrArg (fun l => l[Q'.length]?) hS
      simp only [List.length_cons, List.reverse_cons] at h
      rw [List.getElem?_take_of_lt (by omega)] at h
      rw [h]; simp
    wp_simp [popRound, hsp', h1', hone'.1, hone'.2.1, hone'.2.2.1, hone'.2.2.2, Nat.add_sub_cancel,
      hvS, hp', hE', hOC, hOE.symm, hSO]
    have hvw : v + 1 < 2 ^ w := by omega
    refine ⟨by omega, by omega, by omega, by omega, hvw, hvE, by omega, by split_ifs <;> omega, ?_⟩
    have hSv : (ρ.arr STK).take Q'.length = Q'.reverse := by
      rw [← take_take_of_le (Nat.le_succ _), show Q'.length.succ = (v :: Q').length from rfl, hS]
      simp
    refine (pushLoop_wp (Q := Q'.reverse) (L := L) (b := E[v]?.getD 0) (e := E[v + 1]?.getD 0)
      hSC hone (by simp [h1', hone']) (by simp [hL', hOC.symm])
      hbe heL (by simp) (by simp) (by simp) (by simp [hSO, hSv]) ?_ (by simp) ?_ (by omega)).mono ?_
    · simp only [List.length_reverse, HState.setVar_arr, HState.setArr_arr, hSO, ↓reduceIte]
      omega
    · simp only [HState.setVar_arr, HState.setArr_arr, hSO, ↓reduceIte]
      omega
    rintro c σ' ⟨hc, hsp2, hS2, hlen2, hK2, hlive2, hused2⟩
    simp only [HState.setVar_arr, HState.setArr_arr, hSO, ↓reduceIte, HState.setVar_live,
      HState.setArr_live, HState.used_setVar, List.length_reverse] at hsp2 hS2 hlen2 hlive2 hused2
    have hp2 : σ'.var (T + 1) = A.length + wr.length + 1 := by
      rw [hK2.var _ (by omega)]; simp
    have hO2 : σ'.arr OUT = (ρ.arr OUT).set (A.length + wr.length) v := by
      rw [hK2.arr _ (Ne.symm hSO)]; simp
    refine ⟨⟨wr ++ [v], K v ++ Q', by simp [hp2]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_⟩
    · rw [hO2, List.length_append, List.length_singleton, ← Nat.add_assoc,
        take_set_succ (by omega), hA']
      simp
    · rw [hO2, List.length_set, hLO]
    · rw [hsp2]; simp [hKlen]; omega
    · rw [List.length_append, Nat.add_comm (K v).length, hKlen, hS2, ← hK.blk v hv]
      simp
    · rw [hlen2, hLS]
    · rw [← hinv, List.flatMap_cons, hTv]; simp
    · intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hKD s hs
      · exact hD s (by simp [hs])
    · rw [hK2.arr _ (Ne.symm hSC)]; simp [hOC.symm, hL']
    · rw [hK2.arr _ (Ne.symm hSE)]; simp [hOE.symm, hE']
    · rw [hK2.var _ (by omega)]; simp [hone', h1']
    · simp only [Φ, hp', hsp, hp2, hsp2]
      simp only [List.length_cons, hc]
      omega
  have hcore : WP w (dfsProg T one CH EN STK OUT) (fun c τ => c ≤ 16 * R + 4 ∧
      τ.var (T + 1) = A.length + R ∧ (τ.arr OUT).take (A.length + R) = A ++ Tr r ∧
      (τ.arr OUT).length = LO) σ := by
    have hS0 : 0 < LS := by omega
    wp_simp [dfsProg, hroot, h1, hone']
    refine ⟨hS0, by omega, ?_⟩
    refine (wp_loop_potential I Φ hstep ⟨[], [r], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩).mono
      ?_
    · simp [hp]
    · simp [hSO.symm, hA]
    · simp [hSO.symm]; rfl
    · simp
    · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte, List.length_singleton,
        List.reverse_singleton]
      rw [show (1 : ℕ) = 0 + 1 from rfl, take_set_succ hS0]
      simp
    · simp; rfl
    · simp
    · simpa using hr
    · simp [hSC.symm, hL]
    · simp [hSE.symm, hE]
    · simp [hone', h1]
    · rintro c τ ⟨⟨wr, Q, hp', hA', hLO, hsp, -, -, hinv, -⟩, hsp0, hc⟩
      have hQ : Q = [] := List.length_eq_zero_iff.1 (by rw [← hsp, hsp0])
      subst hQ
      simp only [List.flatMap_nil, List.append_nil] at hinv
      subst hinv
      refine ⟨?_, hp', hA', hLO⟩
      simp only [Φ, HState.setVar_apply] at hc
      simp at hc
      omega
  refine ((hcore.frame').used_frame fun B _ => by
    simp [dfsProg, popRound, pushRound, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hp', hA', hLO⟩, hf⟩, hu⟩ => ⟨hc, hp', hA', hLO, hf.keeps (fun x hx => ?_)
      (fun B hB => ?_) (by simp [dfsProg, popRound, pushRound, Stmt.Reads])
      (by simp [dfsProg, popRound, pushRound, Stmt.Prints])
      (by simp [dfsProg, popRound, pushRound, Stmt.Moves]), hf.live, hu⟩
  · simp only [dfsProg, popRound, pushRound, Stmt.Assigns, false_or] at hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  · simp only [dfsProg, popRound, pushRound, Stmt.Writes] at hB
    tauto

end GraphLinear.KernelMachine
