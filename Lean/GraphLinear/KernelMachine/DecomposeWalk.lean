import GraphLinear.KernelMachine.Decompose
import GraphLinear.Routines.Keeps
import GraphLinear.Structured.ForLoop

/-!
# The decomposition on the machine: the walk along a suppressed path

`walk t a act` follows the traversal of the core graph from the dart `(wv, ww)` (variables
`t + 1070`, `t + 1071`) through the vertices of core degree two: while the current vertex `ww`
has core degree two it runs the action `act`, finds the other core neighbour of `ww` by a scan of
its row (`scan`, the function `nextCore`) and moves on. It reads the constants one, zero and two
(`t + 4`, `t + 1003`, `t + 1004`), the incidence lists (arrays `a + 2`, `a + 3`) and the core
degrees (array `a + 1000`), and uses the variables `t + 1070, …, t + 1086`.

`walk_wp`: from the dart `y` of a traversal that passes `N` vertices of core degree two, the walk
runs `act` at the steps `0, …, N - 1` (at the head of the arc `i` of the traversal) and stops
with the arc `N` in `(wv, ww)`; step `i` costs the action plus `11 |R w| + 15` operations for the
vertex `w` it leaves.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Machine Decomp HEGraph Kernel Routines

namespace Decompose

variable {w : ℕ}

/-- One round of the scan of the row of `ww`: the entry `x` at the position `s + i` replaces
`nx` when it lies in the core and differs from `wv`. -/
def scanRound (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 1080) (t + 1075) (t + 1078)) <|
    .seq (.load (t + 1081) (a + 2) (t + 1080)) <|
    .seq (.load (t + 1082) (a + 1000) (t + 1081)) <|
    .seq (.alu .lt (t + 1083) (t + 1003) (t + 1082)) <|
    .seq (.alu .eq (t + 1084) (t + 1081) (t + 1070)) <|
    .seq (.alu .lt (t + 1085) (t + 1084) (t + 1083)) <|
    .ite (t + 1085) (.alu .add (t + 1072) (t + 1081) (t + 1003)) .skip

/-- The scan of the row of `ww` for its core neighbour other than `wv` (into `nx`). -/
def scan (t a : ℕ) : Stmt :=
  .seq (.load (t + 1075) (a + 3) (t + 1071)) <|
    .seq (.alu .add (t + 1086) (t + 1071) (t + 4)) <|
    .seq (.load (t + 1076) (a + 3) (t + 1086)) <|
    .seq (.alu .sub (t + 1077) (t + 1076) (t + 1075)) <|
    forLoop (t + 1078) (t + 1077) (t + 1079) (t + 4) (scanRound t a)

/-- One step of the walk: the action, the scan, the move to the next dart and the test of its
head. -/
def walkStep (t a : ℕ) (act : Stmt) : Stmt :=
  .seq act <| .seq (scan t a) <| .seq (.alu .add (t + 1070) (t + 1071) (t + 1003)) <|
    .seq (.alu .add (t + 1071) (t + 1072) (t + 1003)) <|
    .seq (.load (t + 1073) (a + 1000) (t + 1071)) (.alu .eq (t + 1074) (t + 1073) (t + 1004))

/-- **The walk** from the dart `(wv, ww)` through the vertices of core degree two, with the
action `act` at each of them. -/
def walk (t a : ℕ) (act : Stmt) : Stmt :=
  .seq (.load (t + 1073) (a + 1000) (t + 1071)) <|
    .seq (.alu .eq (t + 1074) (t + 1073) (t + 1004)) <| .loop (t + 1074) (walkStep t a act)

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj]

/-- The facts that the walks read: the constants one, zero and two, the incidence lists of the
rows `R` and the core degrees. -/
structure WEnv (t a n : ℕ) (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ)
    (ρ : HState) : Prop where
  one : ρ.var (t + 4) = 1
  zero : ρ.var (t + 1003) = 0
  two : ρ.var (t + 1004) = 2
  offs : ρ.arr (a + 3) = tab (n + 1) (Peel.ofs R)
  rows : ∀ v < n, ∀ j < (R v).length, (ρ.arr (a + 2))[Peel.ofs R v + j]? = (R v)[j]?
  cd : ρ.arr (a + 1000) = List.ofFn (coreDeg G)

/-- The facts that the walks read survive a run that keeps them. -/
theorem WEnv.of_keeps {t a : ℕ} {R : ℕ → List ℕ} {V A : ℕ → Prop} {ρ ρ' : HState}
    (h : WEnv t a n G R ρ) (hK : Keeps V A ρ ρ') (hV1 : ¬ V (t + 4)) (hV2 : ¬ V (t + 1003))
    (hV3 : ¬ V (t + 1004)) (hA2 : ¬ A (a + 2)) (hA3 : ¬ A (a + 3)) (hA4 : ¬ A (a + 1000)) :
    WEnv t a n G R ρ' :=
  ⟨by rw [hK.var _ hV1, h.one], by rw [hK.var _ hV2, h.zero], by rw [hK.var _ hV3, h.two],
    by rw [hK.arr _ hA3, h.offs], by rw [hK.arr _ hA2]; exact h.rows, by rw [hK.arr _ hA4, h.cd]⟩

/-- Reading the core degrees. -/
theorem getD_ofFn_coreDeg (v : Fin n) : (List.ofFn (coreDeg G))[v.val]?.getD 0 = coreDeg G v := by
  simp

/-- An entry of the incidence lists. -/
theorem rows_getD {t a : ℕ} {R : ℕ → List ℕ} {ρ : HState} (h : WEnv t a n G R ρ) {v j : ℕ}
    (hv : v < n) (hj : j < (R v).length) :
    Peel.ofs R v + j < (ρ.arr (a + 2)).length ∧
      (ρ.arr (a + 2))[Peel.ofs R v + j]?.getD 0 = (R v)[j] := by
  have e := h.rows v hv j hj
  rw [List.getElem?_eq_getElem hj] at e
  refine ⟨?_, by rw [e]; rfl⟩
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at e
  exact absurd e (by simp)

variable {R : ℕ → List ℕ}

/-- **One round of the scan.** -/
theorem scanRound_wp {t a k : ℕ} (hG : Peel.IsRowsOf G R) (hw : n + Peel.ofs R n + 2 < 2 ^ w)
    {ρ : HState} (hE : WEnv t a n G R ρ) (y : (coreGraph G).Dart) (h2 : coreDeg G y.snd = 2)
    (hv : ρ.var (t + 1070) = y.fst.val) (hs : ρ.var (t + 1075) = Peel.ofs R y.snd.val)
    (hk : k < (R y.snd.val).length) (hi : ρ.var (t + 1078) = k) {nx0 : ℕ}
    (hnx : ρ.var (t + 1072) = if ((coreHE G).arcSeq y 1).snd.val ∈ (R y.snd.val).take k
      then ((coreHE G).arcSeq y 1).snd.val else nx0) :
    WP w (scanRound t a) (fun c ρ' => c ≤ 8 ∧
      ρ'.var (t + 1072) = (if ((coreHE G).arcSeq y 1).snd.val ∈ (R y.snd.val).take (k + 1)
        then ((coreHE G).arcSeq y 1).snd.val else nx0) ∧
      (∀ x, ¬ (t + 1072 = x ∨ t + 1080 ≤ x ∧ x < t + 1086) → ρ'.var x = ρ.var x) ∧
      ρ'.arr = ρ.arr ∧ ρ'.live = ρ.live ∧ ρ'.inp = ρ.inp ∧ ρ'.out = ρ.out ∧
      ρ'.tape = ρ.tape ∧ ρ'.head = ρ.head) ρ := by
  set W := y.snd.val with hW
  have hWn : W < n := y.snd.2
  obtain ⟨hNlt, hNx⟩ := rows_getD hE hWn hk
  have hxR : (R W)[k] ∈ R W := List.getElem_mem hk
  obtain ⟨x, hx⟩ : ∃ x, (R W)[k] = x := ⟨_, rfl⟩
  rw [hx] at hNx hxR
  obtain ⟨hxn, -⟩ := ((hG y.snd).2 x).1 hxR
  have hcd : (ρ.arr (a + 1000))[x]?.getD 0 = ext0 (coreDeg G) x := by
    rw [hE.cd]
    simp only [ext0, hxn, ↓reduceDIte]
    exact getD_ofFn_coreDeg ⟨x, hxn⟩
  have hcdlen : x < (ρ.arr (a + 1000)).length := by rw [hE.cd, List.length_ofFn]; exact hxn
  have hiff : (ext0 (coreDeg G) x ≠ 0 ∧ x ≠ y.fst.val) ↔
      x = ((coreHE G).arcSeq y 1).snd.val := by
    rw [← mem_filter_nextCore_iff hG y h2 x]
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨hxR, h⟩, fun h => h.2⟩
  have htake : (R W).take (k + 1) = (R W).take k ++ [x] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, hx]
  have hcdw : ext0 (coreDeg G) x < 2 ^ w := by
    simp only [ext0, hxn, ↓reduceDIte]
    have := (coreGraph G).degree_lt_card_verts ⟨x, hxn⟩
    simp only [Fintype.card_fin] at this
    exact lt_of_lt_of_le (by unfold coreDeg; exact this) (by omega)
  have hofs : Peel.ofs R W + k < Peel.ofs R n := Peel.ofs_add_lt hk hWn
  by_cases hxe : x = ((coreHE G).arcSeq y 1).snd.val
  · obtain ⟨hc1, hc2⟩ := hiff.2 hxe
    have hpos : 0 < ext0 (coreDeg G) x := Nat.pos_of_ne_zero hc1
    wp_simp [scanRound, hs, hi, hNx, hcd, hNlt, hcdlen, hv, hE.zero, hc2, hpos,
      Nat.zero_lt_one, Nat.lt_irrefl, one_ne_zero]
    constructorm* _ ∧ _
    all_goals first
      | omega
      | (intro z hz; split_ifs <;> first | rfl | omega)
      | (rw [htake]; simp [hxe])
  · have hc : ¬ (ext0 (coreDeg G) x ≠ 0 ∧ x ≠ y.fst.val) := fun h => hxe (hiff.1 h)
    have hb : (if (if x = y.fst.val then 1 else 0) < (if 0 < ext0 (coreDeg G) x then 1 else 0)
        then 1 else 0) = 0 := by
      by_cases h1 : x = y.fst.val
      · simp only [h1, ↓reduceIte]; split_ifs <;> omega
      · have : ext0 (coreDeg G) x = 0 := by by_contra h'; exact hc ⟨h', h1⟩
        simp [h1, this]
    wp_simp [scanRound, hs, hi, hNx, hcd, hNlt, hcdlen, hv, hE.zero, hb]
    constructorm* _ ∧ _
    all_goals first
      | omega
      | (split_ifs <;> omega)
      | (intro z hz; split_ifs <;> first | rfl | omega)
      | (rw [htake, hnx]
         simp only [List.mem_append, List.mem_singleton]
         by_cases hm : ((coreHE G).arcSeq y 1).snd.val ∈ (R W).take k
         · simp [hm]
         · simp [hm, Ne.symm hxe])

/-- **The scan** of the row of `ww` finds the head of the next arc of the traversal in at most
`11 |R ww| + 7` operations; it changes only the variables `nx` and `t + 1075, …, t + 1086`. -/
theorem scan_wp {t a : ℕ} (hG : Peel.IsRowsOf G R) (hw : n + Peel.ofs R n + 2 < 2 ^ w)
    {ρ : HState} (hE : WEnv t a n G R ρ) (y : (coreGraph G).Dart) (h2 : coreDeg G y.snd = 2)
    (hv : ρ.var (t + 1070) = y.fst.val) (hww : ρ.var (t + 1071) = y.snd.val) :
    WP w (scan t a) (fun c ρ' => c ≤ 11 * (R y.snd.val).length + 7 ∧
      ρ'.var (t + 1072) = ((coreHE G).arcSeq y 1).snd.val ∧
      (∀ x, ¬ (t + 1072 = x ∨ t + 1075 ≤ x ∧ x < t + 1087) → ρ'.var x = ρ.var x) ∧
      ρ'.arr = ρ.arr ∧ ρ'.live = ρ.live ∧ ρ'.inp = ρ.inp ∧ ρ'.out = ρ.out ∧
      ρ'.tape = ρ.tape ∧ ρ'.head = ρ.head) ρ := by
  set W := y.snd.val with hW
  have hWn : W < n := y.snd.2
  have hO1 : (ρ.arr (a + 3))[W]?.getD 0 = Peel.ofs R W := by rw [hE.offs, getD_tab _ (by omega)]
  have hO2 : (ρ.arr (a + 3))[W + 1]?.getD 0 = Peel.ofs R (W + 1) := by
    rw [hE.offs, getD_tab _ (by omega)]
  have hOlen : (ρ.arr (a + 3)).length = n + 1 := by rw [hE.offs, length_tab]
  have hd : Peel.ofs R (W + 1) - Peel.ofs R W = (R W).length := by rw [Peel.ofs_succ]; omega
  have hle : (R W).length ≤ Peel.ofs R n := Peel.length_le_ofs hWn
  have hpn : Peel.ofs R (W + 1) ≤ Peel.ofs R n := Peel.ofs_mono R hWn
  rw [scan]
  wp_simp [hww, hE.one, hO1, hO2, hOlen, hd]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  set ρ₁ := (((ρ.setVar (t + 1075) (Peel.ofs R W)).setVar (t + 1086) (W + 1)).setVar (t + 1076)
    (Peel.ofs R (W + 1))).setVar (t + 1077) (R W).length with hρ₁
  set w' := ((coreHE G).arcSeq y 1).snd.val with hw'
  set nx0 := ρ.var (t + 1072) with hnx0
  have hw'R : w' ∈ R W := by
    have := (mem_filter_nextCore_iff hG y h2 w').2 rfl
    exact (List.mem_filter.1 this).1
  refine forLoop_wp_const (R W).length (fun k ρ' =>
      (∀ x, ¬ (t + 1072 = x ∨ t + 1078 ≤ x ∧ x < t + 1086) → ρ'.var x = ρ₁.var x) ∧
      ρ'.arr = ρ₁.arr ∧ ρ'.live = ρ₁.live ∧ ρ'.inp = ρ₁.inp ∧ ρ'.out = ρ₁.out ∧
      ρ'.tape = ρ₁.tape ∧ ρ'.head = ρ₁.head ∧
      ρ'.var (t + 1072) = if w' ∈ (R W).take k then w' else nx0) 8
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [scanRound, Stmt.Assigns]) (by simp [scanRound, Stmt.Assigns])
    (by simp [scanRound, Stmt.Assigns]) (by simp [hρ₁]) (by simp [hρ₁, hE.one]) (by omega)
    (fun k ρ' v ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ => ⟨fun x hx => by
      simp only [HState.setVar_apply]; split_ifs <;> first | omega | exact q1 x hx,
      q2, q3, q4, q5, q6, q7, by simpa using q8⟩)
    (fun k ρ' v ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ => ⟨fun x hx => by
      simp only [HState.setVar_apply]; split_ifs <;> first | omega | exact q1 x hx,
      q2, q3, q4, q5, q6, q7, by simpa using q8⟩)
    ⟨fun x _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [hρ₁, hnx0]⟩
    (fun k ρ' hk ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ hi _ _ => ?_) (fun c ρ' hc hP _ _ _ _ => ?_)
  · have hE' : WEnv t a n G R ρ' :=
      ⟨by rw [q1 _ (by omega)]; simp [hρ₁, hE.one], by rw [q1 _ (by omega)]; simp [hρ₁, hE.zero],
        by rw [q1 _ (by omega)]; simp [hρ₁, hE.two], by rw [q2]; simp [hρ₁, hE.offs],
        by rw [q2]; simpa [hρ₁] using hE.rows, by rw [q2]; simp [hρ₁, hE.cd]⟩
    refine (scanRound_wp hG hw hE' y h2 (by rw [q1 _ (by omega)]; simp [hρ₁, hv])
      (by rw [q1 _ (by omega), hρ₁]; simp [hW]) hk hi q8).mono
      fun c ρ'' ⟨hc, hnx, hvar, harr, hlive, hinp, hout, htape, hhead⟩ => ⟨hc, ?_⟩
    refine ⟨fun x hx => by rw [hvar x (by omega), q1 x hx], by rw [harr, q2], by rw [hlive, q3],
      by rw [hinp, q4], by rw [hout, q5], by rw [htape, q6], by rw [hhead, q7], hnx⟩
  · obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hP
    refine ⟨by omega, ?_, fun x hx => ?_, by rw [q2, hρ₁]; simp, by rw [q3, hρ₁]; simp,
      by rw [q4, hρ₁]; simp, by rw [q5, hρ₁]; simp, by rw [q6, hρ₁]; simp,
      by rw [q7, hρ₁]; simp⟩
    · rw [q8, List.take_length]
      simp [hw'R]
    · rw [q1 x (by omega)]
      simp only [hρ₁, HState.setVar_apply]
      split_ifs <;> first | rfl | omega

/-- **The walk.** From the dart `y` of a traversal whose arcs `0, …, N - 1` have heads of core
degree two and whose arc `N` has a head of another core degree, the walk runs the action at the
steps `0, …, N - 1` and stops with the arc `N` in `(wv, ww)`. The action may not change the
constants, the variables of the walk and the arrays it reads, and costs at most `cA`; the
invariant `J` of the action may only depend on the state outside the variables of the walk. -/
theorem walk_wp {t a : ℕ} {act : Stmt} (hG : Peel.IsRowsOf G R)
    (hw : n + Peel.ofs R n + 2 < 2 ^ w) (cA : ℕ) (J : ℕ → HState → Prop)
    (y : (coreGraph G).Dart) (N : ℕ)
    (hN1 : ∀ i < N, coreDeg G ((coreHE G).arcSeq y i).snd = 2)
    (hN2 : coreDeg G ((coreHE G).arcSeq y N).snd ≠ 2)
    (hAs : ∀ x, act.Assigns x → x ≠ t + 4 ∧ x ≠ t + 1003 ∧ x ≠ t + 1004 ∧
      ¬ (t + 1070 ≤ x ∧ x < t + 1087))
    (hWr : ∀ B, act.Writes B → B ≠ a + 2 ∧ B ≠ a + 3 ∧ B ≠ a + 1000)
    (hJ : ∀ i (ρ ρ' : HState), J i ρ → (∀ x, ¬ (t + 1070 ≤ x ∧ x < t + 1087) →
      ρ'.var x = ρ.var x) → ρ'.arr = ρ.arr → ρ'.live = ρ.live → ρ'.inp = ρ.inp →
      ρ'.out = ρ.out → ρ'.tape = ρ.tape → ρ'.head = ρ.head → J i ρ')
    (hact : ∀ i < N, ∀ ρ, J i ρ → WEnv t a n G R ρ →
      ρ.var (t + 1070) = ((coreHE G).arcSeq y i).fst.val →
      ρ.var (t + 1071) = ((coreHE G).arcSeq y i).snd.val →
      WP w act (fun c ρ' => c ≤ cA ∧ J (i + 1) ρ') ρ)
    {ρ : HState} (hE : WEnv t a n G R ρ) (hv : ρ.var (t + 1070) = y.fst.val)
    (hww : ρ.var (t + 1071) = y.snd.val) (h0 : J 0 ρ) :
    WP w (walk t a act) (fun c ρ' =>
      c ≤ ∑ i ∈ range N, (cA + 11 * (R ((coreHE G).arcSeq y i).snd.val).length + 15) + 3 ∧
      J N ρ' ∧ WEnv t a n G R ρ' ∧
      ρ'.var (t + 1070) = ((coreHE G).arcSeq y N).fst.val ∧
      ρ'.var (t + 1071) = ((coreHE G).arcSeq y N).snd.val) ρ := by
  have hcdl : (ρ.arr (a + 1000)).length = n := by rw [hE.cd, List.length_ofFn]
  have hcd0 : (ρ.arr (a + 1000))[y.snd.val]?.getD 0 = coreDeg G y.snd := by
    rw [hE.cd]; exact getD_ofFn_coreDeg _
  have hdw : ∀ v : Fin n, coreDeg G v < 2 ^ w := fun v => by
    have := (coreGraph G).degree_lt_card_verts v
    simp only [Fintype.card_fin] at this
    exact lt_of_lt_of_le (by unfold coreDeg; exact this) (by omega)
  rw [walk]
  wp_simp [hww, hcd0, hcdl, hE.two]
  refine ⟨y.snd.2, by split_ifs <;> omega, ?_⟩
  set ρ₀ := (ρ.setVar (t + 1073) (coreDeg G y.snd)).setVar (t + 1074)
    (if coreDeg G y.snd = 2 then 1 else 0) with hρ₀
  have hflag : ∀ i ≤ N, (if coreDeg G ((coreHE G).arcSeq y i).snd = 2 then 1 else 0) =
      if i < N then 1 else 0 := by
    intro i hi
    rcases Nat.lt_or_ge i N with h | h
    · simp [hN1 i h, h]
    · obtain rfl : i = N := by omega
      simp [hN2]
  refine wp_loop_count_le N (fun i ρ' => WEnv t a n G R ρ' ∧ J i ρ' ∧
      ρ'.var (t + 1070) = ((coreHE G).arcSeq y i).fst.val ∧
      ρ'.var (t + 1071) = ((coreHE G).arcSeq y i).snd.val ∧
      ρ'.var (t + 1074) = if i < N then 1 else 0)
    (fun i => cA + 11 * (R ((coreHE G).arcSeq y i).snd.val).length + 14)
    (fun i ρ' hi ⟨_, _, _, _, hf⟩ => by rw [hf]; split_ifs <;> simp <;> omega)
    (fun i ρ' hi ⟨hE', hJ', hv', hw', _⟩ => ?_) (fun c ρ' hc ⟨hE', hJ', hv', hw', _⟩ => ?_) ?_
  · -- one step
    rw [walkStep, wp_seq]
    refine ((hact i hi ρ' hJ' hE' hv' hw').frame').mono fun c₁ ρ₁ ⟨⟨hc₁, hJ₁⟩, hf₁⟩ => ?_
    have hK₁ : ∀ x, x = t + 4 ∨ x = t + 1003 ∨ x = t + 1004 ∨ (t + 1070 ≤ x ∧ x < t + 1087) →
        ρ₁.var x = ρ'.var x := fun x hx => hf₁.var x fun h => by
      have := hAs x h; omega
    have hA₁ : ∀ B, B = a + 2 ∨ B = a + 3 ∨ B = a + 1000 → ρ₁.arr B = ρ'.arr B :=
      fun B hB => hf₁.arr B fun h => by have := hWr B h; omega
    have hE₁ : WEnv t a n G R ρ₁ :=
      ⟨by rw [hK₁ _ (by omega), hE'.one], by rw [hK₁ _ (by omega), hE'.zero],
        by rw [hK₁ _ (by omega), hE'.two], by rw [hA₁ _ (by omega), hE'.offs],
        by rw [hA₁ _ (by omega)]; exact hE'.rows, by rw [hA₁ _ (by omega), hE'.cd]⟩
    have hv₁ : ρ₁.var (t + 1070) = ((coreHE G).arcSeq y i).fst.val := by
      rw [hK₁ _ (by omega), hv']
    have hw₁ : ρ₁.var (t + 1071) = ((coreHE G).arcSeq y i).snd.val := by
      rw [hK₁ _ (by omega), hw']
    rw [wp_seq]
    refine (scan_wp hG hw hE₁ ((coreHE G).arcSeq y i) (hN1 i hi) hv₁ hw₁).mono
      fun c₂ ρ₂ ⟨hc₂, hnx, hvar, harr, hlive, hinp, hout, htape, hhead⟩ => ?_
    have hnext : ((coreHE G).arcSeq ((coreHE G).arcSeq y i) 1) =
        (coreHE G).arcSeq y (i + 1) := rfl
    have hfst : ((coreHE G).arcSeq y (i + 1)).fst = ((coreHE G).arcSeq y i).snd :=
      (coreHE G).vtx_arcSeq_succ y i
    rw [hnext] at hnx
    have hcdl₂ : (ρ₂.arr (a + 1000)).length = n := by rw [harr, hE₁.cd, List.length_ofFn]
    have hcd₂ : (ρ₂.arr (a + 1000))[((coreHE G).arcSeq y (i + 1)).snd.val]?.getD 0 =
        coreDeg G ((coreHE G).arcSeq y (i + 1)).snd := by
      rw [harr, hE₁.cd]; exact getD_ofFn_coreDeg _
    have h0₂ : ρ₂.var (t + 1003) = 0 := by rw [hvar _ (by omega), hE₁.zero]
    have h2₂ : ρ₂.var (t + 1004) = 2 := by rw [hvar _ (by omega), hE₁.two]
    have hw₂ : ρ₂.var (t + 1071) = ((coreHE G).arcSeq y i).snd.val := by
      rw [hvar _ (by omega), hw₁]
    have h1₂ : ρ₂.var (t + 4) = 1 := by rw [hvar _ (by omega), hE₁.one]
    wp_simp [hw₂, hnx, h0₂, h2₂, hcd₂, hcdl₂]
    refine ⟨by omega, by omega, ((coreHE G).arcSeq y (i + 1)).snd.2, by split_ifs <;> omega,
      by omega, ?_, ?_, by rw [hfst], hflag (i + 1) (by omega)⟩
    · exact ⟨by simp [h1₂], by simp [h0₂], by simp [h2₂], by simp [harr, hE₁.offs],
        by simpa [harr] using hE₁.rows, by simp [harr, hE₁.cd]⟩
    · refine hJ (i + 1) ρ₁ _ hJ₁ (fun x hx => ?_) (by simp [harr]) (by simp [hlive])
        (by simp [hinp]) (by simp [hout]) (by simp [htape]) (by simp [hhead])
      simp only [HState.setVar_apply]
      split_ifs <;> first | omega | exact hvar x (by omega)
  · -- the start
    refine ⟨⟨by simp [hρ₀, hE.one], by simp [hρ₀, hE.zero], by simp [hρ₀, hE.two],
      by simp [hρ₀, hE.offs], by simpa [hρ₀] using hE.rows, by simp [hρ₀, hE.cd]⟩,
      hJ 0 ρ ρ₀ h0 (fun x hx => ?_) rfl rfl rfl rfl rfl rfl, by simp [hρ₀, hv],
      by simp [hρ₀, hww], ?_⟩
    · simp only [hρ₀, HState.setVar_apply]
      split_ifs <;> omega
    · have := hflag 0 (Nat.zero_le _)
      simp only [hρ₀, HState.setVar_apply, ↓reduceIte, arcSeq_zero] at this ⊢
      exact this
  · -- the exit
    refine ⟨?_, hJ', hE', hv', hw'⟩
    have hs : ∑ i ∈ range N, (cA + 11 * (R ((coreHE G).arcSeq y i).snd.val).length + 14 + 1) =
        ∑ i ∈ range N, (cA + 11 * (R ((coreHE G).arcSeq y i).snd.val).length + 15) :=
      sum_congr rfl fun _ _ => rfl
    omega

/-! ### The walk along a kernel arc -/

/-- A sum over the first `N` indices is the sum of the list of their values. -/
theorem sum_range_eq_sum_map (f : ℕ → ℕ) : ∀ N, ∑ i ∈ range N, f i = ((List.range N).map f).sum
  | 0 => rfl
  | N + 1 => by
    rw [sum_range_succ, sum_range_eq_sum_map f N, List.range_succ, List.map_append,
      List.sum_append]
    simp

/-- The traversal from the dart of a kernel arc passes the internal vertices of its suppressed
path, all of core degree two, and ends at its head, of another core degree. -/
theorem arc_walk_facts (h : KHalf G) :
    (∀ i < (coreHE G).suppressLen h.1, coreDeg G ((coreHE G).arcSeq h.1 i).snd = 2) ∧
      coreDeg G ((coreHE G).arcSeq h.1 ((coreHE G).suppressLen h.1)).snd ≠ 2 ∧
      (interior G h).map Fin.val = (List.range ((coreHE G).suppressLen h.1)).map
        fun i => ((coreHE G).arcSeq h.1 i).snd.val := by
  obtain ⟨x, hx⟩ := h
  have hs := (coreHE G).suppressLen_spec ((coreHE G).reaches_of_kept hx)
  have hcore : ∀ i, ((coreHE G).arcSeq x i).snd ∈ core G := fun i =>
    ((coreHE G).arcSeq x i).adj.2.2
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · show coreDeg G ((coreHE G).arcSeq x i).snd = 2
    have := hs.2 i hi
    rw [coreHE_head, kept_iff_of_mem_core G (hcore i)] at this
    omega
  · have := hs.1
    rwa [coreHE_head, kept_iff_of_mem_core G (hcore _)] at this
  · rw [Kernel.interior, HEGraph.suppressInterior, List.map_map]
    rfl

/-- The cost of the walk along a kernel arc, as a sum over its internal vertices. -/
theorem sum_walk_eq (h : KHalf G) (f : ℕ → ℕ) :
    ∑ i ∈ range ((coreHE G).suppressLen h.1), f ((coreHE G).arcSeq h.1 i).snd.val =
      (((interior G h).map Fin.val).map f).sum := by
  rw [(arc_walk_facts h).2.2, List.map_map, sum_range_eq_sum_map]
  rfl

end Decompose

end GraphLinear.KernelMachine
