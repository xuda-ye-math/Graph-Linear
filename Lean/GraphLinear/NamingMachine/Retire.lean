import GraphLinear.NamingMachine.RetireCells
import GraphLinear.NamingMachine.ContractsSend
import GraphLinear.Structured.ForLoop

/-!
# The retirement of the batch on the word RAM

Algorithm batches, `Send(S)`, first pass (`retireImpl`): for the current cells `j < jcut` (the
cells scanned by the prefix) the test `2^r |C| ≤ N` selects the cells of the batch; every
vertex `x` of such a cell leaves the unused set (`um[x] := 0`) and its degree
`off[x + 1] - off[x]` is added to `D`; then `|U| -= |S|` and the flag says whether
`N ≤ 32 |U ∖ S|`, i.e. whether `Send` goes on (`retireImpl_spec`). At most
`13 jcut + 11 |S| + 10` operations.
-/

namespace GraphLinear.NamingMachine

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open scoped Classical

/-- One vertex of an eligible cell: `x := QV[s + k]` (`s` in `v + 43`, `k` in `v + 47`),
`um[x] := 0` (the zero in `v + 50`) and `D += off[x + 1] - off[x]` (`D` in `v + 40`). -/
def retireVert (t a v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 49) (v + 43) (v + 47)) <| .seq (.load (v + 49) (d + 25) (v + 49)) <|
  .seq (.store (d + 23) (v + 49) (v + 50)) <| .seq (.load (v + 51) (a + 3) (v + 49)) <|
  .seq (.alu .add (v + 52) (v + 49) (t + 4)) <| .seq (.load (v + 52) (a + 3) (v + 52)) <|
  .seq (.alu .sub (v + 52) (v + 52) (v + 51)) (.alu .add (v + 40) (v + 40) (v + 52))

/-- The current cell `j` (in `v + 41`): its start `s = QO[j]`, its length
`QO[j + 1] - QO[j]` and the test `N < 2^r |C|`; the vertices of an eligible cell. -/
def retireCell (t a v d : ℕ) : Stmt :=
  .seq (.load (v + 43) (d + 26) (v + 41)) <| .seq (.alu .add (v + 44) (v + 41) (t + 4)) <|
  .seq (.load (v + 44) (d + 26) (v + 44)) <| .seq (.alu .sub (v + 45) (v + 44) (v + 43)) <|
  .seq (.alu .mul (v + 46) (v + 38) (v + 45)) <| .seq (.alu .lt (v + 46) (v + 20) (v + 46)) <|
  .ite (v + 46) .skip (forLoop (v + 47) (v + 45) (v + 48) (t + 4) (retireVert t a v d))

/-- **The retirement of the batch**: `D := 0`; the cells `j < jcut` (`jcut` in `v + 35`);
`|U| -= |S|` (`|S|` in `v + 36`); the flag `v + 4 := 1 - [32 |U| < N]`. -/
def retireImpl (t a v d : ℕ) : Stmt :=
  .seq (.const (v + 40) 0) <| .seq (.const (v + 50) 0) <|
  .seq (forLoop (v + 41) (v + 35) (v + 42) (t + 4) (retireCell t a v d)) <|
  .seq (.alu .sub (v + 24) (v + 24) (v + 36)) <| .seq (.const (v + 53) 32) <|
  .seq (.alu .mul (v + 53) (v + 53) (v + 24)) <| .seq (.alu .lt (v + 53) (v + 53) (v + 20)) <|
  .alu .sub (v + 4) (t + 4) (v + 53)

namespace Retire

open PassBasics RetireCells

variable {w n : ℕ}

theorem words_sq (hw : Dense.Words w n) : 4 * (n * n) + 16 * n + 16 < 2 ^ w := by
  have := hw.2.1
  nlinarith

/-- The state of the retirement after the vertices `L`: `um` is the unused set without `L`,
`v + 40` their degree sum, `v + 50` zero, the other arrays and the variables outside
`v + 40, …, v + 59` those of `σ`. -/
structure RAt (v d : ℕ) (X : Graph n) (U : Finset (Fin n)) (σ : HState) (L : List (Fin n))
    (ρ : HState) : Prop where
  arr : ∀ B, B ≠ d + 23 → ρ.arr B = σ.arr B
  um : ρ.arr (d + 23) = List.ofFn fun x : Fin n => if x ∈ U ∧ x ∉ L then 1 else 0
  sum : ρ.var (v + 40) = (L.map (deg X)).sum
  zero : ρ.var (v + 50) = 0
  keep : ∀ y, y < v + 40 ∨ v + 60 ≤ y → ρ.var y = σ.var y

theorem RAt.setVar {v d : ℕ} {X : Graph n} {U : Finset (Fin n)} {σ ρ : HState}
    {L : List (Fin n)} (h : RAt v d X U σ L ρ) {x : ℕ} (h1 : v + 40 < x) (h2 : x < v + 60)
    (h3 : x ≠ v + 50) (y : ℕ) : RAt v d X U σ L (ρ.setVar x y) :=
  ⟨h.arr, h.um, by simp [show v + 40 ≠ x by omega, h.sum], by simp [Ne.symm h3, h.zero],
    fun z hz => by simp [show z ≠ x by omega, h.keep z hz]⟩

theorem vert_wp {t a v d s k : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {U : Finset (Fin n)} {σ ρ : HState} {L : List (Fin n)} {x : Fin n}
    (hsep : Dense.Sep t a v d) (hes : IsEdgeList X es) (hw : Dense.Words w n)
    (hoff : σ.arr (a + 3) = tab (n + 1) (Incidence.off (Incidence.half (Incidence.vals es))))
    (hR : RAt v d X U σ L ρ) (h43 : ρ.var (v + 43) = s) (h47 : ρ.var (v + 47) = k)
    (hone : ρ.var (t + 4) = 1) (hlt : s + k < (σ.arr (d + 25)).length)
    (hx : (σ.arr (d + 25))[s + k]?.getD 0 = x.val) (hsk : s + k ≤ n)
    (hD : (L.map (deg X)).sum + deg X x ≤ n * n) :
    WP w (retireVert t a v d) (fun c ρ' => c ≤ 8 ∧ RAt v d X U σ (L ++ [x]) ρ' ∧
      ρ'.var (v + 43) = s) ρ := by
  obtain ⟨hs1, hs2⟩ := hsep
  have hW := words_sq hw
  have h25 : ρ.arr (d + 25) = σ.arr (d + 25) := hR.arr _ (by omega)
  have h3 : ρ.arr (a + 3) = σ.arr (a + 3) := hR.arr _ (by omega)
  have ha3 : a + 3 ≠ d + 23 := by omega
  have g0 := getD_tab (Incidence.off (Incidence.half (Incidence.vals es)))
    (show x.val < n + 1 by omega)
  have g1 := getD_tab (Incidence.off (Incidence.half (Incidence.vals es)))
    (show x.val + 1 < n + 1 by omega)
  have hdeg := off_succ_sub hes x
  have hle := off_succ_le (es := es) x.isLt
  have e49 : t + 4 ≠ v + 49 := by omega
  have e51 : t + 4 ≠ v + 51 := by omega
  wp_simp [retireVert, h43, h47, hone, h25, h3, hoff, hlt, hx, hR.um, hR.zero, hR.sum, g0, g1,
    ha3, e49, e51]
  simp only [hdeg]
  refine ⟨by omega, by simp, by simp, by omega, by simp, by omega, by omega, le_rfl,
    ⟨fun B hB => by simp [hB, hR.arr B hB], ?_, by simp, by simp [hR.zero], fun y hy => ?_⟩⟩
  · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte]
    rw [ofFn_set]
    congr 1
    funext y
    by_cases hy : y = x <;> simp [hy]
  · simp only [HState.setVar_apply, HState.setArr_var]
    split_ifs <;> first | omega | exact hR.keep y hy

theorem cell_wp {t a v d N r j : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {U : Finset (Fin n)} {σ ρ : HState} {ls : CellsL n}
    (hsep : Dense.Sep t a v d) (hes : IsEdgeList X es) (hw : Dense.Words w n)
    (hoff : σ.arr (a + 3) = tab (n + 1) (Incidence.off (Incidence.half (Incidence.vals es))))
    (hqo : (σ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls))
    (hqv : (σ.arr (d + 25)).take ls.flatten.length = cellVals ls)
    (hlenQV : (σ.arr (d + 25)).length = N) (hlenQO : (σ.arr (d + 26)).length = N + 1)
    (hN : N ≤ n) (hwf : WF ls)
    (h20 : σ.var (v + 20) = N) (h38 : σ.var (v + 38) = 2 ^ r) (hr : 2 ^ r ≤ N)
    (hR : RAt v d X U σ (pre N r ls j) ρ) (h41 : ρ.var (v + 41) = j) (hj : j < ls.length)
    (hone : ρ.var (t + 4) = 1) :
    WP w (retireCell t a v d) (fun c ρ' => c ≤ 11 * elen N r ls j + 10 ∧
      RAt v d X U σ (pre N r ls (j + 1)) ρ') ρ := by
  obtain ⟨hs1, hs2⟩ := id hsep
  have hW := words_sq hw
  obtain ⟨hlt0, hq0⟩ := qo_get hqo (j := j) hj.le
  obtain ⟨hlt1, hq1⟩ := qo_get hqo (j := j + 1) hj
  have hs := cellOffs_succ hj
  set C := ls.getD j [] with hC
  set s := cellOffs ls j with hs_def
  have hsk : ∀ k (hk : k < C.length), s + k < N ∧
      (σ.arr (d + 25))[s + k]?.getD 0 = (C[k]'hk).val := fun k hk => by
    obtain ⟨h1, h2⟩ := qv_get hqv hj hk (List.getElem?_eq_getElem hk)
    exact ⟨by omega, h2⟩
  have hCN : C.length ≤ N := by
    rcases Nat.eq_zero_or_pos C.length with h0 | hpos
    · omega
    · have := (hsk (C.length - 1) (by omega)).1
      omega
  have h26 : ρ.arr (d + 26) = σ.arr (d + 26) := hR.arr _ (by omega)
  have h20' : ρ.var (v + 20) = N := (hR.keep _ (by omega)).trans h20
  have h38' : ρ.var (v + 38) = 2 ^ r := (hR.keep _ (by omega)).trans h38
  have hmul : 2 ^ r * C.length ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
  have e43 : t + 4 ≠ v + 43 := by omega
  have hsub : s + C.length - s = C.length := by omega
  wp_simp [retireCell, h41, hone, h26, hlt0, hlt1, hq0, hq1, hs, hsub, h20', h38', e43]
  have hpre := pre_succ N r (ls := ls) hj
  rw [← hC] at hpre
  by_cases he : 2 ^ r * C.length ≤ N
  · have hne : ¬ N < 2 ^ r * C.length := by omega
    simp only [hne, ↓reduceIte, he] at hpre ⊢
    refine ⟨by omega, by omega, by omega, Nat.two_pow_pos w, ?_⟩
    have hR6 := (((((hR.setVar (x := v + 43) (by omega) (by omega) (by omega) s).setVar
      (x := v + 44) (by omega) (by omega) (by omega) (j + 1)).setVar (x := v + 44) (by omega)
      (by omega) (by omega) (s + C.length)).setVar (x := v + 45) (by omega) (by omega)
      (by omega) C.length).setVar (x := v + 46) (by omega) (by omega) (by omega)
      (2 ^ r * C.length)).setVar (x := v + 46) (by omega) (by omega) (by omega) 0
    refine forLoop_wp_const C.length (fun k ρ' => RAt v d X U σ (pre N r ls j ++ C.take k) ρ' ∧
        ρ'.var (v + 43) = s) 8
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [retireVert, Stmt.Assigns]) (by simp [retireVert, Stmt.Assigns])
      (by simp [retireVert, Stmt.Assigns]; omega)
      (by simp) (by simp only [HState.setVar_apply]; split_ifs <;> omega)
      (by omega)
      (fun k ρ' y ⟨h1, h2⟩ => ⟨h1.setVar (by omega) (by omega) (by omega) y, by simp [h2]⟩)
      (fun k ρ' y ⟨h1, h2⟩ => ⟨h1.setVar (by omega) (by omega) (by omega) y, by simp [h2]⟩)
      ⟨by simpa using hR6, by simp⟩ (fun k ρ' hk ⟨h1, h2⟩ hkv _ hone' => ?_)
      (fun c ρ' hc ⟨h1, _⟩ _ _ _ _ => ⟨?_, ?_⟩)
    · obtain ⟨hlt, hx⟩ := hsk k hk
      have htk : C.take (k + 1) = C.take k ++ [C[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk]
        rfl
      have hsl : List.Sublist (pre N r ls j ++ C.take (k + 1)) (pre N r ls (j + 1)) := by
        rw [hpre]
        exact (List.take_sublist _ _).append_left _
      have hD := sum_deg_le X ((nodup_pre hwf N r (j + 1)).sublist hsl)
      rw [htk] at hD
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at hD
      refine (vert_wp hsep hes hw hoff h1 h2 hkv hone' (by omega) hx (by omega)
        (by simp only [List.map_append, List.sum_append]; omega)).mono
        fun c ρ'' ⟨hc, hR', h43'⟩ => ⟨hc, ?_, h43'⟩
      rwa [List.append_assoc, ← htk] at hR'
    · simp only [elen, ← hC, he, ↓reduceIte]
      omega
    · rwa [List.take_of_length_le le_rfl, ← hpre] at h1
  · have hne : N < 2 ^ r * C.length := by omega
    simp only [hne, ↓reduceIte, he] at hpre ⊢
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    simp only [one_ne_zero, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    rw [hpre, List.append_nil]
    exact (((((hR.setVar (x := v + 43) (by omega) (by omega) (by omega) s).setVar
      (x := v + 44) (by omega) (by omega) (by omega) (j + 1)).setVar (x := v + 44) (by omega)
      (by omega) (by omega) (s + C.length)).setVar (x := v + 45) (by omega) (by omega)
      (by omega) C.length).setVar (x := v + 46) (by omega) (by omega) (by omega)
      (2 ^ r * C.length)).setVar (x := v + 46) (by omega) (by omega) (by omega) 1

open Naming in
theorem retire_core {w t a v d n r N h r' : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {W : Finset (Fin n)} {st : Naming.State n} {ls : CellsL n} {S : Naming.Cells n}
    {σ : HState} (hI : Ins w t a v d n X es r σ) (hB : BCtx v d N σ) (hst : StAtL v d st ls σ)
    (hInv : Naming.Inv W st) (hN : N ≤ n) (hS : prefixCells N h r' st.Q = some S)
    (hP : PrefAt v N r' ls S σ) :
    WP w (retireImpl t a v d) (fun c τ => c ≤ 20 * (ls.length + Naming.size S + 2) ∧
      τ.var (v + 4) = (if (Naming.send X N st.U S).isSome then 1 else 0) ∧
      τ.arr (d + 23) =
        (List.ofFn fun x : Fin n => if x ∈ st.U \ Naming.verts S then 1 else 0) ∧
      τ.var (v + 24) = #(st.U \ Naming.verts S) ∧
      τ.var (v + 40) = ∑ x ∈ Naming.verts S, deg X x) σ := by
  obtain ⟨hs1, hs2⟩ := id hI.sep
  have hW := words_sq hI.words
  set jcut := σ.var (v + 35) with hjcut
  have hcut : jcut ≤ ls.length := hP.cut
  have hSeq : S = toCells (eligibleL N r' (ls.take jcut)) := hP.batch
  have hr := two_pow_le_of_prefix hS
  have hsize : Naming.size S = (pre N r' ls jcut).length := by rw [hSeq]; exact size_eq hst.wf
  have hverts : Naming.verts S = (pre N r' ls jcut).toFinset := by rw [hSeq]; exact verts_eq
  have hsub : Naming.verts S ⊆ st.U := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := Naming.mem_verts.1 hx
    exact (Naming.prefixCells_isBatch hInv hS).cells C hC hxC
  have hcard : #(st.U \ Naming.verts S) = #st.U - Naming.size S := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, hverts,
      List.toFinset_card_of_nodup (nodup_pre hst.wf N r' jcut), hsize]
  have hUn : #st.U ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hone : σ.var (t + 4) = 1 := hI.rows.var_one
  have hflat := length_flatten_le hst.qv
  have hlsN : ls.length ≤ N := by
    have := congrArg List.length hst.qo
    simp only [List.length_take, length_tab, hB.lenQO] at this
    omega
  rw [retireImpl, wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq]
  have h0 : RAt v d X st.U σ (pre N r' ls 0) ((σ.setVar (v + 40) 0).setVar (v + 50) 0) :=
    ⟨fun B _ => by simp, by simp [pre_zero, hst.um], by simp [pre_zero], by simp,
      fun y hy => by simp [show y ≠ v + 40 by omega, show y ≠ v + 50 by omega]⟩
  refine forLoop_wp jcut (fun j ρ => RAt v d X st.U σ (pre N r' ls j) ρ)
    (fun j => 11 * elen N r' ls j + 10)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [retireCell, retireVert, forLoop, Stmt.Assigns])
    (by simp [retireCell, retireVert, forLoop, Stmt.Assigns])
    (by simp [retireCell, retireVert, forLoop, Stmt.Assigns]; omega)
    (by simp [hjcut]) (by simp only [HState.setVar_apply]; split_ifs <;> omega) (by omega)
    (fun k ρ y hR => hR.setVar (by omega) (by omega) (by omega) y)
    (fun k ρ y hR => hR.setVar (by omega) (by omega) (by omega) y) h0
    (fun j ρ hj hR hjv _ hone' => cell_wp hI.sep hI.edges hI.words hI.rows.offs hst.qo hst.qv
      hB.lenQV hB.lenQO hN hst.wf hB.vn hP.pr hr hR hjv (by omega) hone') ?_
  intro c ρ hc hR _ _ _ _
  have hsum := length_pre N r' (ls := ls) hcut
  have hcost : ∑ k ∈ range jcut, (11 * elen N r' ls k + 10 + 3) =
      11 * (pre N r' ls jcut).length + 13 * jcut := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hsum]
    simp
    ring
  have h24 : ρ.var (v + 24) = #st.U := (hR.keep _ (by omega)).trans hst.nu
  have h36 : ρ.var (v + 36) = Naming.size S := (hR.keep _ (by omega)).trans hP.size
  have h20 : ρ.var (v + 20) = N := (hR.keep _ (by omega)).trans hB.vn
  have h4 : ρ.var (t + 4) = 1 := (hR.keep _ (by omega)).trans hone
  have e53 : t + 4 ≠ v + 53 := by omega
  have e24 : t + 4 ≠ v + 24 := by omega
  wp_simp [h24, h36, h20, h4, e53, e24]
  have hsend : (Naming.send X N st.U S).isSome = true ↔
      ¬ 32 * (#st.U - Naming.size S) < N := by
    rw [← hcard, ← Naming.send_eq_none_iff, Option.isSome_iff_ne_none]
  have h32 : 32 * n < 2 ^ w := by nlinarith [sq_nonneg ((n : ℤ) - 2)]
  have h10 : 10000000000 < 2 ^ w := hI.words.1
  refine ⟨by omega, by omega, by omega, by split_ifs <;> omega, by split_ifs <;> omega,
    by rw [hcost] at hc; omega, ?_, ?_, by rw [hcard], ?_⟩
  · by_cases hA : 32 * (#st.U - Naming.size S) < N <;> simp [hA, hsend]
  · rw [hR.um]
    congr 1
    funext x
    simp [hverts]
  · rw [hR.sum, hSeq]
    exact (sum_verts_eq X hst.wf).symm

end Retire

/-- **The retirement of the batch** meets its contract. -/
theorem retireImpl_spec : RetireSpec retireImpl := by
  intro w t a v d n r N h r' X es W st ls S σ hI hB hst hInv hN hS hP
  obtain ⟨hs1, hs2⟩ := id hI.sep
  refine (PassBasics.wp_frm (Retire.retire_core hI hB hst hInv hN hS hP)
    (by simp [retireImpl, retireCell, retireVert, forLoop, PassBasics.NoScope])
    (fun A => by simp [retireImpl, retireCell, retireVert, forLoop, Stmt.Pushes])
    (fun x hx => ?_) (fun B hB => ?_)
    (by simp [retireImpl, retireCell, retireVert, forLoop, Stmt.Reads])
    (by simp [retireImpl, retireCell, retireVert, forLoop, Stmt.Prints])
    (by simp [retireImpl, retireCell, retireVert, forLoop, Stmt.Moves])).mono
    fun c τ ⟨hq, hf⟩ => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2, hf⟩
  · simp only [retireImpl, retireCell, retireVert, forLoop, Stmt.Assigns, false_or,
      or_assoc] at hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      omega
  · simp only [retireImpl, retireCell, retireVert, forLoop, Stmt.Writes] at hB
    simpa using hB

end GraphLinear.NamingMachine
