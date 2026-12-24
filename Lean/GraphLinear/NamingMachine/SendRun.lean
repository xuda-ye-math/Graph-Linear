import GraphLinear.NamingMachine.SendScan
import GraphLinear.Refine.Cost

/-!
# The send on the word RAM

Algorithm batches, `Send(S)`, as the written code `Procs.send`: the retirement of the batch with
the test of the remaining unused vertices, and on success the scan, the sorts, the ranks and the
new cells (`scan_wp`). `send_spec`: the contract `SendSpec` of the send holds for every family of
routines with their contracts (`Contracts`) when the lists of the send are linked to the library
(`SendLinks`). The count is at most `50 nq + 50 |S| + 161 #S + 468 D + 315` with `#S ≤ nq` cells
in the batch, so at most `500 (nq + sendWork X S)`; at most `44 D + 16 #S + 17` cells are
allocated at a time, with `D ≤ 2 m` and `#S ≤ n`.
-/

namespace GraphLinear.NamingMachine

open Finset Input Structured Structured.Incidence Routines GraphLinear.Refine
open SendFacts SendTail SendScan
open Naming (sendWork prefixCells)
open scoped Classical

variable {n : ℕ}

namespace SendRun

theorem take_length_take (l : List ℕ) (m : ℕ) : l.take (l.take m).length = l.take m := by
  rw [List.length_take]
  rcases le_total m l.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.take_of_length_le le_rfl, List.take_of_length_le h]

/-- The new cells written by the send are the ordered word classes of the remaining unused
vertices, as lists of vertices on the machine. -/
theorem stAtL_of_cellsOut (hL : SendLinks) {v d : ℕ} {X : Graph n}
    {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) {U : Finset (Fin n)} {Sl' : CellsL n}
    (hwf : WF Sl') {τ : HState}
    (hum : τ.arr (d + 23) = List.ofFn fun x : Fin n =>
      if x ∈ U \ Naming.verts (toCells Sl') then 1 else 0)
    (hnu : τ.var (v + 24) = #(U \ Naming.verts (toCells Sl')))
    (h : CellsOut v d n (recvL (rowsOf es) (inSet (U \ Naming.verts (toCells Sl')))
        (Sl'.map (·.map Fin.val)))
      (tab (recvL (rowsOf es) (inSet (U \ Naming.verts (toCells Sl')))
        (Sl'.map (·.map Fin.val))).length
        (lsRank (famL (rowsOf es) (inSet (U \ Naming.verts (toCells Sl')))
          (Sl'.map (·.map Fin.val))))) τ) :
    StAt v d ⟨U \ Naming.verts (toCells Sl'),
      Naming.wordClasses X (toCells Sl') (U \ Naming.verts (toCells Sl'))⟩ τ := by
  set R := rowsOf es
  set inU := inSet (U \ Naming.verts (toCells Sl'))
  set Sl := Sl'.map (·.map Fin.val)
  set RV := recvL R inU Sl with hRV
  obtain ⟨⟨cl, hcl, h25, hqv, hqo⟩, -⟩ := h
  have hcls : cl = classL R inU Sl := by
    rw [hcl, classL]
    congr 1
    refine List.map_congr_left fun k _ => List.filter_congr fun y hy => ?_
    rw [List.getD_eq_getElem?_getD, getD_tab _ (List.idxOf_lt_length_of_mem hy)]
  have hlt : ∀ l ∈ cl, ∀ y ∈ l, y < n := fun l hl y hy => by
    rw [hcl] at hl
    simp only [List.mem_filter, List.mem_map] at hl
    obtain ⟨⟨k, -, rfl⟩, -⟩ := hl
    exact (lt_of_mem_recvL (List.mem_filter.1 hy).1).1
  have hnd : cl.flatten.Nodup := by
    rw [hcl]; exact nodup_flatten_classes nodup_recvL _ _
  set ls' : CellsL n := cl.map finL with hls'
  have hvals : ls'.map (·.map Fin.val) = cl := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id cl]
    exact List.map_congr_left fun l hl => map_val_finL (hlt l hl)
  have hflat : ls'.flatten.map Fin.val = cl.flatten := by
    rw [List.map_flatten, hvals]
  refine ⟨ls', ⟨hum, hnu, ?_, ?_, by rw [h25, hls', List.length_map], ?_, ?_⟩⟩
  · show ls'.flatten.Nodup
    exact List.Nodup.of_map Fin.val (by rw [hflat]; exact hnd)
  · show ls'.map List.toFinset = _
    rw [← hL.classL_eq hes hwf U, ← hcls, hls', List.map_map]
    exact List.map_congr_left fun l hl => toFinset_finL (hlt l hl)
  · rw [cellVals, hflat]
    have e : ls'.flatten.length = cl.flatten.length := by
      rw [← hflat, List.length_map]
    rw [e, ← hqv, take_length_take]
  · rw [hls', List.length_map, hqo, ← hls']
    exact tab_congr fun i _ => by rw [cellOffs, hvals]

end SendRun

open SendRun

/-- **The contract of the send** from the contracts of its passes, the library routines
`sortIdxProg` (twice) and `listRankBody`, and the links of the send. -/
theorem send_spec (P : Procs) (hC : Contracts P) (hL : SendLinks) : SendSpec P.send := by
  intro w t a v d n r N h r' X es W st ls S σ hI hB hst hinv hWN hNn hseen hS hpre
  have hs2 := hI.sep.2
  rw [Procs.send, wp_seq]
  refine (hC.retire w t a v d n r N h r' X es W st ls S σ hI hB hst hinv hNn hS hpre).mono
    fun c₁ σ₁ ⟨hc₁, hfl₁, hum₁, hnu₁, hD₁, hF₁⟩ => ?_
  have hI₁ := hI.of_frm hF₁ (fun x hx => by simp only [RoutVar]; omega)
    (fun B hB => by simp only [RoutArr]; omega)
  have hB₁ := hB.of_frm hF₁ ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega⟩
  have hpre₁ := hpre.of_frm hF₁ fun i h1 h2 h => by omega
  have hv₁ : ∀ x, x ≠ v + 4 → x ≠ v + 24 → (x < v + 40 ∨ v + 60 ≤ x) → σ₁.var x = σ.var x :=
    fun x h1 h2 h3 => hF₁.ext.var x (by omega)
  have ha₁ : ∀ B, B ≠ d + 23 → σ₁.arr B = σ.arr B := fun B hB => hF₁.ext.arr B hB
  have hum : ∀ x : Fin n, x ∉ st.U → (σ₁.arr (d + 23))[x.val]? = some 0 := fun x hx => by
    rw [hum₁, List.getElem?_ofFn]
    simp [hx]
  -- the sizes
  have hlsN : ls.length ≤ N := by
    have e := congrArg List.length hst.qo
    rw [List.length_take, length_tab, hB.lenQO] at e
    omega
  have hSj : S.length ≤ σ.var (v + 35) := by
    rw [hpre.batch, length_toCells]; exact length_eligibleL_take_le _ _ _ _
  have hcut := hpre.cut
  have hDm : ∑ x ∈ Naming.verts S, deg X x ≤ 2 * es.length := by
    rw [hI.edges.length_eq, ← sum_deg_eq]
    exact sum_le_sum_of_subset (subset_univ _)
  have hcap := hI.cap
  have hsw : sendWork X S = 1 + Naming.size S + ∑ x ∈ Naming.verts S, deg X x := rfl
  by_cases hs : (Naming.send X N st.U S).isSome
  · refine wp_ite_of_ne (by rw [hfl₁]; simp [hs]) ?_
    have hSS : S = toCells (eligibleL N r' (ls.take (σ.var (v + 35)))) := hpre.batch
    have hwf' : WF (eligibleL N r' (ls.take (σ.var (v + 35)))) :=
      wf_eligibleL_take hst.wf N r' _
    refine (scan_wp (j := σ.var (v + 35)) (D := ∑ x ∈ Naming.verts S, deg X x)
      hC.scanPairs hC.buildFam hC.writeCells hL rfl rfl rfl
      ⟨hI₁.rows, hI₁.sep, hI₁.words, hI₁.edges⟩ hB₁.vn hpre₁
      (hv₁ _ (by omega) (by omega) (by omega)) hst.wf
      (by rw [hv₁ _ (by omega) (by omega) (by omega)]; exact hst.nq)
      (by rw [ha₁ _ (by omega)]; exact hst.qv) (by rw [ha₁ _ (by omega)]; exact hst.qo)
      hum₁ (by rw [ha₁ _ (by omega)]; exact hseen) hD₁ rfl
      ((card_le_card sdiff_subset).trans ((card_le_card hinv.subset).trans hWN)) hNn
      hB₁.lenQV hB₁.lenQO hI₁.scratch hI₁.dead
      (by rw [hF₁.ext.used]; have := hI.edges.length_eq; omega)).mono
      fun c₂ τ ⟨hc₂, hcells, hF₂⟩ => ?_
    have hv₂ : τ.var (v + 4) = σ₁.var (v + 4) := hF₂.ext.var _ (by simp only [ScanVar]; omega)
    have hv₂' : τ.var (v + 24) = σ₁.var (v + 24) :=
      hF₂.ext.var _ (by simp only [ScanVar]; omega)
    have ha₂ : τ.arr (d + 23) = σ₁.arr (d + 23) := hF₂.ext.arr _ (by simp only [ScanArr]; omega)
    refine ⟨by rw [hsw]; omega, by rw [hv₂, hfl₁], fun st' hst' => ?_, hcells.2,
      fun x hx => by rw [ha₂]; exact hum x hx, (hF₁.trans hF₂).mono (fun x hx => by
        simp only [ScanVar] at hx; omega) (fun B hB => by simp only [ScanArr] at hB; omega)⟩
    obtain ⟨-, hU', hQ'⟩ := Naming.send_eq_some_iff.1 hst'
    have hst'' : st' = ⟨st.U \ Naming.verts S, Naming.wordClasses X S (st.U \ Naming.verts S)⟩ :=
      Naming.State.ext hU' hQ'
    rw [hst'']
    have hcells' := hcells
    rw [hSS] at hcells' hum₁ hnu₁ ⊢
    exact stAtL_of_cellsOut hL hI.edges hwf' (by rw [ha₂]; exact hum₁) (by rw [hv₂']; exact hnu₁)
      hcells'
  · refine wp_ite_of_eq (by rw [hfl₁]; simp [hs]) ?_
    rw [wp_skip]
    refine ⟨by rw [hsw]; omega, hfl₁, fun st' hst' => by simp [hst'] at hs,
      by rw [ha₁ _ (by omega)]; exact hseen, hum, hF₁.mono (fun x hx => by omega)
        (fun B hB => by omega)⟩

end GraphLinear.NamingMachine
