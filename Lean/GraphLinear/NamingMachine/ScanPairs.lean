import GraphLinear.NamingMachine.ScanCell
import GraphLinear.NamingMachine.ContractsSend
import GraphLinear.Structured.Parse.Basic

/-!
# The scan of the rows of the batch on the word RAM

Algorithm batches, `Send(S)`, second pass (`scanPairsImpl`): over the current cells
`j < jcut`, the eligible ones (the batch `S`, with the batch index `i`), their senders and the
entries `y` of their rows with `um[y] = 1`: a new receiver gets `seen[y] := nr + 1`,
`RV[nr] := y`; every such entry gives `PL[np] := seen[y] - 1`, `PC[np] := i`. The result is the
list of incidences `incidL`, its receivers `recvL` and the local indices `pairLocs`
(`scanPairsImpl_spec`), in at most `14 jcut + 12 |S| + 17 D + 7` operations. The word bounds
`N ≤ n` and `nq ≤ N` of the contract keep the batch indices below `N`.
-/

namespace GraphLinear.NamingMachine

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open scoped Classical

namespace ScanPairs

open PassBasics ScanLists RetireCells

variable {w n : ℕ}

/-- The current cells fit in `QO`: with `N + 1` cells in `QO`, `nq ≤ N`. -/
theorem nq_le_of_qo {d N : ℕ} {ls : CellsL n} {σ : HState}
    (hl : (σ.arr (d + 26)).length = N + 1)
    (hqo : (σ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls)) :
    ls.length ≤ N := by
  have := congrArg List.length hqo
  simp only [List.length_take, length_tab, hl] at this
  omega

theorem core {t a v d N r' : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {U : Finset (Fin n)} {ls : CellsL n} {S : Naming.Cells n} {σ : HState}
    (hN : N ≤ n) (hlsN : ls.length ≤ N) (hI : Inner w t a v d n X es σ)
    (h20 : σ.var (v + 20) = N) (hP : PrefAt v N r' ls S σ) (hwf : WF ls)
    (hqv : (σ.arr (d + 25)).take ls.flatten.length = cellVals ls)
    (hqo : (σ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls))
    (hum : σ.arr (d + 23) =
      (List.ofFn fun x : Fin n => if x ∈ U \ Naming.verts S then 1 else 0))
    (h24 : σ.arr (d + 24) = List.replicate n 0)
    (h40 : σ.var (v + 40) = ∑ x ∈ Naming.verts S, deg X x)
    (h30 : ∀ i, 30 ≤ i → i ≤ 32 → (σ.arr (d + i)).length = σ.var (v + 40)) :
    WP w (scanPairsImpl t a v d) (fun c τ =>
      c ≤ 30 * (ls.length + Naming.size S + σ.var (v + 40) + 1) ∧
      SAt v d n σ (incidL (rowsOf es) (inSet (U \ Naming.verts S))
        (batchVals N r' ls (σ.var (v + 35)))) τ ∧
      τ.var (v + 43) = τ.var (v + 41) + 1) σ := by
  obtain ⟨hrows, hsep, hwords, hes⟩ := hI
  obtain ⟨hs1, hs2⟩ := id hsep
  set jcut := σ.var (v + 35) with hjcut
  set Y := U \ Naming.verts S with hY
  have hcut : jcut ≤ ls.length := hP.cut
  have hSeq : S = toCells (eligibleL N r' (ls.take jcut)) := hP.batch
  have hDeq : rl es (batchVals N r' ls jcut).flatten = σ.var (v + 40) := by
    rw [flatten_batchVals, h40, hSeq, sum_verts_eq X hwf, rl, List.map_map]
    congr 1
    exact List.map_congr_left fun x _ => length_rowsOf hes x
  have hDn : σ.var (v + 40) ≤ n * n := by
    rw [h40, hSeq, sum_verts_eq X hwf]
    exact sum_deg_le X (nodup_pre hwf N r' jcut)
  have hW : 4 * (n * n) + 16 * n + 16 < 2 ^ w := by
    have := hwords.2.1
    nlinarith
  have hes2 := Parse.IsEdgeList.two_mul_length_add_le hes
  have hfn : ls.flatten.length ≤ n := by simpa using hwf.length_le_card
  have hl24 : (σ.arr (d + 24)).length = n := by rw [h24]; simp
  have hl30 := h30 30 le_rfl (by norm_num)
  have hl31 := h30 31 (by norm_num) (by norm_num)
  have hl32 := h30 32 (by norm_num) le_rfl
  have hB0 : batchVals N r' ls 0 = [] := by simp [batchVals, eligibleL]
  have hDb : ∀ j < jcut, rl es (batchVals N r' ls (j + 1)).flatten ≤ σ.var (v + 40) :=
      fun j hj => by
    rw [← hDeq, flatten_batchVals, flatten_batchVals]
    exact rl_le_of_sublist es ((pre_prefix N r' ls (show j + 1 ≤ jcut by omega)).map _).sublist
  rw [scanPairsImpl]
  wp_simp
  refine forLoop_wp jcut (fun j ρ =>
      SAt v d n σ (incidL (rowsOf es) (inSet Y) (batchVals N r' ls j)) ρ ∧
      ρ.var (v + 46) = (batchVals N r' ls j).length)
    (fun j => 12 * elen N r' ls j + 17 * rle es N r' ls j + 11)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [spCell, spSender, spEntry, spUsed, spNew, forLoop, Stmt.Assigns])
    (by simp [spCell, spSender, spEntry, spUsed, spNew, forLoop, Stmt.Assigns])
    (by simp [spCell, spSender, spEntry, spUsed, spNew, forLoop, Stmt.Assigns]; omega)
    (by simpa using hjcut.symm) (by simp [show t ≠ v + 37 by omega, show t ≠ v + 38 by omega,
      show t ≠ v + 42 by omega, hrows.var_one]) (by omega)
    (fun j ρ y ⟨h1, h2⟩ => ⟨h1.setVar (by omega) (by omega) y, by simp [h2]⟩)
    (fun j ρ y ⟨h1, h2⟩ => ⟨h1.setVar (by omega) (by omega) y, by simp [h2]⟩) ?_
    (fun j ρ hj ⟨hS, h46⟩ hjv _ hone => cell_wp hs1 hs2 hrows hum hl24 hl30 hl31 hl32
      (by omega) (by omega) hqo hqv h20 hP.pr hN hlsN hfn hS h46 hjv (by omega) hone
      (hDb j hj)) ?_
  · rw [hB0, incidL_nil]
    refine ⟨⟨fun B _ _ _ _ => rfl, by simp, by simp [rcv, firstOcc_nil], by simp, by simp,
      by simp [rcv, firstOcc_nil], fun y hy => ?_, fun B => rfl, fun y hy => ?_⟩, by simp⟩
    · simp [h24, hy]
    · simp [show y ≠ v + 41 by omega, show y ≠ v + 42 by omega, show y ≠ v + 46 by omega]
  · intro c ρ hc ⟨hS, _⟩ _ _ _ hone
    have hsum := length_pre N r' (ls := ls) hcut
    have hrle := sum_rle es N r' (ls := ls) hcut
    have hcost : ∑ k ∈ range jcut, (12 * elen N r' ls k + 17 * rle es N r' ls k + 11 + 3) =
        12 * (pre N r' ls jcut).length + 17 * rl es (batchVals N r' ls jcut).flatten +
          14 * jcut := by
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hsum, hrle]
      simp
      ring
    have hsize : Naming.size S = (pre N r' ls jcut).length := by rw [hSeq]; exact size_eq hwf
    have hE : (incidL (rowsOf es) (inSet Y) (batchVals N r' ls jcut)).length ≤
        rl es (batchVals N r' ls jcut).flatten := length_incidL_le _
    have hr := length_rcv_le (incidL (rowsOf es) (inSet Y) (batchVals N r' ls jcut))
    have hnr := hS.nr
    rw [hone]
    refine ⟨by omega, by rw [hcost, hDeq] at hc; omega, hS.setVar (by omega) (by omega) _,
      by simp⟩

end ScanPairs

open PassBasics ScanPairs in
/-- **The scan of the rows of the batch** meets its contract. -/
theorem scanPairsImpl_spec : ScanPairsSpec scanPairsImpl := by
  intro w t a v d n N r' X es U ls S σ hN hlsN hI h20 hP hwf _ hqv hqo hum h24 h40 h30
  obtain ⟨hs1, hs2⟩ := id hI.sep
  refine (wp_frm (ScanPairs.core hN hlsN hI h20 hP hwf hqv hqo hum h24 h40 h30)
    (by simp [scanPairsImpl, spCell, spSender, spEntry, spUsed, spNew, forLoop, NoScope])
    (fun A => by
      simp [scanPairsImpl, spCell, spSender, spEntry, spUsed, spNew, forLoop, Stmt.Pushes])
    (fun x hx => ?_) (fun B hB => ?_)
    (by simp [scanPairsImpl, spCell, spSender, spEntry, spUsed, spNew, forLoop, Stmt.Reads])
    (by simp [scanPairsImpl, spCell, spSender, spEntry, spUsed, spNew, forLoop, Stmt.Prints])
    (by simp [scanPairsImpl, spCell, spSender, spEntry, spUsed, spNew, forLoop,
      Stmt.Moves])).mono
    fun c τ ⟨⟨hc, hS, h43⟩, hf⟩ => ⟨hc, hS.nr, hS.np, h43, by rw [hS.np]; exact hS.pl,
      by rw [hS.np]; exact hS.pc, by rw [hS.nr]; exact hS.rv, fun y hy hm => ?_, hf⟩
  · simp only [scanPairsImpl, spCell, spSender, spEntry, spUsed, spNew, forLoop,
      Stmt.Assigns, false_or, or_false, or_assoc] at hx
    omega
  · simp only [scanPairsImpl, spCell, spSender, spEntry, spUsed, spNew, forLoop,
      Stmt.Writes, false_or, or_false, or_assoc] at hB
    omega
  · rw [hS.seen y hy]
    have : y ∉ (incidL (rowsOf es) (inSet (U \ Naming.verts S))
        (batchVals N r' ls (σ.var (v + 35)))).map Prod.fst := fun h => hm (mem_rcv.2 h)
    simp [this]

end GraphLinear.NamingMachine
