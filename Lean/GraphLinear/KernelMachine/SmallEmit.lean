import GraphLinear.KernelMachine.SmallList
import GraphLinear.KernelMachine.SmallLoops

/-!
# The small relation on the machine: the pass over the sorted events

`emitLoop_wp`: one pass over a sorted list `S` of events with the keys `(k₁ e, k₂ e)` in the
arrays `K1`, `K2` keeps the last key in two variables and, for every event that heads its run of
equal keys and whose first key is below `U`, pushes its emission onto the array `E` (the most
recent live array): for an event `e < U` the entries `CH[Q[e]]`, `CR[Q[e]]` (after storing the
current length of `E` at the entry `e` of the array `OFF`), for an event `e ≥ U` the entries
`NP[HD[e - U]]`, `RR[e - U]`. The array `E` receives the emissions of the run heads
(`emitted`), in at most `30 |S| + 3` operations.
-/

namespace GraphLinear.KernelMachine.Scatter

open Finset Machine Structured Routines SmallList

variable {w : ℕ}

/-- The emission of an event in the pass. -/
def emitOf (U : ℕ) (k1 qf chf crf hdf npf rrf : ℕ → ℕ) (e : ℕ) : List ℕ :=
  if k1 e < U then
    if e < U then [chf (qf e), crf (qf e)] else [npf (hdf (e - U)), rrf (e - U)]
  else []

/-- The emissions of the run heads of a list of events. -/
def emitted (U : ℕ) (k1 k2 qf chf crf hdf npf rrf : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  (runHeads (fun e => (k1 e, k2 e)) l (U + 1, 0)).flatMap (emitOf U k1 qf chf crf hdf npf rrf)

/-- The part of the body for a vertex event. -/
def headPart (b Q CH CR E OFF : ℕ) : Stmt :=
  .seq (.store OFF (b + 5) (b + 18)) <| .seq (.load (b + 16) Q (b + 5)) <|
    .seq (.load (b + 17) CH (b + 16)) <| .seq (.push E (b + 17)) <|
    .seq (.load (b + 17) CR (b + 16)) <| .seq (.push E (b + 17))
      (.alu .add (b + 18) (b + 18) (b + 19))

/-- The part of the body for an arc event. -/
def arcPart (b HD NP RR E : ℕ) : Stmt :=
  .seq (.alu .sub (b + 16) (b + 5) (b + 4)) <| .seq (.load (b + 15) HD (b + 16)) <|
    .seq (.load (b + 17) NP (b + 15)) <| .seq (.push E (b + 17)) <|
    .seq (.load (b + 17) RR (b + 16)) <| .seq (.push E (b + 17))
      (.alu .add (b + 18) (b + 18) (b + 19))

/-- The body of the pass over the sorted events. -/
def emitBody (b OUT K1 K2 Q CH CR HD NP RR E OFF : ℕ) : Stmt :=
  .seq (.load (b + 5) OUT b) <| .seq (.load (b + 6) K1 (b + 5)) <|
    .seq (.load (b + 7) K2 (b + 5)) <| .seq (.alu .eq (b + 8) (b + 6) (b + 11)) <|
    .seq (.alu .eq (b + 9) (b + 7) (b + 12)) <| .seq (.alu .mul (b + 10) (b + 8) (b + 9)) <|
    .seq (.alu .add (b + 11) (b + 6) (b + 13)) <| .seq (.alu .add (b + 12) (b + 7) (b + 13)) <|
    .seq (.alu .lt (b + 14) (b + 6) (b + 4)) <| .ite (b + 10) .skip <| .ite (b + 14)
      (.seq (.alu .lt (b + 15) (b + 5) (b + 4)) <| .ite (b + 15) (headPart b Q CH CR E OFF)
        (arcPart b HD NP RR E)) .skip

section Emitted

variable (U : ℕ) (k1 k2 qf chf crf hdf npf rrf : ℕ → ℕ)

theorem emitted_append_singleton (l : List ℕ) (x : ℕ) :
    emitted U k1 k2 qf chf crf hdf npf rrf (l ++ [x]) =
      emitted U k1 k2 qf chf crf hdf npf rrf l ++
        if (k1 x, k2 x) = lastKey (fun e => (k1 e, k2 e)) l (U + 1, 0) then []
        else emitOf U k1 qf chf crf hdf npf rrf x := by
  unfold emitted
  rw [runHeads_append_singleton, List.flatMap_append]
  split_ifs <;> simp

theorem length_emitted_le (l : List ℕ) :
    (emitted U k1 k2 qf chf crf hdf npf rrf l).length ≤ 2 * l.length := by
  refine (length_flatMap_le_two (fun e => ?_) _).trans ?_
  · unfold emitOf
    split_ifs <;> simp
  · have := (runHeads_sublist (fun e => (k1 e, k2 e)) l (U + 1, 0)).length_le
    omega

end Emitted

/-- **The pass over the sorted events**, in at most `30 |S| + 3` operations. -/
theorem emitLoop_wp {b OUT K1 K2 Q CH CR HD NP RR E OFF U N n : ℕ} {S : List ℕ}
    {k1 k2 qf chf crf hdf npf rrf o : ℕ → ℕ} {σ : HState}
    (hrd : ∀ X ∈ [OUT, K1, K2, Q, CH, CR, HD, NP, RR], X ≠ E ∧ X ≠ OFF) (hEO : E ≠ OFF)
    (htop : σ.live.head? = some E) (hEt : E ∉ σ.live.tail)
    (h1 : σ.var (b + 2) = 1) (hN : σ.var (b + 3) = S.length) (hu : σ.var (b + 4) = U)
    (hp1 : σ.var (b + 11) = U + 1) (hp2 : σ.var (b + 12) = 0) (hz : σ.var (b + 13) = 0)
    (hL : σ.var (b + 18) = 0) (h2 : σ.var (b + 19) = 2)
    (hS : σ.arr OUT = S) (hK1 : σ.arr K1 = tab (U + N) k1) (hK2 : σ.arr K2 = tab (U + N) k2)
    (hQ : σ.arr Q = tab U qf) (hCH : σ.arr CH = tab n chf) (hCR : σ.arr CR = tab n crf)
    (hHD : σ.arr HD = tab N hdf) (hNP : σ.arr NP = tab n npf) (hRR : σ.arr RR = tab N rrf)
    (hE : σ.arr E = []) (hOFF : σ.arr OFF = tab (U + 1) (fun _ => 0))
    (hSlt : ∀ e ∈ S, e < U + N) (hk1 : ∀ e < U + N, k1 e ≤ U)
    (hk2 : ∀ e < U + N, k2 e < 2 ^ w) (hvert : ∀ e < U, k1 e = e) (hq : ∀ e < U, qf e < n)
    (hhd : ∀ j < N, hdf j < n)
    (hoff : ∀ p (hp : p < S.length), S[p] < U →
      (k1 S[p], k2 S[p]) ≠ lastKey (fun e => (k1 e, k2 e)) (S.take p) (U + 1, 0) →
      (emitted U k1 k2 qf chf crf hdf npf rrf (S.take p)).length = o S[p])
    (hcap : σ.used + 2 * S.length + 2 < 2 ^ w) (hw : 2 * S.length + U + 4 < 2 ^ w)
    (hwN : U + N < 2 ^ w) :
    WP w (forLoop b (b + 3) (b + 1) (b + 2) (emitBody b OUT K1 K2 Q CH CR HD NP RR E OFF))
      (fun c τ => c ≤ 30 * S.length + 3 ∧
        τ.arr E = emitted U k1 k2 qf chf crf hdf npf rrf S ∧
        τ.var (b + 18) = (emitted U k1 k2 qf chf crf hdf npf rrf S).length ∧
        τ.arr OFF = tab (U + 1) (fun a =>
          if a < U ∧ a ∈ runHeads (fun e => (k1 e, k2 e)) S (U + 1, 0) then o a else 0) ∧
        Keeps (W20 b) (fun B => B = E ∨ B = OFF) σ τ ∧ τ.live = σ.live ∧
        τ.used = σ.used + (emitted U k1 k2 qf chf crf hdf npf rrf S).length) σ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hrd
  obtain ⟨⟨oE, oO⟩, ⟨k1E, k1O⟩, ⟨k2E, k2O⟩, ⟨qE, qO⟩, ⟨cE, cO⟩, ⟨rE, rO⟩, ⟨hdE, hdO⟩,
    ⟨nE, nO⟩, ⟨rrE, rrO⟩⟩ := hrd
  have hloop : WP w (forLoop b (b + 3) (b + 1) (b + 2)
      (emitBody b OUT K1 K2 Q CH CR HD NP RR E OFF))
      (fun c τ => c ≤ 30 * S.length + 3 ∧ τ.arr E = emitted U k1 k2 qf chf crf hdf npf rrf S ∧
        τ.var (b + 18) = (emitted U k1 k2 qf chf crf hdf npf rrf S).length ∧
        τ.arr OFF = tab (U + 1) (fun a =>
          if a < U ∧ a ∈ runHeads (fun e => (k1 e, k2 e)) S (U + 1, 0) then o a else 0) ∧
        τ.used = σ.used + (emitted U k1 k2 qf chf crf hdf npf rrf S).length) σ := by
    refine forLoop_wp_const S.length (fun k ρ =>
        ρ.arr E = emitted U k1 k2 qf chf crf hdf npf rrf (S.take k) ∧
        ρ.var (b + 18) = (emitted U k1 k2 qf chf crf hdf npf rrf (S.take k)).length ∧
        ρ.var (b + 11) = (lastKey (fun e => (k1 e, k2 e)) (S.take k) (U + 1, 0)).1 ∧
        ρ.var (b + 12) = (lastKey (fun e => (k1 e, k2 e)) (S.take k) (U + 1, 0)).2 ∧
        ρ.arr OFF = tab (U + 1) (fun a =>
          if a < U ∧ a ∈ runHeads (fun e => (k1 e, k2 e)) (S.take k) (U + 1, 0) then o a else 0) ∧
        ρ.used = σ.used + (emitted U k1 k2 qf chf crf hdf npf rrf (S.take k)).length ∧
        ρ.live = σ.live ∧
        ρ.arr OUT = S ∧ ρ.arr K1 = tab (U + N) k1 ∧ ρ.arr K2 = tab (U + N) k2 ∧
        ρ.arr Q = tab U qf ∧ ρ.arr CH = tab n chf ∧ ρ.arr CR = tab n crf ∧
        ρ.arr HD = tab N hdf ∧ ρ.arr NP = tab n npf ∧ ρ.arr RR = tab N rrf ∧
        ρ.var (b + 4) = U ∧ ρ.var (b + 13) = 0 ∧ ρ.var (b + 19) = 2) 20
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [emitBody, headPart, arcPart, Stmt.Assigns])
      (by simp [emitBody, headPart, arcPart, Stmt.Assigns])
      (by simp [emitBody, headPart, arcPart, Stmt.Assigns]) hN h1 (by omega)
      (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
      (by simp [hE, hL, hp1, hp2, hOFF, hS, hK1, hK2, hQ, hCH, hCR, hHD, hNP, hRR, hu, hz, h2,
        emitted])
      (fun k ρ hk hI hi _ hone => ?_)
      (fun c ρ hc hI _ _ _ _ => ?_)
    · obtain ⟨hE', hL', hp1', hp2', hO', hU', hl', hS', hK1', hK2', hQ', hCH', hCR', hHD', hNP',
        hRR', hu', hz', h2'⟩ := hI
      have hx : S[k] < U + N := hSlt _ (List.getElem_mem hk)
      have hgx : S[k]?.getD 0 = S[k] := by simp [List.getElem?_eq_getElem hk]
      have htop' : ρ.live.head? = some E := by rw [hl']; exact htop
      have hEt' : E ∉ ρ.live.tail := by rw [hl']; exact hEt
      have hlen := length_emitted_le U k1 k2 qf chf crf hdf npf rrf (S.take k)
      rw [List.length_take] at hlen
      have hk1x := hk1 _ hx
      have hk2x := hk2 _ hx
      rw [List.take_succ_eq_append_getElem hk]
      simp only [emitted_append_singleton, runHeads_append_singleton, lastKey_append_singleton]
      by_cases hA : (k1 S[k], k2 S[k]) = lastKey (fun e => (k1 e, k2 e)) (S.take k) (U + 1, 0)
      · have hA1 := congrArg Prod.fst hA
        have hA2 := congrArg Prod.snd hA
        simp only at hA1 hA2
        wp_simp [emitBody, hi, hS', hgx, hK1', hK2', getD_tab _ hx, hp1', hp2', hz', hu', hA1,
          hA2, hA, length_tab]
        exact ⟨hk, hx, hx, by omega, by omega, by omega, by omega, by omega,
          by split_ifs <;> omega, by norm_num, by simpa using hE', hL', by simpa using hO', hU',
          hl',
          hQ', hCH', hCR', hHD', hNP', hRR', h2'⟩
      · have hd0 : ((if k1 S[k] = (lastKey (fun e => (k1 e, k2 e)) (S.take k) (U + 1, 0)).1
            then 1 else 0) * (if k2 S[k] = (lastKey (fun e => (k1 e, k2 e)) (S.take k)
            (U + 1, 0)).2 then 1 else 0) : ℕ) = 0 := by
          split_ifs with h1 h2
          · exact absurd (Prod.ext h1 h2) hA
          all_goals rfl
        by_cases hr : k1 S[k] < U
        · by_cases hv : S[k] < U
          · have hqx := hq _ hv
            wp_simp [emitBody, hi, hS', hgx, hK1', hK2', getD_tab _ hx, hp1', hp2', hz', hu', hd0,
              hA, length_tab, hr, hv, headPart, hO', hQ', hCH', hCR', hL', h2', hE', getD_tab _ hv,
              getD_tab _ hqx, qO, cO, rO, qE, cE, rE, hEO, Ne.symm hEO, HState.used_setArr,
              HState.used_setArr_top, htop', hEt', oE, oO, k1E, k1O, k2E, k2O, hdE, hdO, nE, nO,
              rrE, rrO, hU', emitOf, List.mem_append, List.mem_singleton]
            refine ⟨hk, hx, hx, by split_ifs <;> omega, by split_ifs <;> omega, by omega, hk2x,
              by omega, by omega, by omega, hqx, by omega, hqx, by omega, by omega, le_rfl, by simp,
              ?_, by omega, hl', hHD', hNP', hRR'⟩
            rw [set_tab]
            refine tab_congr fun a _ => ?_
            by_cases ha : a = S[k]
            · rw [ha, Function.update_self]
              simp only [hv, or_true, and_true, ↓reduceIte]
              exact hoff k hk hv hA
            · rw [Function.update_of_ne ha]
              simp only [ha, or_false]
          · have hj : S[k] - U < N := by omega
            have hhj := hhd _ hj
            wp_simp [emitBody, hi, hS', hgx, hK1', hK2', getD_tab _ hx, hp1', hp2', hz', hu', hd0,
              hA, length_tab, hr, hv, arcPart, hO', hHD', hNP', hRR', hL', h2', hE',
              getD_tab _ hj, getD_tab _ hhj, HState.used_setArr_top, htop', hEt', oE, oO, k1E, k1O,
              k2E, k2O, hdE, hdO, nE, nO, rrE, rrO, qE, qO, cE, cO, rE, rO, hEO, Ne.symm hEO, hU',
              emitOf, List.mem_append, List.mem_singleton]
            refine ⟨hk, hx, hx, by split_ifs <;> omega, by split_ifs <;> omega, by omega, hk2x,
              by omega, by omega, hj, hhj, by omega, hj, by omega, by omega, le_rfl, by simp, ?_,
              by omega, hl', hQ', hCH', hCR'⟩
            refine tab_congr fun a _ => ?_
            have e : (a < U ∧ (a ∈ runHeads (fun e => (k1 e, k2 e)) (List.take k S) (U + 1, 0) ∨
                a = S[k])) ↔ (a < U ∧ a ∈ runHeads (fun e => (k1 e, k2 e)) (List.take k S)
                (U + 1, 0)) := by
              constructor
              · rintro ⟨h1, h2 | h2⟩
                · exact ⟨h1, h2⟩
                · omega
              · rintro ⟨h1, h2⟩
                exact ⟨h1, Or.inl h2⟩
            simp only [e]
        · wp_simp [emitBody, hi, hS', hgx, hK1', hK2', getD_tab _ hx, hp1', hp2', hz', hu', hd0,
            hA, length_tab, hr, emitOf, List.mem_append, List.mem_singleton]
          have hvn : ¬ S[k] < U := fun h => hr (by rw [hvert _ h]; exact h)
          refine ⟨hk, hx, hx, by split_ifs <;> omega, by split_ifs <;> omega, by omega, hk2x,
            by norm_num, by simpa using hE', hL', ?_, hU', hl', hQ', hCH', hCR', hHD', hNP', hRR',
            h2'⟩
          rw [hO']
          refine tab_congr fun a _ => ?_
          have e : (a < U ∧ (a ∈ runHeads (fun e => (k1 e, k2 e)) (List.take k S) (U + 1, 0) ∨
              a = S[k])) ↔ (a < U ∧ a ∈ runHeads (fun e => (k1 e, k2 e)) (List.take k S)
              (U + 1, 0)) := by
            constructor
            · rintro ⟨h1, h2 | h2⟩
              · exact ⟨h1, h2⟩
              · omega
            · rintro ⟨h1, h2⟩
              exact ⟨h1, Or.inl h2⟩
          simp only [e]
    · rw [List.take_length] at hI
      exact ⟨by omega, hI.1, hI.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1⟩
  refine hloop.frame'.mono fun c τ ⟨⟨hc, hE', hL', hO', hu'⟩, hf⟩ => ?_
  refine ⟨hc, hE', hL', hO', hf.keeps (fun y hy => ?_) (fun B hB => ?_)
    (by simp [forLoop, emitBody, headPart, arcPart, Stmt.Reads])
    (by simp [forLoop, emitBody, headPart, arcPart, Stmt.Prints])
    (by simp [forLoop, emitBody, headPart, arcPart, Stmt.Moves]), hf.live, hu'⟩
  · simp [forLoop, emitBody, headPart, arcPart, Stmt.Assigns] at hy
    simp only [W20]
    omega
  · simp [forLoop, emitBody, headPart, arcPart, Stmt.Writes] at hB
    tauto

end GraphLinear.KernelMachine.Scatter
