import GraphLinear.NamingMachine.PassBasics
import GraphLinear.NamingMachine.WriteCellsLists
import GraphLinear.Structured.ForLoop

/-!
# The loops of the new cells on the word RAM

Algorithm batches, `Send(S)`, the last step, in three loops over the `nr` receivers:
`QV[k] := RV[OUT₂[k]]` (`qv_loop`: the receivers sorted by the rank of their word); the walk
over the block ends `C` of the sort, writing the offset of every nonempty block into `QO` and
counting them in `v + 25` (`qo_loop`); and `seen[RV[k]] := 0` (`clear_loop`).
-/

namespace GraphLinear.NamingMachine

open Structured Structured.Incidence Routines

/-- `QV[k] := RV[OUT₂[k]]` for the index `k` in `v + 46`. -/
def wcQV (v d : ℕ) : Stmt :=
  .seq (.load (v + 48) (d + 41) (v + 46)) <| .seq (.load (v + 48) (d + 32) (v + 48)) <|
    .store (d + 25) (v + 46) (v + 48)

/-- The block `c` (in `v + 49`): its end `C[c]`; if it is past the end `v + 51` of the previous
block, the block is nonempty: `cnt += 1`, `QO[cnt] := C[c]` (`cnt` in `v + 25`) and the end
moves (the zero in `v + 54`). -/
def wcQO (t v d : ℕ) : Stmt :=
  .seq (.load (v + 52) (d + 40) (v + 49)) <| .seq (.alu .lt (v + 53) (v + 51) (v + 52)) <|
  .ite (v + 53)
    (.seq (.alu .add (v + 25) (v + 25) (t + 4)) <| .seq (.store (d + 26) (v + 25) (v + 52)) <|
      .alu .add (v + 51) (v + 52) (v + 54))
    .skip

/-- `seen[RV[k]] := 0` for the index `k` in `v + 55` (the zero in `v + 54`). -/
def wcClear (v d : ℕ) : Stmt :=
  .seq (.load (v + 57) (d + 32) (v + 55)) (.store (d + 24) (v + 57) (v + 54))

namespace WriteCells

open PassBasics WriteCellsLists

variable {w : ℕ}

theorem take_getD {A L : List ℕ} {nr : ℕ} (h : A.take nr = L) (hL : L.length = nr) {o : ℕ}
    (ho : o < nr) : o < A.length ∧ A[o]?.getD 0 = L.getD o 0 := by
  have e := congrArg (fun L => L[o]?) h
  simp only [List.getElem?_take, ho, ↓reduceIte] at e
  have hl := congrArg List.length h
  simp only [List.length_take] at hl
  exact ⟨by omega, by rw [e, List.getD_eq_getElem?_getD]⟩

theorem take_succ_map {L : List ℕ} (f : ℕ → ℕ) {k : ℕ} (hk : k < L.length) :
    (L.map f).take (k + 1) = (L.map f).take k ++ [f (L.getD k 0)] := by
  rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hk,
    List.getD_eq_getElem _ _ hk]
  rfl

/-- The receivers sorted by rank: `QV[k] := RV[OUT₂[k]]`. -/
theorem qv_loop {t v d nr : ℕ} {RV RES : List ℕ} {ρ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hw : nr + 2 < 2 ^ w) (hkey : ∀ k < nr, RES.getD k 0 < nr) (hRVl : RV.length = nr)
    (h41 : ρ.var (v + 41) = nr) (h1 : ρ.var (t + 4) = 1)
    (hOut : ρ.arr (d + 41) = sortIdx (fun k => RES.getD k 0) nr nr)
    (hRV : (ρ.arr (d + 32)).take nr = RV) (h25 : nr ≤ (ρ.arr (d + 25)).length) :
    WP w (forLoop (v + 46) (v + 41) (v + 47) (t + 4) (wcQV v d)) (fun c τ => c ≤ 6 * nr + 3 ∧
      (∀ B, B ≠ d + 25 → τ.arr B = ρ.arr B) ∧
      (τ.arr (d + 25)).length = (ρ.arr (d + 25)).length ∧
      (τ.arr (d + 25)).take nr = (sortIdx (fun k => RES.getD k 0) nr nr).map (RV.getD · 0) ∧
      ∀ y, y < v + 46 ∨ v + 60 ≤ y → τ.var y = ρ.var y) ρ := by
  set OUT := sortIdx (fun k => RES.getD k 0) nr nr with hOUT
  have hOl : OUT.length = nr := length_sortIdx hkey
  have hOlt : ∀ i < nr, OUT.getD i 0 < nr := fun i hi => by
    have hm : OUT.getD i 0 ∈ OUT := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    exact List.mem_range.1 ((sortIdx_perm hkey).subset hm)
  refine forLoop_wp_const nr (fun k τ => (∀ B, B ≠ d + 25 → τ.arr B = ρ.arr B) ∧
      (τ.arr (d + 25)).length = (ρ.arr (d + 25)).length ∧
      (τ.arr (d + 25)).take k = (OUT.map (RV.getD · 0)).take k ∧
      ∀ y, y < v + 46 ∨ v + 60 ≤ y → τ.var y = ρ.var y) 3
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [wcQV, Stmt.Assigns]) (by simp [wcQV, Stmt.Assigns])
    (by simp [wcQV, Stmt.Assigns]; omega) h41 h1 (by omega)
    (fun k τ y ⟨ha, hl, ht', hv⟩ => ⟨ha, hl, ht', fun z hz => by
      simp [show z ≠ v + 46 by omega, hv z hz]⟩)
    (fun k τ y ⟨ha, hl, ht', hv⟩ => ⟨ha, hl, ht', fun z hz => by
      simp [show z ≠ v + 47 by omega, hv z hz]⟩)
    ⟨fun _ _ => rfl, rfl, by simp, fun _ _ => rfl⟩
    (fun k τ hk ⟨ha, hl, ht', hv⟩ hkv _ _ => ?_)
    (fun c τ hc ⟨ha, hl, ht', hv⟩ _ _ _ _ => ⟨by omega, ha, hl, ?_, hv⟩)
  · have h41' : τ.arr (d + 41) = OUT := (ha _ (by omega)).trans hOut
    have h32 := ha (d + 32) (by omega)
    obtain ⟨hl32, hg32⟩ := take_getD hRV hRVl (hOlt k hk)
    have hg41 : OUT[k]?.getD 0 = OUT.getD k 0 := by rw [List.getD_eq_getElem?_getD]
    have hk' : k < OUT.length := by omega
    wp_simp [wcQV, hkv, h41', h32, hk', hg41, hl32, hg32, hl]
    refine ⟨by omega, le_rfl, fun B hB => by simp [hB, ha B hB], ?_,
      fun z hz => by simp [show z ≠ v + 48 by omega, hv z hz]⟩
    rw [take_set_self (by omega), ht', take_succ_map _ hk']
  · rw [ht']
    exact List.take_of_length_le (by simp [hOl])

/-- The walk over the block ends: the offsets of the nonempty classes into `QO`. -/
theorem qo_loop {t v d nr : ℕ} {RV RES : List ℕ} {ρ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hw : nr + 2 < 2 ^ w) (hkey : ∀ k < nr, RES.getD k 0 < nr) (hRVl : RV.length = nr)
    (hnd : RV.Nodup) (h41 : ρ.var (v + 41) = nr) (h1 : ρ.var (t + 4) = 1)
    (hC : ρ.arr (d + 40) =
      tab nr (fun c => off (keyed (fun k => RES.getD k 0) (List.range nr)) (c + 1)))
    (h25 : ρ.var (v + 25) = 0) (h51 : ρ.var (v + 51) = 0) (h54 : ρ.var (v + 54) = 0)
    (h26 : (ρ.arr (d + 26)).take 1 = [0]) (h26l : nr + 1 ≤ (ρ.arr (d + 26)).length) :
    WP w (forLoop (v + 49) (v + 41) (v + 50) (t + 4) (wcQO t v d)) (fun c τ =>
      c ≤ 9 * nr + 3 ∧ (∀ B, B ≠ d + 26 → τ.arr B = ρ.arr B) ∧
      (τ.arr (d + 26)).length = (ρ.arr (d + 26)).length ∧
      τ.var (v + 25) = ((cls RV RES nr).filter (· ≠ [])).length ∧
      (τ.arr (d + 26)).take (((cls RV RES nr).filter (· ≠ [])).length + 1) =
        tab (((cls RV RES nr).filter (· ≠ [])).length + 1)
          (offs ((cls RV RES nr).filter (· ≠ []))) ∧
      τ.var (v + 54) = 0 ∧
      ∀ y, y < v + 46 ∨ v + 60 ≤ y → y ≠ v + 25 → τ.var y = ρ.var y) ρ := by
  set H := keyed (fun k => RES.getD k 0) (List.range nr) with hH
  set F : ℕ → List (List ℕ) := fun c => ((cls RV RES nr).take c).filter (· ≠ []) with hF
  have hclsl : (cls RV RES nr).length = nr := by simp [cls]
  have hFl : ∀ c, (F c).length ≤ c := fun c =>
    (List.length_filter_le _ _).trans (by simp)
  have hFsucc : ∀ c < nr, F (c + 1) = F c ++
      (if (cls RV RES nr).getD c [] = [] then [] else [(cls RV RES nr).getD c []]) := by
    intro c hc
    simp only [hF]
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.filter_append, List.getD_eq_getElem _ _ (by omega)]
    split_ifs with h <;> simp [h]
  have hcur : ∀ c < nr, off H (c + 1) = off H c + ((cls RV RES nr).getD c []).length :=
    fun c hc => by rw [off_succ, length_cls hRVl hnd hc]
  have hHl : ∀ c ≤ nr, off H c ≤ nr := fun c hc => by
    have := off_le_length (hs := H) (n := nr) (fun p hp => by
      simp only [hH, keyed, List.mem_map, List.mem_range] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      exact hkey k hk) hc
    simpa [hH, length_keyed] using this
  refine forLoop_wp_const nr (fun c τ => (∀ B, B ≠ d + 26 → τ.arr B = ρ.arr B) ∧
      (τ.arr (d + 26)).length = (ρ.arr (d + 26)).length ∧
      τ.var (v + 25) = (F c).length ∧ τ.var (v + 51) = off H c ∧
      (τ.arr (d + 26)).take ((F c).length + 1) = tab ((F c).length + 1) (offs (F c)) ∧
      τ.var (v + 54) = 0 ∧ ∀ y, y < v + 46 ∨ v + 60 ≤ y → y ≠ v + 25 → τ.var y = ρ.var y) 6
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [wcQO, Stmt.Assigns]) (by simp [wcQO, Stmt.Assigns])
    (by simp [wcQO, Stmt.Assigns]; omega) h41 h1 (by omega)
    (fun k τ y ⟨ha, hl, h25', h51', ht', h54', hv⟩ => ⟨ha, hl, by simp [h25'], by simp [h51'],
      ht', by simp [h54'], fun z hz hz' => by simp [show z ≠ v + 49 by omega, hv z hz hz']⟩)
    (fun k τ y ⟨ha, hl, h25', h51', ht', h54', hv⟩ => ⟨ha, hl, by simp [h25'], by simp [h51'],
      ht', by simp [h54'], fun z hz hz' => by simp [show z ≠ v + 50 by omega, hv z hz hz']⟩)
    ⟨fun _ _ => rfl, rfl, by simp [hF, h25], by simp [off, h51], by simp [hF, h26, tab, offs],
      h54, fun _ _ _ => rfl⟩
    (fun c τ hc ⟨ha, hl, h25', h51', ht', h54', hv⟩ hcv _ hone => ?_)
    (fun c τ hcost ⟨ha, hl, h25', h51', ht', h54', hv⟩ _ _ _ _ =>
      ⟨by omega, ha, hl, ?_, ?_, h54', hv⟩)
  · have h40 : τ.arr (d + 40) = tab nr (fun c => off H (c + 1)) := (ha _ (by omega)).trans hC
    have hg : (tab nr (fun c => off H (c + 1)))[c]?.getD 0 = off H (c + 1) := getD_tab _ hc
    have hFc := hFl c
    have hHc := hHl (c + 1) hc
    by_cases hne : (cls RV RES nr).getD c [] = []
    · have hlt : ¬ off H c < off H (c + 1) := by rw [hcur c hc, hne]; simp
      wp_simp [wcQO, hcv, h40, hg, hc, h51', hlt]
      have hF1 : F (c + 1) = F c := by
        rw [hFsucc c hc]; simp only [hne, ↓reduceIte, List.append_nil]
      rw [hF1]
      refine ⟨by simp; omega, by omega, ha, hl, h25', by rw [hcur c hc, hne]; simp, ht', h54',
        fun z hz hz' => by
          simp [show z ≠ v + 52 by omega, show z ≠ v + 53 by omega, hv z hz hz']⟩
    · have hlt : off H c < off H (c + 1) := by
        rw [hcur c hc]
        have := List.length_pos_of_ne_nil hne
        omega
      have hl26 : (F c).length + 1 < (τ.arr (d + 26)).length := by rw [hl]; omega
      wp_simp [wcQO, hcv, h40, hg, hc, h51', hlt, h25', hone, h54', hl26,
        show t ≠ v + 49 by omega, show t ≠ v + 48 by omega]
      have hF1 : F (c + 1) = F c ++ [(cls RV RES nr).getD c []] := by
        rw [hFsucc c hc]; simp only [hne, ↓reduceIte]
      have hoffs : offs (F c) (F c).length = off H c := by
        rw [offs_length, List.flatten_filter_ne_nil, length_flatten_take_cls hRVl hnd (by omega)]
      rw [hF1]
      refine ⟨by simp [hc], by omega, by omega, by omega, le_rfl,
        fun B hB => by simp [hB, ha B hB], hl, by simp, ?_,
        fun z hz hz' => by
          simp [show z ≠ v + 51 by omega, show z ≠ v + 52 by omega, show z ≠ v + 53 by omega,
            hz', hv z hz hz']⟩
      rw [List.length_append, List.length_singleton, take_set_self (by omega), ht',
        tab_succ ((F c).length + 1), offs_append_single, hoffs, ← hcur c hc]
      congr 1
      exact tab_congr fun i hi =>
        (offs_append_le (F c) [(cls RV RES nr).getD c []] (by omega)).symm
  · have hFn : F nr = (cls RV RES nr).filter (· ≠ []) := by
      simp only [hF, List.take_of_length_le (le_of_eq hclsl)]
    rw [← hFn]
    exact h25'
  · have hFn : F nr = (cls RV RES nr).filter (· ≠ []) := by
      simp only [hF, List.take_of_length_le (le_of_eq hclsl)]
    rw [← hFn]
    exact ht'

/-- The clearing of `seen` on the receivers. -/
theorem clear_loop {t v d n nr : ℕ} {RV : List ℕ} {ρ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hw : nr + 2 < 2 ^ w) (hRVl : RV.length = nr) (hRVn : ∀ y ∈ RV, y < n)
    (h41 : ρ.var (v + 41) = nr) (h1 : ρ.var (t + 4) = 1) (h54 : ρ.var (v + 54) = 0)
    (hRV : (ρ.arr (d + 32)).take nr = RV) (h24l : (ρ.arr (d + 24)).length = n)
    (h24 : ∀ y < n, y ∉ RV → (ρ.arr (d + 24))[y]? = some 0) :
    WP w (forLoop (v + 55) (v + 41) (v + 56) (t + 4) (wcClear v d)) (fun c τ =>
      c ≤ 5 * nr + 3 ∧ (∀ B, B ≠ d + 24 → τ.arr B = ρ.arr B) ∧
      τ.arr (d + 24) = List.replicate n 0 ∧
      ∀ y, y < v + 46 ∨ v + 60 ≤ y → τ.var y = ρ.var y) ρ := by
  refine forLoop_wp_const nr (fun k τ => (∀ B, B ≠ d + 24 → τ.arr B = ρ.arr B) ∧
      (τ.arr (d + 24)).length = n ∧
      (∀ y < n, y ∉ RV.drop k → (τ.arr (d + 24))[y]? = some 0) ∧ τ.var (v + 54) = 0 ∧
      ∀ y, y < v + 46 ∨ v + 60 ≤ y → τ.var y = ρ.var y) 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [wcClear, Stmt.Assigns]) (by simp [wcClear, Stmt.Assigns])
    (by simp [wcClear, Stmt.Assigns]; omega) h41 h1 (by omega)
    (fun k τ y ⟨ha, hl, hz, h54', hv⟩ => ⟨ha, hl, hz, by simp [h54'], fun z hz' => by
      simp [show z ≠ v + 55 by omega, hv z hz']⟩)
    (fun k τ y ⟨ha, hl, hz, h54', hv⟩ => ⟨ha, hl, hz, by simp [h54'], fun z hz' => by
      simp [show z ≠ v + 56 by omega, hv z hz']⟩)
    ⟨fun _ _ => rfl, h24l, by simpa using h24, h54, fun _ _ => rfl⟩
    (fun k τ hk ⟨ha, hl, hz, h54', hv⟩ hkv _ _ => ?_)
    (fun c τ hc ⟨ha, hl, hz, _, hv⟩ _ _ _ _ => ⟨by omega, ha, ?_, hv⟩)
  · have h32 := ha (d + 32) (by omega)
    obtain ⟨hl32, hg32⟩ := take_getD hRV hRVl hk
    have hy : RV.getD k 0 < n := hRVn _ (by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    wp_simp [wcClear, hkv, h32, hl32, hg32, hl, hy, h54']
    refine ⟨le_rfl, fun B hB => by simp [hB, ha B hB], ?_,
      fun z hz' => by simp [show z ≠ v + 57 by omega, hv z hz']⟩
    intro y hyn hyd
    rw [List.getElem?_set]
    split_ifs with h1' h2'
    · rfl
    · omega
    · refine hz y hyn fun hm => hyd ?_
      rw [List.drop_eq_getElem_cons (by omega)] at hm
      rcases List.mem_cons.1 hm with e | e
      · exact absurd (by rw [e, List.getD_eq_getElem _ _ (by omega)]) h1'
      · exact e
  · refine List.eq_replicate_iff.2 ⟨hl, fun b hb => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have := hz i (by omega) (by simp [List.drop_eq_nil_of_le (by omega : RV.length ≤ nr)])
    rw [List.getElem?_eq_getElem hi] at this
    exact Option.some.inj this

end WriteCells

end GraphLinear.NamingMachine
