import GraphLinear.NamingMachine.PassBasics
import GraphLinear.NamingMachine.ContractsSend
import GraphLinear.Structured.ForLoop

/-!
# The family of the words on the word RAM

Algorithm batches, `Send(S)`: after the stable sort `OUT` (array `d + 35`) of the incidences by
the local index of the receiver, the family of the words is `E[k] := PC[OUT[k]]` (array
`d + 36`, `k < np`) and its offsets are `OFF[0] := 0`, `OFF[j + 1] := C[j]` (array `d + 37`,
`j < nr`) with the block ends `C` of the sort (array `d + 34`) (`buildFamImpl_spec`). At most
`6 np + 6 nr + 8` operations.
-/

namespace GraphLinear.NamingMachine

open Structured Routines

/-- `E[k] := PC[OUT[k]]` for the index `k` in `v + 46`. -/
def buildE (v d : ℕ) : Stmt :=
  .seq (.load (v + 48) (d + 35) (v + 46)) <| .seq (.load (v + 48) (d + 31) (v + 48)) <|
    .store (d + 36) (v + 46) (v + 48)

/-- `OFF[j + 1] := C[j]` for the index `j` in `v + 50`. -/
def buildO (t v d : ℕ) : Stmt :=
  .seq (.load (v + 52) (d + 34) (v + 50)) <| .seq (.alu .add (v + 53) (v + 50) (t + 4)) <|
    .store (d + 37) (v + 53) (v + 52)

/-- **The family of the words**: `E[k] := PC[OUT[k]]` for `k < np` (`np` in `v + 42`),
`OFF[0] := 0` and `OFF[j + 1] := C[j]` for `j < nr` (`nr` in `v + 41`). -/
def buildFamImpl (t v d : ℕ) : Stmt :=
  .seq (forLoop (v + 46) (v + 42) (v + 47) (t + 4) (buildE v d)) <|
  .seq (.const (v + 49) 0) <| .seq (.store (d + 37) (v + 49) (v + 49)) <|
    forLoop (v + 50) (v + 41) (v + 51) (t + 4) (buildO t v d)

namespace BuildFam

open PassBasics

theorem take_succ_map {L : List ℕ} (f : ℕ → ℕ) {k : ℕ} (hk : k < L.length) :
    (L.map f).take (k + 1) = (L.map f).take k ++ [f (L.getD k 0)] := by
  rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hk,
    List.getD_eq_getElem _ _ hk]
  rfl

theorem core {w t v d nr np : ℕ} {PL PC : List ℕ} {σ : HState}
    (h41 : σ.var (v + 41) = nr) (h42 : σ.var (v + 42) = np) (h1 : σ.var (t + 4) = 1)
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hw : np + nr + 2 < 2 ^ w) (hkey : ∀ k < np, PL.getD k 0 < nr)
    (hOut : σ.arr (d + 35) = sortIdx (fun k => PL.getD k 0) nr np)
    (hC : σ.arr (d + 34) =
      tab nr (fun c => Incidence.off (keyed (fun k => PL.getD k 0) (List.range np)) (c + 1)))
    (hPC : (σ.arr (d + 31)).take np = PC.take np) (hPCl : PC.length = np)
    (h36 : (σ.arr (d + 36)).length = np) (h37 : (σ.arr (d + 37)).length = nr + 1) :
    WP w (buildFamImpl t v d) (fun c τ => c ≤ 10 * (np + nr + 2) ∧
      τ.arr (d + 36) = (sortIdx (fun k => PL.getD k 0) nr np).map (fun k => PC.getD k 0) ∧
      τ.arr (d + 37) = tab (nr + 1) (fun j => if j = 0 then 0 else
        Incidence.off (keyed (fun k => PL.getD k 0) (List.range np)) j)) σ := by
  set OUT := sortIdx (fun k => PL.getD k 0) nr np with hOUT
  set FE := OUT.map fun k => PC.getD k 0 with hFE
  set FO := tab (nr + 1) (fun j => if j = 0 then 0 else
    Incidence.off (keyed (fun k => PL.getD k 0) (List.range np)) j) with hFO
  have hOl : OUT.length = np := length_sortIdx hkey
  have hOlt : ∀ i < np, OUT.getD i 0 < np := fun i hi => by
    have hm : OUT.getD i 0 ∈ OUT := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    exact List.mem_range.1 ((sortIdx_perm hkey).subset hm)
  have hPCg : ∀ o < np, o < (σ.arr (d + 31)).length ∧
      (σ.arr (d + 31))[o]?.getD 0 = PC.getD o 0 := fun o ho => by
    have e := congrArg (fun L => L[o]?) hPC
    simp only [List.getElem?_take, ho, ↓reduceIte] at e
    refine ⟨?_, by rw [e, List.getD_eq_getElem?_getD]⟩
    have := congrArg List.length hPC
    simp only [List.length_take] at this
    omega
  have hFEl : FE.length = np := by rw [hFE, List.length_map, hOl]
  rw [buildFamImpl, wp_seq]
  refine forLoop_wp_const np (fun k ρ => (∀ B, B ≠ d + 36 → ρ.arr B = σ.arr B) ∧
      (ρ.arr (d + 36)).length = np ∧ (ρ.arr (d + 36)).take k = FE.take k ∧
      ∀ y, y < v + 46 ∨ v + 60 ≤ y → ρ.var y = σ.var y) 3
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [buildE, Stmt.Assigns]) (by simp [buildE, Stmt.Assigns])
    (by simp [buildE, Stmt.Assigns]; omega) h42 h1 (by omega)
    (fun k ρ y ⟨ha, hl, ht', hv⟩ => ⟨ha, hl, ht', fun z hz => by
      simp [show z ≠ v + 46 by omega, hv z hz]⟩)
    (fun k ρ y ⟨ha, hl, ht', hv⟩ => ⟨ha, hl, ht', fun z hz => by
      simp [show z ≠ v + 47 by omega, hv z hz]⟩)
    ⟨fun _ _ => rfl, h36, by simp, fun _ _ => rfl⟩
    (fun k ρ hk ⟨ha, hl, ht', hv⟩ hkv _ _ => ?_) (fun c ρ hc ⟨ha, hl, ht', hv⟩ _ _ _ _ => ?_)
  · have h35 : ρ.arr (d + 35) = OUT := (ha _ (by omega)).trans hOut
    have h31 := ha (d + 31) (by omega)
    obtain ⟨hl31, hg31⟩ := hPCg (OUT.getD k 0) (hOlt k hk)
    have hg35 : OUT[k]?.getD 0 = OUT.getD k 0 := by rw [List.getD_eq_getElem?_getD]
    have hk' : k < OUT.length := by omega
    wp_simp [buildE, hkv, h35, h31, hk', hg35, hl31, hg31, hl, hk]
    refine ⟨le_rfl, fun B hB => by simp [hB, ha B hB], ?_,
      fun z hz => by simp [show z ≠ v + 48 by omega, hv z hz]⟩
    rw [take_set_self (by omega), ht', hFE, take_succ_map _ hk']
  · have h36' : ρ.arr (d + 36) = FE := by
      rw [← List.take_of_length_le (le_of_eq hl), ht', List.take_of_length_le (le_of_eq hFEl)]
    have h37' : (ρ.arr (d + 37)).length = nr + 1 := by rw [ha _ (by omega), h37]
    have h41' : ρ.var (v + 41) = nr := (hv _ (by omega)).trans h41
    have h4 : ρ.var (t + 4) = 1 := (hv _ (by omega)).trans h1
    rw [wp_seq, wp_const]
    refine ⟨Nat.two_pow_pos w, ?_⟩
    rw [wp_seq, wp_store]
    simp only [HState.setVar_apply, ↓reduceIte, HState.setVar_arr, h37']
    refine ⟨by omega, ?_⟩
    refine forLoop_wp_const nr (fun j ρ' => ρ'.arr (d + 36) = FE ∧
        (∀ B, B ≠ d + 37 → ρ'.arr B = ρ.arr B) ∧ (ρ'.arr (d + 37)).length = nr + 1 ∧
        (ρ'.arr (d + 37)).take (j + 1) = FO.take (j + 1)) 3
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [buildO, Stmt.Assigns]) (by simp [buildO, Stmt.Assigns])
      (by simp [buildO, Stmt.Assigns]; omega)
      (by simp [h41']) (by simp [show t ≠ v + 45 by omega, h4]) (by omega)
      (fun k ρ' y h => by simpa using h) (fun k ρ' y h => by simpa using h)
      ⟨by simp [h36'], fun B hB => by simp [hB], by simp [h37'], ?_⟩
      (fun j ρ' hj ⟨he, ha', hl', ht''⟩ hjv _ hone => ?_)
      (fun c' ρ' hc' ⟨he, _, hl', ht''⟩ _ _ _ _ => ⟨by omega, he, ?_⟩)
    · simp only [HState.setArr_arr, ↓reduceIte]
      rw [take_set_self (by omega), List.take_zero, hFO, tab, List.range_succ_eq_map]
      simp
    · have h34 : ρ'.arr (d + 34) = tab nr (fun c => Incidence.off
          (keyed (fun k => PL.getD k 0) (List.range np)) (c + 1)) := by
        rw [ha' _ (by omega), ha _ (by omega), hC]
      have hg : (tab nr (fun c => Incidence.off (keyed (fun k => PL.getD k 0) (List.range np))
          (c + 1)))[j]?.getD 0 =
          Incidence.off (keyed (fun k => PL.getD k 0) (List.range np)) (j + 1) := getD_tab _ hj
      wp_simp [buildO, hjv, h34, hg, hone, hj, hl', show t ≠ v + 48 by omega]
      refine ⟨by simp; omega, by omega, by omega, le_rfl, he, fun B hB => by simp [hB, ha' B hB],
        ?_⟩
      rw [take_set_self (by omega), ht'']
      conv_rhs => rw [List.take_add_one, hFO, getElem?_tab _ (by omega)]
      simp [hFO, List.getD_eq_getElem?_getD]
    · rw [← List.take_of_length_le (le_of_eq hl'), ht'', List.take_of_length_le (by simp [hFO])]

end BuildFam

open PassBasics in
/-- **The family of the words** meets its contract. -/
theorem buildFamImpl_spec : BuildFamSpec buildFamImpl := by
  intro w t v d nr np PL PC σ h41 h42 h1 ht hw hkey hOut hC hPC hPCl h36 h37
  refine (wp_frm (BuildFam.core h41 h42 h1 ht hw hkey hOut hC hPC hPCl h36 h37)
    (by simp [buildFamImpl, buildE, buildO, forLoop, NoScope])
    (fun A => by simp [buildFamImpl, buildE, buildO, forLoop, Stmt.Pushes])
    (fun x hx => ?_) (fun B hB => ?_)
    (by simp [buildFamImpl, buildE, buildO, forLoop, Stmt.Reads])
    (by simp [buildFamImpl, buildE, buildO, forLoop, Stmt.Prints])
    (by simp [buildFamImpl, buildE, buildO, forLoop, Stmt.Moves])).mono
    fun c τ ⟨hq, hf⟩ => ⟨hq.1, hq.2.1, hq.2.2, hf⟩
  · simp only [buildFamImpl, buildE, buildO, forLoop, Stmt.Assigns, false_or, or_assoc] at hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  · simp only [buildFamImpl, buildE, buildO, forLoop, Stmt.Writes] at hB
    simpa using hB

end GraphLinear.NamingMachine
