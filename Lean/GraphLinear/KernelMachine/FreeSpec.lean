import GraphLinear.Kernel.Partition
import GraphLinear.KernelMachine.FreeProg
import GraphLinear.KernelMachine.SeedNames
import GraphLinear.KernelMachine.TreeTravData

/-!
# The block of the free trees: the composition

`FreeItems` collects the contracts of the phases of `freeBlockP` (`countFreeP`,
`freePeelPhase`, `freeParPhase`, `freeKeyPhase`, `freeSortPhase`, `freeKidsPhase`,
`freeOutPhase`, each a WP statement with its cost, its result in terms of the functional layer
`KernelMachine.FreeData`, its frame, its live arrays and its used cells) and the three links to
the specification: the free vertices span a forest (`FreeRows`), the parents computed from the
rounds root every free tree at its centres (`fForest = rootedForest (freeMG G)`), and the output
list is a block of the free trees.

From these, `FreeItems.freeBody_wp` composes the phases inside the scopes of the scratch
arrays (with `forestRank_wp` for the level ranks), and `FreeItems.freeBlock_spec` proves the
contract of the stage `freeBlock`: at most `8000 (n + m + 1)` operations, the output array
`1036` with the block of the free trees and its length in the variable `3200`. The phases cost
at most `4400 (n + 1) + 120 m` operations in total: `4000 (n + 1)` for the level ranks and
linear passes for the rest.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input External Structured Structured.Incidence Decomp HEGraph Kernel
open Routines

/-- **The contracts of the phases and the links of the block of the free trees.** -/
structure FreeItems : Prop where
  /-- The count of the free vertices. -/
  freeCount_wp : ∀ {w n t a : ℕ} {σ : HState} {kd : ℕ → ℕ}, σ.var t = n →
    σ.var (t + 4) = 1 → σ.arr (a + 1003) = tab n kd → n + 2 < 2 ^ w →
    WP w (countFreeP t a) (fun c τ => c ≤ 8 * n + 8 ∧ τ.var (t + 3200) = freeCount n kd ∧
      Keeps (freeCountV t) (fun _ => False) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ
  /-- The rounds of leaf removal. -/
  freePeel_wp : ∀ {w n t a : ℕ} {σ : HState} {H : List (ℕ × ℕ)} {kd : ℕ → ℕ},
    FreeRows n (row H) kd → (∀ p ∈ H, p.1 < n) → σ.var t = n → σ.var (t + 4) = 1 →
    σ.var (t + 3201) = 0 →
    (∀ v < n, ∀ k < deg H v, (σ.arr (a + 2))[off H v + k]? = (row H v)[k]?) →
    σ.arr (a + 3) = tab (n + 1) (off H) → σ.arr (a + 1003) = tab n kd →
    (σ.arr (a + 1100)).length = n → (σ.arr (a + 1101)).length = n →
    (σ.arr (a + 1102)).length = n → 2 * n + H.length + 4 < 2 ^ w →
    WP w (freePeelPhase t a) (fun c τ => c ≤ 40 * n + 20 * H.length + 20 ∧
      τ.arr (a + 1101) = tab n (freeRnd n (row H) kd) ∧
      Keeps (freePeelV t) (fun B => B = a + 1100 ∨ B = a + 1101 ∨ B = a + 1102) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ
  /-- The parents towards the centres and the marks. -/
  freePar_wp : ∀ {w n t a : ℕ} {σ : HState} {H : List (ℕ × ℕ)} {rd : ℕ → ℕ},
    (∀ v < n, ∀ u ∈ row H v, u < n) → (∀ p ∈ H, p.1 < n) → σ.var t = n →
    σ.var (t + 4) = 1 →
    (∀ v < n, ∀ k < deg H v, (σ.arr (a + 2))[off H v + k]? = (row H v)[k]?) →
    σ.arr (a + 3) = tab (n + 1) (off H) → σ.arr (a + 1101) = tab n rd →
    (σ.arr (a + 1103)).length = n → (σ.arr (a + 1104)).length = n →
    2 * n + H.length + 4 < 2 ^ w →
    WP w (freeParPhase t a) (fun c τ => c ≤ 15 * n + 10 * H.length + 10 ∧
      τ.arr (a + 1103) = tab n (freePar (row H) rd) ∧ τ.arr (a + 1104) = tab n (fun _ => 1) ∧
      Keeps (freeParV t) (fun B => B = a + 1103 ∨ B = a + 1104) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ
  /-- The partners and the keys of the trees. -/
  freeKey_wp : ∀ {w n t a : ℕ} {σ : HState} {H : List (ℕ × ℕ)} {kd par rk : ℕ → ℕ},
    (∀ v < n, ∀ u ∈ row H v, u < n) → (∀ p ∈ H, p.1 < n) → σ.var t = n →
    σ.var (t + 4) = 1 → σ.var (t + 3201) = 0 →
    (∀ v < n, ∀ k < deg H v, (σ.arr (a + 2))[off H v + k]? = (row H v)[k]?) →
    σ.arr (a + 3) = tab (n + 1) (off H) → σ.arr (a + 1003) = tab n kd →
    σ.arr (a + 1103) = tab n par → σ.arr (a + 1105) = tab n rk → (∀ v < n, rk v < n) →
    (σ.arr (a + 1106)).length = n → (σ.arr (a + 1107)).length = n →
    (σ.arr (a + 1108)).length = n → 4 * n + H.length + 4 < 2 ^ w →
    WP w (freeKeyPhase t a) (fun c τ => c ≤ 50 * n + 10 * H.length + 10 ∧
      τ.arr (a + 1106) = tab n (freePt (row H) kd par) ∧
      τ.arr (a + 1107) = tab n (freeKey1 n (row H) kd par rk) ∧
      τ.arr (a + 1108) = tab n (freeKey2 (row H) kd par rk) ∧
      τ.var (t + 3204) = freeNT n (row H) kd par rk ∧
      Keeps (freeKeyV t) (fun B => B = a + 1106 ∨ B = a + 1107 ∨ B = a + 1108) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ
  /-- The order of the trees. -/
  freeSort_wp : ∀ {w n t a : ℕ} {σ : HState} {k₁ k₂ : ℕ → ℕ}, σ.var t = n →
    σ.var (t + 4) = 1 → σ.var (t + 3203) = 2 * n + 1 → σ.var (t + 3202) = n + 1 →
    σ.arr (a + 1107) = tab n k₁ → σ.arr (a + 1108) = tab n k₂ →
    (∀ i < n, k₁ i < 2 * n + 1 ∧ k₂ i < n + 1) → (σ.arr (a + 1109)).length = n →
    (∀ i < 5, a + 1120 + i ∉ σ.live) → σ.used + 6 * n + 2 < 2 ^ w → 4 * n + 3 < 2 ^ w →
    WP w (freeSortPhase t a) (fun c τ => c ≤ 70 * n + 60 ∧
      τ.arr (a + 1109) = sortIdx (fun i => k₁ i * (n + 1) + k₂ i) ((2 * n + 1) * (n + 1)) n ∧
      Keeps (freeSortV t) (fun B => B = a + 1109 ∨ a + 1120 ≤ B ∧ B < a + 1125) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ
  /-- The children lists. -/
  freeKids_wp : ∀ {w n t a : ℕ} {σ : HState} {par rk : ℕ → ℕ}, σ.var t = n →
    σ.var (t + 4) = 1 → σ.var (t + 3202) = n + 1 → σ.arr (a + 1103) = tab n par →
    σ.arr (a + 1105) = tab n rk → (∀ i < n, par i < n + 1 ∧ rk i < n) →
    (σ.arr (a + 1110)).length = n → (σ.arr (a + 1111)).length = n + 1 →
    (∀ i < 5, a + 1130 + i ∉ σ.live) → σ.used + 5 * n + 1 < 2 ^ w → 3 * n + 2 < 2 ^ w →
    WP w (freeKidsPhase t a) (fun c τ => c ≤ 70 * n + 70 ∧
      τ.arr (a + 1110) = csort par (n + 1) (sortIdx rk n n) ∧
      τ.arr (a + 1111) = tab (n + 1) (fun c => off (keyed par (sortIdx rk n n)) (c + 1)) ∧
      Keeps (freeKidsV t) (fun B => B = a + 1110 ∨ B = a + 1111 ∨ a + 1130 ≤ B ∧ B < a + 1135)
        σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ
  /-- The output: the centres of the trees of the first `nT` vertices of `ord`, each followed
  by its traversal. -/
  freeOutPhase_wp : ∀ {w n t a : ℕ} {σ : HState} {K Tr : ℕ → List ℕ} {CHL ENL ord : List ℕ} {nT : ℕ}
    {pt : ℕ → ℕ}, σ.var t = n → σ.var (t + 4) = 1 → σ.var (t + 3204) = nT →
    nT ≤ ord.length → nT ≤ n → σ.arr (a + 1109) = ord → σ.arr (a + 1106) = tab n pt →
    (∀ v ∈ ord.take nT, ∀ u ∈ freeBlk pt v, u < n) → ChildTab K CHL ENL (· < n) →
    σ.arr (a + 1110) = CHL → σ.arr (a + 1111) = ENL →
    (∀ v < n, Tr v = v :: (K v).flatMap Tr) →
    (((ord.take nT).flatMap (freeBlk pt)).flatMap Tr).length ≤ (σ.arr (a + 1036)).length →
    (∀ v ∈ (ord.take nT).flatMap (freeBlk pt), (Tr v).length ≤ (σ.arr (a + 1112)).length) →
    a + 1112 ∈ σ.live →
    CHL.length + ENL.length + (σ.arr (a + 1036)).length + (σ.arr (a + 1112)).length + n + 1 <
      2 ^ w →
    WP w (freeOutPhase t a) (fun c τ =>
      c ≤ 16 * (((ord.take nT).flatMap (freeBlk pt)).flatMap Tr).length + 30 * nT + 10 ∧
      (τ.arr (a + 1036)).take (((ord.take nT).flatMap (freeBlk pt)).flatMap Tr).length =
        ((ord.take nT).flatMap (freeBlk pt)).flatMap Tr ∧
      (τ.arr (a + 1036)).length = (σ.arr (a + 1036)).length ∧
      Keeps (freeOutV t) (fun B => B = a + 1036 ∨ B = a + 1112) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ
  /-- The free vertices of a graph span a forest, in the form of the rows. -/
  freeRows_of : ∀ {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ},
    Peel.IsRowsOf G R → FreeRows n R (ext0 (kind G))
  /-- The rounds of leaf removal root every free tree at its centres: the forest of the
  parents computed from the rounds is the rooted forest of the forest of the free trees. -/
  fForest_eq : ∀ {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ},
    Peel.IsRowsOf G R → fForest n R (ext0 (kind G)) = Forest.rootedForest (freeMG G)
  /-- The output list is a block of the free trees. -/
  freeOut_isPartBlock : ∀ {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ},
    Peel.IsRowsOf G R → fForest n R (ext0 (kind G)) = Forest.rootedForest (freeMG G) →
    ∃ L, IsPartBlock G (fun _ => Forest.freeForestCanonRel) (freePart G) L ∧
      L.map Fin.val = freeOut n R (ext0 (kind G)) (fPar n R (ext0 (kind G)))
        (fRk n R (ext0 (kind G)))

/-! ### The scratch arrays of the body -/

/-- The window of the variables of the body. -/
def freeBodyV (t x : ℕ) : Prop := t + 3204 ≤ x ∧ x < t + 3500

/-- The arrays written by the body. -/
def freeBodyA (a B : ℕ) : Prop := B = a + 1036 ∨ a + 1100 ≤ B ∧ B < a + 1300

theorem freeScopes_fst (t a : ℕ) : (freeScopes t a).map Prod.fst =
    [1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112].map
      (a + ·) := rfl

theorem mem_freeScopes {t a : ℕ} {p : ℕ × ℕ} (hp : p ∈ freeScopes t a) :
    a + 1100 ≤ p.1 ∧ p.1 ≤ a + 1112 ∧ (p.2 = t ∨ p = (a + 1111, t + 3202)) := by
  simp only [freeScopes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

theorem freeScopes_len {t a : ℕ} {i : ℕ} (h1 : 1100 ≤ i) (h2 : i ≤ 1112) (h3 : i ≠ 1111) :
    (a + i, t) ∈ freeScopes t a := by
  simp only [freeScopes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    Nat.add_left_cancel_iff, and_true]
  omega

namespace FreeItems

variable (hI : FreeItems) {w n : ℕ}
include hI

section Links

variable {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

theorem fForest_acyclic (hR : Peel.IsRowsOf G R) : (fForest n R (ext0 (kind G))).Acyclic := by
  rw [hI.fForest_eq hR]
  exact Forest.rootAt_acyclic _ _

theorem length_freeOut (hR : Peel.IsRowsOf G R) :
    (freeOut n R (ext0 (kind G)) (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G)))).length =
      #(freePart G) := by
  classical
  obtain ⟨L, hL, hLe⟩ := hI.freeOut_isPartBlock hR (hI.fForest_eq hR)
  obtain ⟨hnd, hmem⟩ := IsPartBlock.nodup_mem hL
  rw [← hLe, List.length_map, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  simp [hmem]

end Links

/-! ### The body -/

section Body

variable {G : Graph n} [DecidableRel G.Adj]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **The contract of the body** (after the allocation of the output array). -/
theorem freeBody_wp {H : List (ℕ × ℕ)} (hRw : Peel.IsRowsOf G (row H))
    (hHn : ∀ p ∈ H, p.1 < n) {t a : ℕ} {ρ : HState}
    (hn : ρ.var t = n) (h1 : ρ.var (t + 4) = 1) (h0 : ρ.var (t + 3201) = 0)
    (hv2 : ρ.var (t + 3202) = n + 1) (hv3 : ρ.var (t + 3203) = 2 * n + 1)
    (a2 : ∀ v < n, ∀ k < deg H v, (ρ.arr (a + 2))[off H v + k]? = (row H v)[k]?)
    (a3 : ρ.arr (a + 3) = tab (n + 1) (off H))
    (a1003 : ρ.arr (a + 1003) = tab n (ext0 (kind G)))
    (aOUT : (ρ.arr (a + 1036)).length = #(freePart G))
    (hl : ∀ i, 1100 ≤ i → i < 1300 → a + i ∉ ρ.live)
    (hcap : ρ.used + 300 * (n + 1) < 2 ^ w) (hw : 4096 * (n + 1) + H.length < 2 ^ w) :
    WP w (freeBody t a) (fun c τ => c ≤ 4400 * (n + 1) + 60 * H.length ∧
      τ.arr (a + 1036) = freeOut n (row H) (ext0 (kind G)) (fPar n (row H) (ext0 (kind G)))
        (fRk n (row H) (ext0 (kind G))) ∧
      Keeps (freeBodyV t) (freeBodyA a) ρ τ ∧ τ.live = ρ.live ∧ τ.used = ρ.used) ρ := by
  have hF := hI.freeRows_of hRw
  have hlt : ∀ v < n, ∀ u ∈ row H v, u < n := hF.sym.lt
  have hac := hI.fForest_acyclic hRw
  have hrk : ∀ v < n, fRk n (row H) (ext0 (kind G)) v < n := fun v hv => fRk_lt hv
  have hpar : ∀ v < n, fPar n (row H) (ext0 (kind G)) v < n + 1 := fun v hv =>
    freePar_lt hlt _ hv
  have hLout := hI.length_freeOut hRw
  have hFn : #(freePart G) ≤ n := by simpa using card_le_univ (freePart G)
  have hnd : ((freeScopes t a).map Prod.fst).Nodup := by
    rw [freeScopes_fst]
    exact (List.nodup_map_iff (add_right_injective a)).2 (by decide)
  have hnl : ∀ p ∈ freeScopes t a, p.1 ∉ ρ.live := fun p hp => by
    have := mem_freeScopes hp
    have h' := hl (p.1 - a) (by omega) (by omega)
    rwa [show a + (p.1 - a) = p.1 by omega] at h'
  have hsum : ((freeScopes t a).map fun p => ρ.var p.2).sum = 13 * n + 1 := by
    simp only [freeScopes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hn, hv2]
    ring
  have hsum1 : ((freeScopes t a).map fun p => ρ.var p.2 + 1).sum = 13 * n + 14 := by
    simp only [freeScopes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hn, hv2]
    ring
  unfold freeBody
  refine SeedNames.wp_scopes_post (freeScopes t a) ρ _ hnd hnl (by rw [hsum]; omega) ?_
  rw [hsum1]
  set σ0 := allocs ρ (freeScopes t a) with hσ0
  have e0arr : ∀ B, ¬ (a + 1100 ≤ B ∧ B ≤ a + 1112) → σ0.arr B = ρ.arr B := fun B hB =>
    allocs_arr_of_not_mem _ _ _ fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      exact hB ⟨(mem_freeScopes hp).1, (mem_freeScopes hp).2.1⟩
  have e0len : ∀ i, 1100 ≤ i → i ≤ 1112 → i ≠ 1111 → (σ0.arr (a + i)).length = n :=
    fun i h1' h2' h3' => by rw [allocs_length _ _ hnd _ (freeScopes_len h1' h2' h3'), hn]
  have e0EN : (σ0.arr (a + 1111)).length = n + 1 := by
    rw [allocs_length _ _ hnd (a + 1111, t + 3202) (by simp [freeScopes]), hv2]
  have e0live : σ0.live = ((freeScopes t a).map Prod.fst).reverse ++ ρ.live :=
    allocs_live _ _
  have e0used : σ0.used = ρ.used + (13 * n + 1) := by
    rw [hσ0, allocs_used _ _ hnd hnl, hsum]
  have K0 : Keeps (freeBodyV t) (freeBodyA a) ρ σ0 :=
    ⟨fun x _ => by rw [hσ0, allocs_var], fun B hB => e0arr B (by unfold freeBodyA at hB; omega),
      allocs_inp _ _, allocs_out _ _, allocs_tape _ _, allocs_head _ _⟩
  -- the facts kept along the body
  have kv : ∀ {τ : HState}, Keeps (freeBodyV t) (freeBodyA a) ρ τ →
      τ.var t = n ∧ τ.var (t + 4) = 1 ∧
      τ.var (t + 3201) = 0 ∧ τ.var (t + 3202) = n + 1 ∧ τ.var (t + 3203) = 2 * n + 1 :=
    fun K => ⟨by rw [K.var _ (by unfold freeBodyV; omega), hn],
      by rw [K.var _ (by unfold freeBodyV; omega), h1],
      by rw [K.var _ (by unfold freeBodyV; omega), h0],
      by rw [K.var _ (by unfold freeBodyV; omega), hv2],
      by rw [K.var _ (by unfold freeBodyV; omega), hv3]⟩
  have ka : ∀ {τ : HState}, Keeps (freeBodyV t) (freeBodyA a) ρ τ →
      (∀ v < n, ∀ k < deg H v, (τ.arr (a + 2))[off H v + k]? = (row H v)[k]?) ∧
      τ.arr (a + 3) = tab (n + 1) (off H) ∧ τ.arr (a + 1003) = tab n (ext0 (kind G)) :=
    fun K => ⟨by rw [K.arr _ (by unfold freeBodyA; omega)]; exact a2,
      by rw [K.arr _ (by unfold freeBodyA; omega), a3],
      by rw [K.arr _ (by unfold freeBodyA; omega), a1003]⟩
  have hlive : ∀ i, 1120 ≤ i → i < 1300 → a + i ∉ σ0.live := fun i hi hi' => by
    rw [e0live, List.mem_append, List.mem_reverse, freeScopes_fst, List.mem_map]
    rintro (⟨j, hj, e⟩ | h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      omega
    · exact hl i (by omega) hi' h
  -- the phases
  unfold freePhases
  rw [wp_seq]
  obtain ⟨b0, b4, b01, -, -⟩ := kv K0
  obtain ⟨c2, c3, c1003⟩ := ka K0
  refine (hI.freePeel_wp (σ := σ0) hF hHn b0 b4 b01 c2 c3 c1003
    (e0len 1100 le_rfl (by omega) (by omega))
    (e0len 1101 (by omega) (by omega) (by omega)) (e0len 1102 (by omega) (by omega) (by omega))
    (by omega)).mono ?_
  rintro c₁ τ₁ ⟨hc₁, hRD₁, Kp₁, hl₁, hu₁⟩
  have K₁ : Keeps (freeBodyV t) (freeBodyA a) ρ τ₁ := K0.trans (Kp₁.mono
    (fun x hx => by unfold freePeelV at hx; unfold freeBodyV; omega)
    (fun B hB => by unfold freeBodyA; omega))
  have r₁ : ∀ i, 1103 ≤ i → i ≤ 1112 → τ₁.arr (a + i) = σ0.arr (a + i) := fun i h h' =>
    Kp₁.arr _ (by omega)
  rw [wp_seq]
  obtain ⟨b0, b4, -, -, -⟩ := kv K₁
  obtain ⟨c2, c3, -⟩ := ka K₁
  refine (hI.freePar_wp (σ := τ₁) hlt hHn b0 b4 c2 c3 hRD₁
    (by rw [r₁ 1103 le_rfl (by omega)]; exact e0len 1103 (by omega) (by omega) (by omega))
    (by rw [r₁ 1104 (by omega) (by omega)]; exact e0len 1104 (by omega) (by omega) (by omega))
    (by omega)).mono ?_
  rintro c₂ τ₂ ⟨hc₂, hP₂, hM₂, Kp₂, hl₂, hu₂⟩
  have K₂ : Keeps (freeBodyV t) (freeBodyA a) ρ τ₂ := K₁.trans (Kp₂.mono
    (fun x hx => by unfold freeParV at hx; unfold freeBodyV; omega)
    (fun B hB => by unfold freeBodyA; omega))
  have r₂ : ∀ i, 1105 ≤ i → i ≤ 1112 → τ₂.arr (a + i) = σ0.arr (a + i) := fun i h h' => by
    rw [Kp₂.arr _ (by omega), r₁ i (by omega) h']
  rw [wp_seq]
  obtain ⟨b0, -, -, -, -⟩ := kv K₂
  refine (forestRank_wp (N := n) (par := fPar n (row H) (ext0 (kind G))) (mark := fun _ => 1)
    (σ := τ₂) hac (fun v hv => by omega) (by simp only [win]; omega) b0 hP₂ hM₂
    (by rw [r₂ 1105 le_rfl (by omega)]; exact e0len 1105 (by omega) (by omega) (by omega))
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by omega)
    (fun i hi => by
      rw [hl₂, hl₁, Nat.add_assoc]
      exact hlive (1200 + i) (by omega) (by omega))
    (by rw [hu₂, hu₁, e0used]; omega) (by omega)).mono ?_
  rintro c₃ τ₃ ⟨hc₃, hRK₃, Kp₃, hl₃, hu₃⟩
  have K₃ : Keeps (freeBodyV t) (freeBodyA a) ρ τ₃ := K₂.trans (Kp₃.mono
    (fun x hx => by simp only [win] at hx; unfold freeBodyV; omega)
    (fun B hB => by unfold freeBodyA; omega))
  have r₃ : ∀ i, i ≠ 1105 → 1100 ≤ i → i < 1200 → τ₃.arr (a + i) = τ₂.arr (a + i) :=
    fun i h h' h'' => Kp₃.arr _ (by omega)
  rw [wp_seq]
  obtain ⟨b0, b4, b01, -, -⟩ := kv K₃
  obtain ⟨c2, c3, c1003⟩ := ka K₃
  refine (hI.freeKey_wp (σ := τ₃) (par := fPar n (row H) (ext0 (kind G)))
    (rk := fRk n (row H) (ext0 (kind G))) hlt hHn b0 b4 b01 c2 c3 c1003
    (by rw [r₃ 1103 (by omega) (by omega) (by omega)]; exact hP₂) hRK₃ hrk
    (by rw [r₃ 1106 (by omega) (by omega) (by omega), r₂ 1106 (by omega) (by omega)]
        exact e0len 1106 (by omega) (by omega) (by omega))
    (by rw [r₃ 1107 (by omega) (by omega) (by omega), r₂ 1107 (by omega) (by omega)]
        exact e0len 1107 (by omega) (by omega) (by omega))
    (by rw [r₃ 1108 (by omega) (by omega) (by omega), r₂ 1108 (by omega) (by omega)]
        exact e0len 1108 (by omega) (by omega) (by omega))
    (by omega)).mono ?_
  rintro c₄ τ₄ ⟨hc₄, hPT₄, hK1₄, hK2₄, hNT₄, Kp₄, hl₄, hu₄⟩
  have K₄ : Keeps (freeBodyV t) (freeBodyA a) ρ τ₄ := K₃.trans (Kp₄.mono
    (fun x hx => by unfold freeKeyV at hx; unfold freeBodyV; omega)
    (fun B hB => by unfold freeBodyA; omega))
  have r₄ : ∀ i, (i < 1106 ∨ 1108 < i) → τ₄.arr (a + i) = τ₃.arr (a + i) := fun i h =>
    Kp₄.arr _ (by omega)
  rw [wp_seq]
  obtain ⟨b0, b4, -, b02, b03⟩ := kv K₄
  refine (hI.freeSort_wp (σ := τ₄) b0 b4 b03 b02 hK1₄ hK2₄
    (fun i hi => ⟨freeKey1_lt hrk hi, freeKey2_lt hlt hrk hi⟩)
    (by rw [r₄ 1109 (by omega), r₃ 1109 (by omega) (by omega) (by omega),
          r₂ 1109 (by omega) (by omega)]
        exact e0len 1109 (by omega) (by omega) (by omega))
    (fun i hi => by
      rw [hl₄, hl₃, hl₂, hl₁, Nat.add_assoc]
      exact hlive (1120 + i) (by omega) (by omega))
    (by rw [hu₄, hu₃, hu₂, hu₁, e0used]; omega) (by omega)).mono ?_
  rintro c₅ τ₅ ⟨hc₅, hORD₅, Kp₅, hl₅, hu₅⟩
  have K₅ : Keeps (freeBodyV t) (freeBodyA a) ρ τ₅ := K₄.trans (Kp₅.mono
    (fun x hx => by unfold freeSortV at hx; unfold freeBodyV; omega)
    (fun B hB => by unfold freeBodyA; omega))
  have r₅ : ∀ i, i ≠ 1109 → (i < 1120 ∨ 1125 ≤ i) → τ₅.arr (a + i) = τ₄.arr (a + i) :=
    fun i h h' => Kp₅.arr _ (by omega)
  rw [wp_seq]
  obtain ⟨b0, b4, -, b02, -⟩ := kv K₅
  refine (hI.freeKids_wp (σ := τ₅) (par := fPar n (row H) (ext0 (kind G)))
    (rk := fRk n (row H) (ext0 (kind G))) b0 b4 b02
    (by rw [r₅ 1103 (by omega) (by omega), r₄ 1103 (by omega),
          r₃ 1103 (by omega) (by omega) (by omega)]; exact hP₂)
    (by rw [r₅ 1105 (by omega) (by omega), r₄ 1105 (by omega)]; exact hRK₃)
    (fun i hi => ⟨hpar i hi, hrk i hi⟩)
    (by rw [r₅ 1110 (by omega) (by omega), r₄ 1110 (by omega),
          r₃ 1110 (by omega) (by omega) (by omega), r₂ 1110 (by omega) (by omega)]
        exact e0len 1110 (by omega) (by omega) (by omega))
    (by rw [r₅ 1111 (by omega) (by omega), r₄ 1111 (by omega),
          r₃ 1111 (by omega) (by omega) (by omega), r₂ 1111 (by omega) (by omega)]
        exact e0EN)
    (fun i hi => by
      rw [hl₅, hl₄, hl₃, hl₂, hl₁, Nat.add_assoc]
      exact hlive (1130 + i) (by omega) (by omega))
    (by rw [hu₅, hu₄, hu₃, hu₂, hu₁, e0used]; omega) (by omega)).mono ?_
  rintro c₆ τ₆ ⟨hc₆, hCH₆, hEN₆, Kp₆, hl₆, hu₆⟩
  have K₆ : Keeps (freeBodyV t) (freeBodyA a) ρ τ₆ := K₅.trans (Kp₆.mono
    (fun x hx => by unfold freeKidsV at hx; unfold freeBodyV; omega)
    (fun B hB => by unfold freeBodyA; omega))
  have r₆ : ∀ i, i ≠ 1110 → i ≠ 1111 → (i < 1130 ∨ 1135 ≤ i) →
      τ₆.arr (a + i) = τ₅.arr (a + i) := fun i h h' h'' => Kp₆.arr _ (by omega)
  obtain ⟨b0, b4, -, -, -⟩ := kv K₆
  have hNT₆ : τ₆.var (t + 3204) = freeNT n (row H) (ext0 (kind G))
      (fPar n (row H) (ext0 (kind G))) (fRk n (row H) (ext0 (kind G))) := by
    rw [Kp₆.var _ (by unfold freeKidsV; omega), Kp₅.var _ (by unfold freeSortV; omega), hNT₄]
  have hO₆ : τ₆.arr (a + 1036) = ρ.arr (a + 1036) := by
    rw [r₆ 1036 (by omega) (by omega) (by omega), r₅ 1036 (by omega) (by omega),
      r₄ 1036 (by omega), Kp₃.arr _ (by omega), Kp₂.arr _ (by omega), Kp₁.arr _ (by omega),
      e0arr _ (by omega)]
  have hS₆ : (τ₆.arr (a + 1112)).length = n := by
    rw [r₆ 1112 (by omega) (by omega) (by omega), r₅ 1112 (by omega) (by omega),
      r₄ 1112 (by omega), r₃ 1112 (by omega) (by omega) (by omega),
      r₂ 1112 (by omega) (by omega)]
    exact e0len 1112 (by omega) (by omega) (by omega)
  have hroot : ∀ v ∈ ((freeOrd n (row H) (ext0 (kind G)) (fPar n (row H) (ext0 (kind G)))
      (fRk n (row H) (ext0 (kind G)))).take (freeNT n (row H) (ext0 (kind G))
        (fPar n (row H) (ext0 (kind G))) (fRk n (row H) (ext0 (kind G))))).flatMap
          (freeBlk (freePt (row H) (ext0 (kind G)) (fPar n (row H) (ext0 (kind G))))),
      v < n ∧ fPar n (row H) (ext0 (kind G)) v = 0 := by
    intro v hv
    obtain ⟨x, hx, hvx⟩ := List.mem_flatMap.1 hv
    obtain ⟨hlead, hxn⟩ := freeLead_of_mem_take hlt hrk hx
    exact mem_freeBlk hlt hlead hxn hvx
  have hCHl : (csort (fPar n (row H) (ext0 (kind G))) (n + 1)
      (sortIdx (fRk n (row H) (ext0 (kind G))) n n)).length = n := by
    rw [length_csort fun x hx => hpar x ((FreeTrav.mem_sortIdx hrk).1 hx), length_sortIdx hrk]
  refine (hI.freeOutPhase_wp (σ := τ₆) (K := kidsOf (fPar n (row H) (ext0 (kind G)))
    (fRk n (row H) (ext0 (kind G))) n) (Tr := freeTr n (fPar n (row H) (ext0 (kind G)))
    (fRk n (row H) (ext0 (kind G)))) b0 b4 hNT₆
    (by rw [(freeOrd_perm hlt hrk).length_eq, List.length_range]; exact freeNT_le _ _)
    (freeNT_le _ _)
    (by rw [r₆ 1109 (by omega) (by omega) (by omega)]; exact hORD₅)
    (by rw [r₆ 1106 (by omega) (by omega) (by omega), r₅ 1106 (by omega) (by omega)]
        exact hPT₄)
    (fun v hv u hu => (hroot u (List.mem_flatMap.2 ⟨v, hv, hu⟩)).1)
    (childTab_kidsOf hpar hrk) hCH₆ hEN₆ (fun v hv => freeTr_eq hac hrk hv)
    (by rw [hO₆, aOUT]; exact hLout.le)
    (fun v hv => by
      obtain ⟨hvn, hv0⟩ := hroot v hv
      rw [hS₆]
      refine length_freeTr_le hac ⟨v, hvn⟩ ?_
      simp [forestOf, hv0])
    (by rw [hl₆, hl₅, hl₄, hl₃, hl₂, hl₁, e0live]; simp [freeScopes])
    (by rw [hCHl, length_tab, hO₆, aOUT, hS₆]; omega)).mono ?_
  rintro c₇ τ₇ ⟨hc₇, hOUT₇, hOl₇, Kp₇, hl₇, hu₇⟩
  have K₇ : Keeps (freeBodyV t) (freeBodyA a) ρ τ₇ := K₆.trans (Kp₇.mono
    (fun x hx => by unfold freeOutV at hx; unfold freeBodyV; omega)
    (fun B hB => by unfold freeBodyA; omega))
  have hfree : ∀ B, B ∈ ρ.live → (SeedNames.frees τ₇ (freeScopes t a)).arr B = τ₇.arr B :=
    fun B hB => SeedNames.frees_arr_of_not_mem _ _ _ fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      exact hnl p hp hB
  have hτl : τ₇.live = ((freeScopes t a).map Prod.fst).reverse ++ ρ.live := by
    rw [hl₇, hl₆, hl₅, hl₄, hl₃, hl₂, hl₁, e0live]
  obtain ⟨hfl, -⟩ := SeedNames.frees_live_used τ₇ (freeScopes t a) ρ.live hnd hnl hτl
  have hOUTeq : τ₇.arr (a + 1036) = freeOut n (row H) (ext0 (kind G))
      (fPar n (row H) (ext0 (kind G))) (fRk n (row H) (ext0 (kind G))) := by
    have hlen : (τ₇.arr (a + 1036)).length = (freeOut n (row H) (ext0 (kind G))
        (fPar n (row H) (ext0 (kind G))) (fRk n (row H) (ext0 (kind G)))).length := by
      rw [hOl₇, hO₆, aOUT, hLout]
    exact (List.take_of_length_le (le_of_eq hlen)).symm.trans hOUT₇
  have hnot : ∀ B, B ∈ ρ.live → B ≠ a + 1036 → ¬ freeBodyA a B := fun B hB hB' h => by
    rcases h with h | h
    · exact hB' h
    · have h' := hl (B - a) (by omega) (by omega)
      rw [show a + (B - a) = B by omega] at h'
      exact h' hB
  have hnm : ∀ B, freeBodyA a B ∨ B ∉ (freeScopes t a).map Prod.fst := fun B => by
    by_cases h : B ∈ (freeScopes t a).map Prod.fst
    · left
      rw [freeScopes_fst, List.mem_map] at h
      obtain ⟨j, hj, rfl⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      unfold freeBodyA
      omega
    · exact Or.inr h
  refine ⟨?_, ?_, ?_, hfl, ?_⟩
  · have := freeNT_le (n := n) (R := row H) (kd := ext0 (kind G))
      (fPar n (row H) (ext0 (kind G))) (fRk n (row H) (ext0 (kind G)))
    have hL7 : (((freeOrd n (row H) (ext0 (kind G)) (fPar n (row H) (ext0 (kind G)))
        (fRk n (row H) (ext0 (kind G)))).take (freeNT n (row H) (ext0 (kind G))
          (fPar n (row H) (ext0 (kind G))) (fRk n (row H) (ext0 (kind G))))).flatMap
            (freeBlk (freePt (row H) (ext0 (kind G)) (fPar n (row H) (ext0 (kind G)))))).flatMap
              (freeTr n (fPar n (row H) (ext0 (kind G))) (fRk n (row H) (ext0 (kind G)))) =
        freeOut n (row H) (ext0 (kind G)) (fPar n (row H) (ext0 (kind G)))
          (fRk n (row H) (ext0 (kind G))) := rfl
    rw [hL7, hLout] at hc₇
    nlinarith
  · rw [SeedNames.frees_arr_of_not_mem _ _ _ (by rw [freeScopes_fst]; simp)]
    exact hOUTeq
  · refine K₇.trans ⟨fun x _ => by rw [SeedNames.frees_var], fun B hB => ?_,
      SeedNames.frees_inp _ _, SeedNames.frees_out _ _, SeedNames.frees_tape _ _,
      SeedNames.frees_head _ _⟩
    exact SeedNames.frees_arr_of_not_mem _ _ _ ((hnm B).resolve_left hB)
  · unfold HState.used
    rw [hfl]
    refine usedOf_congr fun B hB => ?_
    rw [hfree B hB]
    by_cases hB' : B = a + 1036
    · subst hB'
      rw [hOl₇, hO₆]
    · rw [K₇.arr B (hnot B hB hB')]

end Body

/-! ### The stage -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The contract of the stage `freeBlock`.** -/
theorem freeBlock_spec (R : Procs) (hR : R.freeBlock = freeBlockP) :
    StageSpec (fun G _ es _ _ t a => freeBlock G es R t a) fun G _ ℓ => KernelAccepts G ℓ := by
  intro n G _ es ℓ U loc t a w hes hacc hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, -, -⟩ := hp
  have hn : σ.var t = n :=
    hH.var_eq (x := 0) (by unfold VL; mem_tac) (by simp [freeBlock, freeBlockShape])
  have h1 : σ.var (t + 4) = 1 :=
    hH.var_eq (by unfold VL; mem_tac) (by simp [freeBlock, freeBlockShape])
  have a2 := hH.1 (2, fun l => l.length = (half (vals es)).length ∧ ∀ v < n,
      ∀ k < deg (half (vals es)) v, l[off (half (vals es)) v + k]? = (rows es v)[k]?)
    (List.mem_append_left _ (by unfold FL0; mem_tac)) (by simp [freeBlock, freeBlockShape])
  have a3 : σ.arr (a + 3) = tab (n + 1) (off (half (vals es))) :=
    hH.arr_eq (List.mem_append_left _ (by unfold FL0; mem_tac))
      (by simp [freeBlock, freeBlockShape])
  have a1003 : σ.arr (a + 1003) = List.ofFn (kind G) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [freeBlock, freeBlockShape])
  rw [TreeTrav.ofFn_eq_tab] at a1003
  have hdl : ∀ i, (1100 ≤ i ∧ i < 1300) ∨ i = 1036 → a + i ∉ σ.live := fun i hi =>
    hdead _ ⟨i, by
      rcases hi with hi | rfl
      · exact Or.inl (by simp only [freeBlock, freeBlockShape, sc, List.mem_range'_1]; omega)
      · exact Or.inr (by simp [freeBlock, freeBlockShape]), rfl⟩
  have hcap' : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  have hRw : Peel.IsRowsOf G (row (half (vals es))) := Peel.isRowsOf_row_half hes
  have hHn : ∀ p ∈ half (vals es), p.1 < n := fst_mem_half fun e he => by
    obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
    exact ⟨e'.1.2, e'.2.2⟩
  have hHl : (half (vals es)).length = 2 * es.length := by
    rw [length_half]; simp [vals]
  have hX : 4096 * (n + es.length + 1) < 2 ^ w := hw
  have hFn : #(freePart G) ≤ n := by simpa using card_le_univ (freePart G)
  show WP w (R.freeBlock t a k) (fun c τ' => Q c τ'.out) σ
  rw [hR, freeBlockP, wp_seq]
  refine (hI.freeCount_wp (σ := σ) hn h1 a1003 (by omega)).mono ?_
  rintro c₀ σ₁ ⟨hc₀, hF₁, Kc, hl₁, hu₁⟩
  have hn₁ : σ₁.var t = n := by rw [Kc.var _ (by unfold freeCountV; omega), hn]
  have h1₁ : σ₁.var (t + 4) = 1 := by rw [Kc.var _ (by unfold freeCountV; omega), h1]
  rw [freeCount_eq] at hF₁
  wp_simp [hn₁, h1₁, hF₁]
  refine ⟨by omega, by omega, by rw [hl₁]; exact hdl 1036 (Or.inr rfl), by rw [hu₁]; omega, ?_⟩
  set ρ₂ := (((σ₁.setVar (t + 3201) 0).setVar (t + 3202) (n + 1)).setVar (t + 3203)
    (n + 1 + n)).alloc (a + 1036) #(freePart G) with hρ₂
  have e₂ : ∀ i, i ≠ 1036 → σ.arr (a + i) = ρ₂.arr (a + i) := fun i hi => by
    rw [hρ₂, HState.alloc_arr, ite_eq_right (by omega)]
    simp only [HState.setVar_arr]
    exact (Kc.arr _ id).symm
  have hv₂ : ∀ x, x ≠ t + 3201 → x ≠ t + 3202 → x ≠ t + 3203 → ρ₂.var x = σ₁.var x :=
    fun x h1' h2' h3' => by simp [hρ₂, h1', h2', h3']
  have hl₂ : ρ₂.live = (a + 1036) :: σ.live := by simp [hρ₂, hl₁]
  have hu₂ : ρ₂.used = σ.used + #(freePart G) := by
    rw [hρ₂, HState.used_alloc _ (by simpa [hl₁] using hdl 1036 (Or.inr rfl))]
    simp [hu₁]
  refine (hI.freeBody_wp (H := half (vals es)) hRw hHn (ρ := ρ₂)
    (by rw [hv₂ _ (by omega) (by omega) (by omega), hn₁])
    (by rw [hv₂ _ (by omega) (by omega) (by omega), h1₁]) (by simp [hρ₂])
    (by simp [hρ₂]) (by simp [hρ₂]; omega)
    (by rw [← e₂ 2 (by omega)]; exact a2.2) (by rw [← e₂ 3 (by omega), a3])
    (by rw [← e₂ 1003 (by omega), a1003]) (by simp [hρ₂])
    (fun i h h' => by rw [hl₂]; simp only [List.mem_cons, not_or]
                      exact ⟨by omega, hdl i (Or.inl ⟨h, h'⟩)⟩)
    (by rw [hu₂]; omega) (by rw [hHl]; omega)).mono ?_
  rintro c₁ τ ⟨hc₁, hO, Kb, hlb, hub⟩
  obtain ⟨L, hL, hLe⟩ := hI.freeOut_isPartBlock hRw (hI.fForest_eq hRw)
  have hVL : (VL G es ℓ U).map Prod.fst =
      [0, 1, 4, 998, 999, 1000, 1001, 1002, 1220, 1221, 1222, 1400, 1800, 1801, 1802, 2900,
        3200] := rfl
  have hVLn : ((VL G es ℓ U).map Prod.fst).Nodup := by rw [hVL]; decide
  have h3200 : ((3200, #(freePart G)) : ℕ × ℕ) ∈ VL G es ℓ U := by unfold VL; mem_tac
  have h1036 : ((1036, fun l => ∃ L, IsPartBlock G (fun _ => Forest.freeForestCanonRel)
      (freePart G) L ∧ l = L.map Fin.val) : ℕ × (List ℕ → Prop)) ∈ FL G es ℓ loc :=
    mem_FLK (by unfold FLK; mem_tac)
  have vτ : ∀ x, ¬ (t + 3200 ≤ x ∧ x < t + 3500) → τ.var x = σ.var x := fun x hx => by
    rw [Kb.var _ (by unfold freeBodyV; omega), hv₂ _ (by omega) (by omega) (by omega),
      Kc.var _ (by unfold freeCountV; omega)]
  have aτ : ∀ B, B ≠ a + 1036 → (B < a + 1100 ∨ a + 1300 ≤ B) → τ.arr B = σ.arr B :=
    fun B hB hB' => by
      rw [Kb.arr _ (by unfold freeBodyA; omega), hρ₂, HState.alloc_arr, ite_eq_right hB]
      simp only [HState.setVar_arr]
      exact Kc.arr _ id
  refine (hk (fun h => h) τ ⟨⟨fun p hp hi => ?_, fun p hp hi => ?_⟩, ?_, ?_⟩).mono
    fun c' τ' hq => hQ _ _ _ ?_ (by simpa using hq)
  · have hi' : p.1 = 1036 := by simpa [freeBlock, freeBlockShape] using hi
    obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp h1036 hi'
    exact ⟨L, hL, hO.trans (by rw [hLe])⟩
  · have hi' : p.1 = 3200 := by simpa [freeBlock, freeBlockShape] using hi
    obtain rfl := eq_of_fst_eq hVLn hp h3200 hi'
    show τ.var (t + 3200) = #(freePart G)
    rw [Kb.var _ (by unfold freeBodyV; omega), hv₂ _ (by omega) (by omega) (by omega), hF₁]
  · rw [Kb.inp]
    simp only [hρ₂, HState.alloc_inp, HState.setVar_inp]
    exact Kc.inp
  · refine ⟨fun x hx => vτ x hx, fun B hB => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hB1 : B ≠ a + 1036 := fun h =>
        hB ⟨1036, Or.inr (by simp [freeBlock, freeBlockShape]), h⟩
      have hB2 : B < a + 1100 ∨ a + 1300 ≤ B := by
        by_contra hc
        refine hB ⟨B - a, Or.inl ?_, by omega⟩
        simp only [freeBlock, freeBlockShape, sc, List.mem_range'_1]
        omega
      exact aτ B hB1 hB2
    · rw [hlb, hl₂]
      simp [freeBlock, freeBlockShape, Shape.new]
    · rw [hub, hu₂]
      simp [freeBlock]
    · rw [Kb.out]
      simp only [hρ₂, HState.alloc_out, HState.setVar_out]
      exact Kc.out
    · rw [Kb.tape]
      simp only [hρ₂, HState.alloc_tape, HState.setVar_tape]
      exact Kc.tape
    · rw [Kb.head]
      simp only [hρ₂, HState.alloc_head, HState.setVar_head]
      exact Kc.head
  · show _ ≤ 8000 * (n + es.length + 1) + c'
    rw [hHl] at hc₁
    omega

end FreeItems

end GraphLinear.KernelMachine
