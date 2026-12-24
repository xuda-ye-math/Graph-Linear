import GraphLinear.PhasesMachine.CompNew

/-!
# The components of the cut matrix on the word RAM: the scan and the contract

`compsCode v d` allocates the marks (`u` cells, the scoped array `d + 300`), scans the points
`x = 0, …, u - 1` (`scanBody`: an unmarked point opens a new component), and stores the last
offset into `COFF`. `ScanAt` is the invariant of the scan after the points below `x`; at the end
the found lists are the components of `offDiag E` (`Dense.Comp.found_final` with the input
`noNames`), every point has its component index in `CID`, and the cost is at most
`27 u + 11 h_E + 7` operations. `compsImpl_spec`: the contract `CompsSpec`.
-/

namespace GraphLinear.PhasesMachine

namespace CompSearch

open Finset Blocks Structured Routines BlocksMachine Dense.Comp
open scoped Classical

variable {u : ℕ} {E : Mat u}

/-- The component routine: the scope of the marks, the scan of the points, the last offset. -/
def compsCode (v d : ℕ) : Stmt :=
  .scope (d + 300) (v + 1000) <| .seq (.const (v + 214) 0) <| .seq (.const (v + 1201) 0) <|
  .seq (forLoop (v + 1203) (v + 1000) (v + 1204) (v + 204) (scanBody v d))
    (.store (d + 109) (v + 214) (v + 1201))

/-- The variables of the routine. -/
def WC (v : ℕ) (x : ℕ) : Prop := x = v + 214 ∨ win v 1200 1400 x

/-- **The scan after the points below `x`**: the components `Ts` found so far, the queue holding
their points with their indices, their number in `v + 214`, their offsets in `COFF`, and the
frame from the state `σ₁` after the allocation of the marks. -/
structure ScanAt (v d u : ℕ) (E : Mat u) (σ₁ : HState) (x : ℕ) (Ts : List (List (Fin u)))
    (ρ : HState) : Prop where
  found : Found (offDiag E) (noNames u) x Ts
  queue : QAt v d u (Ts.flatten.map Fin.val) (cidOf Ts) ρ
  nc : ρ.var (v + 214) = Ts.length
  coff : (ρ.arr (d + 109)).take Ts.length = tab Ts.length (offs (Ts.map (List.map Fin.val)))
  fr : Fr (WC v) (BN d) σ₁ ρ

theorem ScanAt.setVar {v d x : ℕ} {Ts : List (List (Fin u))} {σ₁ ρ : HState}
    (h : ScanAt v d u E σ₁ x Ts ρ) {y : ℕ} (hy : win v 1200 1400 y) (hy' : y ≠ v + 1201)
    (a : ℕ) : ScanAt v d u E σ₁ x Ts (ρ.setVar y a) := by
  have hy2 : y ≠ v + 214 := by simp only [win] at hy; omega
  exact ⟨h.found, h.queue.of_eq (by simp [Ne.symm hy']) (by simp) (by simp) (by simp),
    by simp [Ne.symm hy2, h.nc], by simpa using h.coff,
    h.fr.trans (Fr.setVar _ (Or.inr hy) _)⟩

/-- **One point of the scan.** -/
theorem scanBody_wp {w v d : ℕ} (hE : IsSymmOn E univ) {x : ℕ} {Ts : List (List (Fin u))}
    {σ₁ ρ : HState} (hC1 : Ctx w v d u E σ₁) (hS : ScanAt v d u E σ₁ x Ts ρ) (hx : x < u)
    (h03 : ρ.var (v + 1203) = x) :
    WP w (scanBody v d) (fun c ρ' => ∃ Ts', ScanAt v d u E σ₁ (x + 1) Ts' ρ' ∧
      c + gainN E (Ts.flatten.map Fin.val) ≤ 11 + gainN E (Ts'.flatten.map Fin.val)) ρ := by
  have hC := hC1.of_fr hS.fr (by simp [WC, win]) (by simp [WC, win]) (by simp [BN, BS])
    (by simp [BN, BS])
  obtain ⟨m1, m2⟩ := hS.queue.mark hx
  by_cases hxF : x ∈ Ts.flatten.map Fin.val
  · have hxT : (⟨x, hx⟩ : Fin u) ∈ Ts.flatten := by
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hxF
      rwa [show y = ⟨x, hx⟩ from Fin.ext e] at hy
    wp_simp [scanBody, h03, m2, hxF]
    refine ⟨m1, Ts, ?_, by omega⟩
    have hS' := hS.setVar (y := v + 1205) (by simp only [win]; omega) (by omega) 1
    exact ⟨hS'.found.skip hx (Or.inr hxT), hS'.queue, hS'.nc, hS'.coff, hS'.fr⟩
  · have hxT : (⟨x, hx⟩ : Fin u) ∉ Ts.flatten := fun h =>
      hxF (List.mem_map.2 ⟨_, h, rfl⟩)
    wp_simp [scanBody, h03, m2, hxF]
    refine ⟨m1, ?_⟩
    have hS' := hS.setVar (y := v + 1205) (by simp only [win]; omega) (by omega) 0
    have hC' := hC1.of_fr hS'.fr (by simp [WC, win]) (by simp [WC, win]) (by simp [BN, BS])
      (by simp [BN, BS])
    refine (newComp_wp hE hC' hS'.found hx hxT hS'.queue (by simp [h03]) hS'.nc
      hS'.coff).mono fun c ρ' ⟨cur, hF', hq', h14', hco', hc, hfr⟩ =>
        ⟨Ts ++ [cur], ⟨hF', hq', by simpa using h14', by simpa using hco', ?_⟩, by omega⟩
    exact hS'.fr.trans (hfr.mono (fun y hy => by
      simp only [WN, WS, WC, win] at hy ⊢; omega) fun B hB => hB)

/-- A table read entry by entry is a prefix. -/
theorem ofFn_prefix {n : ℕ} {f : Fin n → ℕ} {L : List ℕ} (h : ∀ i : Fin n, L[i.val]? = some (f i)) :
    List.ofFn f <+: L := by
  refine List.prefix_iff_eq_take.2 (List.ext_getElem? fun i => ?_)
  rw [List.length_ofFn, List.getElem?_take]
  by_cases hi : i < n
  · simp only [hi, ite_true]
    rw [h ⟨i, hi⟩, List.getElem?_ofFn]
    simp [hi]
  · simp only [hi, ite_false]
    rw [List.getElem?_ofFn]
    simp [hi]

end CompSearch

open Finset Blocks Structured Routines BlocksMachine CompSearch Dense.Comp
open scoped Classical

/-- **The routine `comps`**: the components of the cut matrix by breadth-first search over its
rows. -/
def compsImpl : ℕ → ℕ → Stmt := compsCode

/-- **The contract of `comps`.** -/
theorem compsImpl_spec : CompsSpec compsImpl := by
  intro w v d u E σ hu hh h1 hE hrows hl108 hl109 hl110 hdead hcap
  have hd0 := hdead 0 (by omega)
  simp only [Nat.add_zero] at hd0
  set σ₁ := σ.alloc (d + 300) u with hσ₁
  have hC1 : Ctx w v d u E σ₁ :=
    ⟨hrows.of_eq (by simp [hσ₁]) (by simp [hσ₁]), by simp [hσ₁, h1], by simp [hσ₁, hu],
      by simpa [hσ₁] using hl108, by simpa [hσ₁] using hl109, by simpa [hσ₁] using hl110,
      by omega⟩
  have hsum := sum_rowN E
  refine (wp_scope_fr (Q := fun k τ => k ≤ 150 * (u + onesOn E univ + 1) ∧ CompsAt v d E τ)
    hd0.1 hd0.2 hu (by omega) ?_).mono fun k τ ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩
  rw [← hσ₁]
  wp_simp [compsCode]
  set ρ₀ := (σ₁.setVar (v + 214) 0).setVar (v + 1201) 0 with hρ₀
  have hS0 : ScanAt v d u E σ₁ 0 [] ρ₀ := by
    refine ⟨Found.zero, ⟨by simp [hρ₀], by simp, ?_, by simp, List.nodup_nil, by simp⟩,
      by simp [hρ₀], by simp, ?_⟩
    · simp [hρ₀, hσ₁, replicate_eq_tab]
    · rw [hρ₀]; fr_close [WC, win, BN, BS]
  refine forLoop_wp_gain u (fun k g ρ => ∃ Ts, ScanAt v d u E σ₁ k Ts ρ ∧
      g = gainN E (Ts.flatten.map Fin.val)) 11 (by omega) (by omega) (by omega) (by omega)
    (by omega)
    (by simp [CompSearch.scanBody, CompSearch.newComp, CompSearch.step, CompSearch.entry,
      forLoop, Stmt.Assigns])
    (by simp [CompSearch.scanBody, CompSearch.newComp, CompSearch.step, CompSearch.entry,
      forLoop, Stmt.Assigns])
    (by simp [CompSearch.scanBody, CompSearch.newComp, CompSearch.step, CompSearch.entry,
      forLoop, Stmt.Assigns])
    (by simp [hρ₀, hσ₁, hu]) (by simp [hρ₀, hσ₁, h1]) (by omega)
    (fun k g ρ a ⟨Ts, hS, hg⟩ => ⟨Ts, hS.setVar (by simp only [win]; omega) (by omega) a, hg⟩)
    (fun k g ρ a ⟨Ts, hS, hg⟩ => ⟨Ts, hS.setVar (by simp only [win]; omega) (by omega) a, hg⟩)
    ⟨[], hS0, by simp [gainN]⟩ (fun k g ρ hk ⟨Ts, hS, hg⟩ hi _ _ => ?_)
    (fun c g ρ hc ⟨Ts, hS, hg⟩ _ _ _ _ => ?_)
  · exact (scanBody_wp hE hC1 hS hk hi).mono fun c ρ' ⟨Ts', hS', hc'⟩ =>
      ⟨_, by rw [hg]; exact hc', Ts', hS', rfl⟩
  · -- the end of the scan
    obtain ⟨F, hF⟩ : ∃ F, F = Ts.flatten.map Fin.val := ⟨_, rfl⟩
    have hq := hS.queue
    rw [← hF] at hq hg
    have hFl : F.length ≤ u := hq.length_le
    have hTsF : Ts.length ≤ F.length := by
      rw [hF, List.length_map]; exact length_le_length_flatten fun T hT => hS.found.ne_nil hT
    have hC := hC1.of_fr hS.fr (by simp [WC, win]) (by simp [WC, win]) (by simp [BN, BS])
      (by simp [BN, BS])
    have hcoffl := hC.lcoff
    have hg' : g ≤ 12 * u + 11 * onesOn E univ := by
      rw [hg, gainN]
      have := sum_length_le (R := rowN E) hq.nodup hq.lt
      rw [ofsR, hsum] at this
      omega
    wp_simp [hS.nc, hq.tl]
    refine ⟨by omega, ?_, ?_⟩
    · refine ⟨by omega, Ts, ?_, by simp [hS.nc], ?_, ?_, ?_⟩
      · obtain ⟨h1', h2', h3'⟩ := found_final hS.found
        exact ⟨h1', h2', fun T => by rw [← components_noNames]; exact h3' T⟩
      · simp only [HState.free_arr, HState.setArr_arr, show d + 110 ≠ d + 300 by omega,
          show d + 110 ≠ d + 109 by omega, ite_false]
        rw [← hF]
        exact List.prefix_iff_eq_take.2 hq.cl.symm
      · simp only [HState.free_arr, HState.setArr_arr, show d + 109 ≠ d + 300 by omega,
          ite_true, ite_false]
        refine List.prefix_iff_eq_take.2 ?_
        rw [length_tab, take_set_succ (by omega), hS.coff, tab_succ]
        have e := offs_length_eq (Ts.map (List.map Fin.val))
        rw [List.length_map, ← List.map_flatten, ← hF] at e
        rw [e]
      · simp only [HState.free_arr, HState.setArr_arr, show d + 108 ≠ d + 300 by omega,
          show d + 108 ≠ d + 109 by omega, ite_false]
        refine ofFn_prefix fun a => ?_
        have haF : a.val ∈ F := by
          rw [hF]
          exact List.mem_map.2 ⟨a, (hS.found.reached a).2
            ⟨a, a.2, mem_rest_noNames a, .refl _⟩, rfl⟩
        rw [hq.cid _ haF, cidOf]
        congr 2
        funext T
        simp only [List.mem_map, decide_eq_decide]
        exact ⟨fun ⟨b, hb, e⟩ => by rwa [show b = a from Fin.ext e] at hb, fun h => ⟨a, h, rfl⟩⟩
    · exact (Code.fr_set (hS.fr.mono (fun y hy => by simp only [WC] at hy ⊢; omega)
        fun B hB => by simp only [BN, BS] at hB ⊢; omega) (by simp) _ _)

end GraphLinear.PhasesMachine
