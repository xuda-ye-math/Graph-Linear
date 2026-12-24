import GraphLinear.Dense.Contracts
import GraphLinear.Dense.PropStepFinal
import GraphLinear.Dense.PropStepLinks
import GraphLinear.Dense.PropStepStage1
import GraphLinear.Dense.PropStepStage2
import GraphLinear.Dense.PropStepStage3

/-!
# One step of the propagation phase on the word RAM

`propStep t a v d` computes the state `k + 1` of the propagation phase from the state `k`
(propagation def::steps): the cells of the active list by a counting sort of its indices by
colour, the batch of the singleton cells appended to the names in colour order, the kept list
with its codes, the positions of the neighbours of the kept vertices in the batch by a scan of
the rows of the batch and a counting sort of the pairs, the shortlex ranks of these lists and
the dense ranks of the pairs (old colour, list rank).

`propStep_good`: from the state `k`, with the step counter `k + 1` a word, the step costs at
most `600 (1 + |S_{k-1}| + ∑_{x ∈ A_k} deg x)` operations (`stepWork`) and gives the state
`k + 1` in the frame of a stage; `propStep_word`: the conclusion of the contract
`PropStepSpec` under the hypothesis `k + 1 < 2 ^ w`; `propStep_spec`: the contract
`PropStepSpec`, whose hypothesis `k < b n` makes the step counter `k + 1` a word.
-/

namespace GraphLinear.Dense.PropStep

open Finset Machine Scales Input Structured Structured.Incidence Refine Propagation Pilot
  Routines
open scoped Classical

variable {w n : ℕ}

/-- **One step of the propagation phase** (variables `v + 20, …, v + 119`, scratch arrays
`d + 20, …, d + 99`). -/
def propStep (t a v d : ℕ) : Stmt :=
  stage1 t v d (stage2 t a v d (stage3 t v d (finishStep t v d)))

/-! ### Small facts -/

theorem getD_of_take {L M : List ℕ} {s i : ℕ} (h : L.take s = M) (hi : i < s)
    (hM : i < M.length) : L[i]?.getD 0 = M[i] := by
  have := congrArg (·[i]?) h
  simp only [List.getElem?_take, hi, ↓reduceIte] at this
  rw [this, List.getElem?_eq_getElem hM, Option.getD_some]

theorem take_tab {N m : ℕ} (f : ℕ → ℕ) (h : N ≤ m) : (tab m f).take N = tab N f := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
  simp [tab]

theorem take_tab_ite {N m : ℕ} {f g : ℕ → ℕ} {L : List ℕ} (hN : N ≤ m) (hL : L.length = N)
    (h : ∀ i (hi : i < L.length), f i = L[i]) :
    (tab m fun q => if q < N then f q else g q).take N = L := by
  rw [take_tab _ hN]
  refine List.ext_getElem (by simp [hL]) fun i h₁ h₂ => ?_
  simp only [length_tab] at h₁
  simp only [tab, List.getElem_map, List.getElem_range, h₁, ↓reduceIte]
  exact h i h₂

theorem length_flatten_fam {P : List (ℕ × ℕ)} {N : ℕ} (hP : ∀ p ∈ P, p.1 < N) :
    (fam P N).flatten.length = P.length := by
  rw [← map_csort_pairs, List.length_map, length_csort, List.length_range]
  intro i hi
  have hi' := List.mem_range.1 hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map]
  exact hP _ (List.getElem_mem hi')

theorem Good.frees {v d : ℕ} {X : Graph n} {c : Fin n → ℕ} {k : ℕ} {σ : HState} :
    ∀ (L : List ℕ) {ρ : HState}, Good v d X c k σ ρ → (∀ A ∈ L, d + 20 ≤ A ∧ A < d + 100) →
      Good v d X c k σ (L.foldl (fun ρ A => ρ.free A) ρ)
  | [], _, h, _ => h
  | A :: L, _, h, hL => Good.frees L (h.free (hL A (by simp))) fun B hB => hL B (by simp [hB])

theorem names_succ (X : Graph n) (c : Fin n → ℕ) (k : ℕ) :
    (stateAt X c (k + 1)).names = (stateAt X c k).names ++ (stateAt X c k).batch := by
  rw [stateAt_succ]
  rfl

theorem Sset_succ_eq_kept (X : Graph n) (c : Fin n → ℕ) (k : ℕ) :
    Sset X c (k + 1) = (stateAt X c k).kept := by
  rw [Sset, stateAt_succ]
  rfl

theorem b_le (n : ℕ) : b n ≤ n + 1 := by
  refine Nat.clog_le_of_le_pow ?_
  have := Nat.lt_two_pow_self (n := n + 1)
  omega

/-! ### The step -/

/-- **One step of the propagation phase.** From the state `k`, with the step counter `k + 1` a
word, the step costs at most `600 (1 + |S_{k-1}| + ∑_{x ∈ A_k} deg x)` operations and gives the
state `k + 1`; it keeps the live arrays and changes only the variables `v + 6, …, v + 199`, the
arrays `d + 3, …, d + 6` and the scratch arrays (`Good`). -/
theorem propStep_good {M t a v d : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {c : Fin n → ℕ} {k : ℕ} {σ : HState} (hes : IsEdgeList X es) (hc : ∀ x, c x < n)
    (hE : Env w M t a v d n (Incidence.vals es) σ) (hP : PropAt v d X c k σ)
    (hkw : k + 1 < 2 ^ w) :
    WP w (propStep t a v d) (fun cost ρ => cost ≤ 600 * stepWork X c k ∧ ρ.live = σ.live ∧
      Good v d X c k σ ρ) σ := by
  obtain ⟨ht, hda⟩ := hE.sep
  obtain ⟨l, hnd, hset, hv7, h5, h6, h4⟩ := hP.act
  have hvl : (vals es).length = es.length := by simp [vals]
  have hcap := hE.cap
  rw [hvl] at hcap
  set s := l.length with hs_def
  set st := stateAt X c k with hst
  set nn := st.names.length with hnn_def
  set H := half (vals es) with hH_def
  have hHl : H.length = 2 * es.length := by rw [hH_def, length_half, hvl]
  have hl5 : (σ.arr (d + 5)).length = n := hE.len 5 (by omega) (by omega) (by omega)
  have hl6 : (σ.arr (d + 6)).length = n := hE.len 6 (by omega) (by omega) (by omega)
  have hl3 : (σ.arr (d + 3)).length = n := hE.len 3 (by omega) (by omega) (by omega)
  have hsn : s ≤ n := by simpa using hnd.length_le_card
  set key : ℕ → ℕ := fun i => (σ.arr (d + 6))[i]?.getD 0 with hkey_def
  set vtx : ℕ → ℕ := fun i => (σ.arr (d + 5))[i]?.getD 0 with hvtx_def
  have hEn : Enum X c k l vtx key :=
    ⟨hnd, hset, fun i hi => (getD_of_take h5 hi (by simpa using hi)).trans (by simp),
      fun i hi => (getD_of_take h6 hi (by simpa using hi)).trans (by simp)⟩
  set Kf := keptList l key with hKf
  set WN := st.batch.map Fin.val with hWN
  set KN := Kf.map Fin.val with hKN
  set N := Kf.length with hN_def
  set D := (WN.map (deg H)).sum with hD_def
  set P := pairsUpTo (stCode KN) (row H) WN WN.length with hP_def
  have hWK : WN.length + N = s := by
    rw [hWN, List.length_map]; exact length_batch_add hEn hc
  have hnW : nn + WN.length ≤ n := by
    rw [hWN, List.length_map]; exact length_names_succ_le X c k
  have hv : ∀ e ∈ vals es, e.1 < n ∧ e.2 < n := by
    intro e he
    simp only [vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  have hHn : ∀ p ∈ H, p.1 < n := fst_mem_half hv
  have hWn : ∀ x ∈ WN, x < n := fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.2
  have hWnd : WN.Nodup := (sortByColour_nodup _ _).map Fin.val_injective
  have hDH : D ≤ H.length := sum_deg_le hHn hWnd hWn
  have hPD : P.length ≤ D := by
    have := length_pairsUpTo_row (code := stCode KN) (H := H) (W := WN) (j := WN.length) le_rfl
    rwa [List.take_of_length_le le_rfl] at this
  have hcN : ∀ y, stCode KN y ≤ N := fun y => (stCode_le KN y).trans (by simp [hKN, hN_def])
  have hPN : ∀ p ∈ P, p.1 < N := fun p hp => (mem_pairsUpTo hcN hp).1
  have hPM : ∀ p ∈ P, p.2 < WN.length := fun p hp => (mem_pairsUpTo hcN hp).2
  have hwork : stepWork X c k = 1 + s + D := stepWork_eq hEn hes
  have hRn : ∀ x < n, ∀ y ∈ row H x, y < n := fun x hx y hy =>
    ((mem_row_half_iff_adj hes ⟨x, hx⟩ y).1 hy).1
  have hKfn : Kf.Nodup := nodup_keptList hEn hc
  have hcolK : ∀ q (hq : q < N), colAt X c k Kf[q] < s := fun q hq => by
    have hm : Kf[q] ∈ st.kept := by
      rw [← toFinset_keptList hEn hc, List.mem_toFinset]; exact List.getElem_mem hq
    have := colAt_lt_card X c hc k ((filter_subset _ _) hm)
    rwa [hEn.card] at this
  have hfam : fam P N = Kf.map (positionsIn X st.batch) := by
    have := fam_eq hes st.batch Kf hKfn
    rw [show (Kf.map Fin.val).length = N from List.length_map ..] at this
    exact this
  have hrows := hE.rows
  -- the final postcondition
  set Q : ℕ → HState → Prop := fun cost ρ => cost ≤ 600 * stepWork X c k ∧ ρ.live = σ.live ∧
    Good v d X c k σ ρ with hQ_def
  have hQ : ∀ c c' ρ, c ≤ c' → Q c' ρ → Q c ρ := fun c c' ρ h ⟨h1, h2, h3⟩ => ⟨by omega, h2, h3⟩
  -- the first stage
  refine stage1_wp (n := n) (nn := nn) (key := key) (vtx := vtx) (c0 := stCode (l.map Fin.val))
    (old := fun j => (σ.arr (d + 3))[j]?.getD 0) hQ ht hv7 hE.rows.var_one hP.nn hsn
    (eq_tab hl6) (eq_tab hl5) (fun i hi => hEn.key_lt hc hi)
    (fun i hi => by rw [hEn.vtx i hi]; exact l[i].2) (nodup_map_sortIdx hEn hc)
    (by rw [show (wIdx key s).length = WN.length by
          rw [hWN, ← map_wIdx_eq_batch hEn hc, List.length_map]]; exact hnW)
    (eq_tab hl3) h4 (fun i h20 h25 => hE.scratch i h20 (by omega)) (by omega) (by omega)
    fun τ₁ h₁ => ?_
  -- after the first stage
  have v₁ : ∀ x, ¬ win v 20 45 x → τ₁.var x = σ.var x := h₁.keeps.var
  have a₁ : ∀ B, ¬ (B = d + 3 ∨ B = d + 4 ∨ d + 20 ≤ B ∧ B ≤ d + 25) → τ₁.arr B = σ.arr B :=
    h₁.keeps.arr
  have hnw₁ : τ₁.var (v + 43) = WN.length := by rw [h₁.nw, wPre_eq hEn hc]
  have hnk₁ : τ₁.var (v + 44) = N := by rw [h₁.nk, kPre_eq hEn hc, List.length_map]
  have h1₁ : τ₁.var (t + 4) = 1 := by rw [v₁ _ (by simp only [win]; omega), hrows.var_one]
  have hnn₁ : τ₁.var (v + 6) = nn := by rw [v₁ _ (by simp only [win]; omega), hP.nn]
  have hcode₁ : τ₁.arr (d + 4) = tab n (stCode KN) := by
    rw [h₁.codes]; exact tab_congr fun y _ => codePre_eq hEn hc y
  have hnames₁ : ∀ j < WN.length, (τ₁.arr (d + 3))[nn + j]?.getD 0 = WN.getD j 0 := by
    intro j hj
    rw [h₁.names, getD_tab _ (by omega), namePre, wPre_eq hEn hc, ← hWN]
    simp only [show nn ≤ nn + j by omega, show nn + j < nn + WN.length by omega, and_self,
      ↓reduceIte, Nat.add_sub_cancel_left]
  have hKC₁ : ∀ q (hq : q < N), (τ₁.arr (d + 25))[q]?.getD 0 = colAt X c k Kf[q] := by
    intro q hq
    rw [h₁.kc, getD_tab _ (by omega), cPre_eq hEn hc,
      List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_map]
  have hl3₁ : (τ₁.arr (d + 3)).length = n := by rw [h₁.names, length_tab]
  have hU₁ := h₁.used
  have hL₁ := h₁.live
  have hl24₁ : τ₁.arr (d + 24) = tab s fun q => KN.getD q 0 := by
    rw [h₁.kv, kPre_eq hEn hc]
  -- the second stage
  refine stage2_wp (n := n) (nn := nn) (D := D) (N := N) (M := WN.length) (H := H) (W := WN)
    (code := stCode KN) (fun c c' ρ h hq => hQ _ _ _ (by omega) hq) ht hda rfl hnw₁ hnk₁ h1₁
    hnn₁ hnames₁ (by omega) hnW hWn hWnd
    (by rw [a₁ _ (by omega)]; exact hrows.offs)
    (fun x hx r hr => by rw [a₁ _ (by omega)]; exact hrows.placed.2.2 x hx r hr)
    (by rw [a₁ _ (by omega)]; exact hrows.placed.2.1) hHn hRn hcode₁ hcN rfl
    (fun i hi hi' => by
      rw [hL₁]
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        hE.scratch i (by omega) (by omega)⟩)
    (by rw [hU₁, hHl]; omega) (by rw [hHl]; omega) fun τ₂ h₂ => ?_
  rw [← hP_def] at h₂
  have v₂ : ∀ x, ¬ win v 20 80 x → τ₂.var x = τ₁.var x := h₂.keeps.var
  have a₂ : ∀ B, ¬ (d + 26 ≤ B ∧ B ≤ d + 32) → τ₂.arr B = τ₁.arr B := h₂.keeps.arr
  have hlsM : ∀ ls ∈ fam P N, ∀ x ∈ ls, x < WN.length := by
    intro ls hls x hx
    simp only [fam, List.mem_map, List.mem_range] at hls
    obtain ⟨q, -, rfl⟩ := hls
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact hPM p (List.mem_filter.1 hp).1
  have hfl : (fam P N).flatten.length = P.length := length_flatten_fam hPN
  -- the third stage
  refine stage3_wp (s := s) (N := N) (M := WN.length) (ls := fam P N)
    (fun c c' ρ h hq => hQ _ _ _ (by omega) hq) ht (length_fam P N) hlsM
    (by rw [h₂.v44, hnk₁]) (by rw [h₂.nl, hfl]) (by rw [h₂.v43, hnw₁])
    (by rw [v₂ _ (by simp only [win]; omega), v₁ _ (by simp only [win]; omega), hv7])
    (by rw [v₂ _ (by simp only [win]; omega), h1₁]) h₂.offs h₂.ents
    (fun q hq => by rw [a₂ _ (by omega), hKC₁ q hq]; exact hcolK q hq)
    (by rw [a₂ _ (by omega), h₁.kc, length_tab]; omega)
    (fun i hi hi' => by
      rw [h₂.live, hL₁]
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, hE.scratch i (by omega) (by omega)⟩)
    (by rw [h₂.used, hU₁, hfl]; rw [hHl] at hDH; omega) fun τ₃ h₃ => ?_
  have V₃ : ∀ x, ¬ win v 20 120 x → τ₃.var x = σ.var x := fun x hx => by
    rw [h₃.keeps.var x (by simp only [win] at hx ⊢; omega),
      v₂ x (by simp only [win] at hx ⊢; omega), v₁ x (by simp only [win] at hx ⊢; omega)]
  have A₃ : ∀ B, ¬ (d + 26 ≤ B ∧ B < d + 100) → τ₃.arr B = τ₁.arr B := fun B hB => by
    rw [h₃.keeps.arr B (by omega), a₂ B (by omega)]
  have A₃' : ∀ B, ¬ (B = d + 3 ∨ B = d + 4 ∨ d + 20 ≤ B ∧ B < d + 100) →
      τ₃.arr B = σ.arr B := fun B hB => by
    rw [A₃ B (by omega), a₁ B (by omega)]
  have h44₃ : τ₃.var (v + 44) = N := by
    rw [h₃.keeps.var _ (by simp only [win]; omega), h₂.v44, hnk₁]
  have h43₃ : τ₃.var (v + 43) = WN.length := by
    rw [h₃.keeps.var _ (by simp only [win]; omega), h₂.v43, hnw₁]
  have h6v₃ : τ₃.var (v + 6) = nn := by rw [V₃ _ (by simp only [win]; omega)]; exact hP.nn
  have h8₃ : τ₃.var (v + 8) = k := by rw [V₃ _ (by simp only [win]; omega)]; exact hP.step
  have h1₃ : τ₃.var (t + 4) = 1 := by
    rw [V₃ _ (by simp only [win]; omega)]; exact hrows.var_one
  have h5₃ : (τ₃.arr (d + 5)).length = n := by rw [A₃' _ (by omega), hl5]
  have h6₃ : (τ₃.arr (d + 6)).length = n := by rw [A₃' _ (by omega), hl6]
  have h24₃ : τ₃.arr (d + 24) = tab s fun q => KN.getD q 0 := by rw [A₃ _ (by omega), hl24₁]
  -- the last stage
  refine (finishStep_wp (N := N) ht h44₃ h1₃ (by omega) (by omega)
    (by rw [h24₃, length_tab]; omega) (by rw [h₃.rk, length_tab]) (by omega)
    (by rw [h6v₃, h43₃]; omega) (by rw [h8₃]; omega)).mono
    fun c₄ τ₄ ⟨hc₄, h5₄, h6₄, h7₄, h6v₄, h8₄, K₄, hL₄, hU₄⟩ => ?_
  have A₄ : ∀ B, B ≠ d + 5 → B ≠ d + 6 → τ₄.arr B = τ₃.arr B := fun B h5 h6 =>
    K₄.arr B (by omega)
  have h3₄ : τ₄.arr (d + 3) = τ₁.arr (d + 3) := by
    rw [A₄ _ (by omega) (by omega), A₃ _ (by omega)]
  have h4₄ : τ₄.arr (d + 4) = tab n (stCode KN) := by
    rw [A₄ _ (by omega) (by omega), A₃ _ (by omega), hcode₁]
  have hNn : N ≤ n := by omega
  have hold : ∀ j < nn, (σ.arr (d + 3))[j]?.getD 0 = (st.names.map Fin.val).getD j 0 := by
    intro j hj
    rw [getD_of_take hP.names hj (by simpa using hj),
      List.getD_eq_getElem _ _ (by simpa using hj)]
  have hkc : ∀ q (hq : q < Kf.length), (τ₂.arr (d + 25))[q]?.getD 0 = colAt X c k Kf[q] :=
    fun q hq => by rw [a₂ _ (by omega)]; exact hKC₁ q hq
  have hG : Good v d X c k σ τ₄ := by
    refine ⟨⟨?_, ?_, ?_, Kf, hKfn, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [h8₄, h8₃]
    · rw [h6v₄, h6v₃, h43₃, names_succ, List.length_append, hWN, List.length_map]
    · rw [h3₄, h₁.names, names_succ, List.length_append]
      exact take_namePre hEn hc hold
    · rw [Sset_succ_eq_kept, toFinset_keptList hEn hc]
    · exact h7₄
    · rw [h5₄, h5₃]
      refine take_tab_ite hNn (by simp) fun i hi => ?_
      simp only [List.length_map] at hi
      rw [h24₃, getD_tab _ (by omega), List.getD_eq_getElem _ _ (by simpa [hKN] using hi)]
    · rw [h6₄, h6₃]
      refine take_tab_ite hNn (by simp) fun i hi => ?_
      simp only [List.length_map] at hi
      rw [h₃.rk, getD_tab _ (by omega), List.getElem_map, hfam]
      exact rankBy_eq_colAt hEn hc hkc hi
    · exact h4₄
    · exact (((h₁.keeps.mono (fun x h => by simp only [win] at h ⊢; omega)
        fun B h => by omega).trans
        (h₂.keeps.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by omega)).trans
        (h₃.keeps.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by omega)).trans
        (K₄.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by omega)
    · intro i hi hi'
      obtain rfl | rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      · rw [h3₄, hl3₁]
      · rw [h4₄, length_tab]
      · rw [h5₄, length_tab, h5₃]
      · rw [h6₄, length_tab, h6₃]
  have hGρ := Good.frees [d + 60, d + 34, d + 33, d + 32, d + 31, d + 29, d + 30, d + 28,
    d + 27, d + 26, d + 25, d + 24, d + 22, d + 23, d + 21, d + 20] hG fun A hA => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      omega
  simp only [hQ_def]
  refine ⟨?_, ?_, hGρ⟩
  · rw [hwork, hfl]
    omega
  · simp [frees1, frees2, frees3, hL₄, h₃.live, h₂.live, hL₁]

/-! ### The contract -/

/-- **One step of the propagation phase from the state `k`, `k + 1` a word**: the conclusion
of the contract `PropStepSpec` for every step whose successor counter `k + 1` is a word. -/
theorem propStep_word {w M t a v d n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {c : Fin n → ℕ} {k : ℕ} {σ : HState} (hes : IsEdgeList X es) (hc : ∀ x, c x < n)
    (hE : Env w M t a v d n (Incidence.vals es) σ) (hP : PropAt v d X c k σ)
    (hkw : k + 1 < 2 ^ w) :
    WP w (propStep t a v d) (fun cost τ => cost ≤ 600 * stepWork X c k ∧
      PropAt v d X c (k + 1) τ ∧ Fr 6 False v d σ τ) σ :=
  (propStep_good hes hc hE hP hkw).dead_nil.mono fun _ _ ⟨⟨hc', hl, hG⟩, hd⟩ =>
    ⟨hc', hG.prop, hG.fr hE hl hd⟩

end GraphLinear.Dense.PropStep

namespace GraphLinear.Dense

open Finset Scales Input Structured Propagation Pilot

/-- **One step of the propagation phase meets its contract**: from the state `k < b n` to
the state `k + 1`, in at most `600 * stepWork` operations. -/
theorem propStep_spec : PropStepSpec PropStep.propStep := by
  intro w M t a v d n X es c k σ hes hc hE hP hk
  refine PropStep.propStep_word hes hc hE hP ?_
  have := hE.cap
  have := PropStep.b_le n
  omega

end GraphLinear.Dense
