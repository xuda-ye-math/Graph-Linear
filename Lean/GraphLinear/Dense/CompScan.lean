import GraphLinear.Dense.CompStart
import GraphLinear.Routines.Keeps

/-!
# The search for the components on the word RAM: the scan of the vertices

`search a v d` finds the components of the graph induced on the remaining vertices
(records prop::residual, step 1): with the visited marks in the scoped array `d + 20`, it scans
the vertices `x = 0, …, n - 1` (`scanBody`); a remaining vertex (nonzero mark in `d + 4`) that
is not visited yet starts a new component (`newComp_wp`). The vertices are appended to the
array `d + 12` component by component, the offsets of the components are stored in the array
`d + 13` and their number in the variable `v + 9`.

`ScanAt` is the invariant of the scan after the vertices below `x`; `search_wp`: at the end the
list `Ts` of the found components satisfies `Found X I n Ts`, in at most `27 n + 24 m + 7`
operations.
-/

namespace GraphLinear.Dense.Comp

open Finset Input Structured Routines Machine
open scoped Classical

variable {w : ℕ}

/-- One vertex `x` (in `v + 42`) of the scan: a remaining vertex that is not visited yet starts
a new component. -/
def scanBody (a v d : ℕ) : Stmt :=
  .seq (.load (v + 43) (d + 4) (v + 42)) <|
  .ite (v + 43) (.seq (.load (v + 44) (d + 20) (v + 42)) (.ite (v + 44) .skip (newComp a v d)))
    .skip

/-- The search for the components: the scan of the vertices with the visited marks in the
scoped array `d + 20`, then the last offset. -/
def search (a v d : ℕ) : Stmt :=
  .scope (d + 20) (v + 22) <| .seq (.const (v + 9) 0) <| .seq (.const (v + 40) 0) <|
  .seq (forLoop (v + 42) (v + 22) (v + 45) (v + 21) (scanBody a v d))
    (.store (d + 13) (v + 9) (v + 40))

variable {n : ℕ} {X : Graph n} {I : Residual.Input n}

/-- The state of the scan after the vertices below `x`, relative to the state `ρ₀` at its
start: the components `Ts` found so far, the queue holding their vertices, their number and
offsets; only the arrays `d + 12`, `d + 13`, `d + 20` and the variables `v + 9`,
`v + 40, …, v + 56` have changed. -/
structure ScanAt (v d n : ℕ) (X : Graph n) (I : Residual.Input n) (ρ₀ : HState) (x : ℕ)
    (Ts : List (List (Fin n))) (ρ : HState) : Prop where
  found : Found X I x Ts
  queue : QueueOf v d n (Ts.flatten.map Fin.val) ρ
  nc : ρ.var (v + 9) = Ts.length
  offs13 : (ρ.arr (d + 13)).take Ts.length = tab Ts.length (offs (Ts.map fun T => T.map (·.val)))
  len13 : (ρ.arr (d + 13)).length = n + 1
  arr : ∀ B, B ≠ d + 12 → B ≠ d + 13 → B ≠ d + 20 → ρ.arr B = ρ₀.arr B
  var : ∀ y, y ≠ v + 9 → (y < v + 40 ∨ v + 56 < y) → ρ.var y = ρ₀.var y

theorem ScanAt.setVar {v d x : ℕ} {ρ₀ ρ : HState} {Ts : List (List (Fin n))}
    (h : ScanAt v d n X I ρ₀ x Ts ρ) {y : ℕ} (hy : v + 41 ≤ y) (hy' : y ≤ v + 56) (z : ℕ) :
    ScanAt v d n X I ρ₀ x Ts (ρ.setVar y z) :=
  ⟨h.found, h.queue.of_eq (by simp; omega) (by simp) (by simp), by simp [h.nc]; omega,
    by simpa using h.offs13, by simpa using h.len13, fun B h₁ h₂ h₃ => by simp [h.arr B h₁ h₂ h₃],
    fun u h₁ h₂ => by
      simp only [HState.setVar_apply]; split_ifs <;> first | omega | exact h.var u h₁ h₂⟩

/-- **One vertex of the scan.** -/
theorem scanBody_wp {a v d : ℕ} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) {x : ℕ}
    {Ts : List (List (Fin n))} {ρ₀ ρ : HState} (hS : ScanAt v d n X I ρ₀ x Ts ρ) (hx : x < n)
    (h42 : ρ.var (v + 42) = x) (hR : RowsAt a n (rowsN es) ρ₀) (h0 : ρ₀.var (v + 20) = 0)
    (h1 : ρ₀.var (v + 21) = 1) (h4 : (ρ₀.arr (d + 4)).length = n)
    (hmk : ∀ z, (ρ₀.arr (d + 4))[z]?.getD 0 = markFn I z)
    (hw : 2 * es.length + n + 1 < 2 ^ w) (ha : a + 4 ≤ d ∨ d + 100 ≤ a) :
    WP w (scanBody a v d) (fun c ρ' => ∃ Ts', ScanAt v d n X I ρ₀ (x + 1) Ts' ρ' ∧
      c + gain (rowsN es) (Ts.flatten.map Fin.val) ≤
        12 + gain (rowsN es) (Ts'.flatten.map Fin.val)) ρ := by
  have e4 : ρ.arr (d + 4) = ρ₀.arr (d + 4) := hS.arr _ (by omega) (by omega) (by omega)
  have hm : (ρ.arr (d + 4))[x]?.getD 0 = markFn I x := by rw [e4, hmk]
  rw [scanBody, wp_seq, wp_load]
  refine ⟨by rw [h42, e4, h4]; exact hx, ?_⟩
  rw [wp_ite]
  simp only [HState.setVar_apply, ↓reduceIte, h42, hm]
  have hS1 := hS.setVar (y := v + 43) (by omega) (by omega) (markFn I x)
  split_ifs with hmx
  · rw [wp_skip]
    have hnot : (⟨x, hx⟩ : Fin n) ∉ Residual.rest I := by
      intro h; rw [markFn_val ⟨x, hx⟩] at hmx; simp [h] at hmx
    exact ⟨Ts, ⟨hS1.found.skip hx (Or.inl hnot), hS1.queue, hS1.nc, hS1.offs13, hS1.len13,
      hS1.arr, hS1.var⟩, by omega⟩
  · have hxs : (⟨x, hx⟩ : Fin n) ∈ Residual.rest I := by
      by_contra h; rw [markFn_val ⟨x, hx⟩] at hmx; simp [h] at hmx
    have hvis : (ρ.arr (d + 20))[x]?.getD 0 = if x ∈ Ts.flatten.map Fin.val then 1 else 0 := by
      rw [hS.queue.vis, getD_tab _ hx]
    rw [wp_seq, wp_load]
    refine ⟨by
      simp only [HState.setVar_arr, HState.setVar_apply, show v + 42 ≠ v + 43 by omega,
        ↓reduceIte, h42]
      rw [hS.queue.vis, length_tab]; exact hx, ?_⟩
    rw [wp_ite]
    simp only [HState.setVar_apply, HState.setVar_arr, ↓reduceIte,
      show v + 42 ≠ v + 43 by omega, h42, hvis]
    have hS2 := hS1.setVar (y := v + 44) (by omega) (by omega)
      (if x ∈ Ts.flatten.map Fin.val then 1 else 0)
    by_cases hxF : x ∈ Ts.flatten.map Fin.val
    · simp only [hxF, ↓reduceIte, one_ne_zero, wp_skip]
      have hmemF : (⟨x, hx⟩ : Fin n) ∈ Ts.flatten := by
        obtain ⟨y, hy, e⟩ := List.mem_map.1 hxF
        obtain rfl : y = ⟨x, hx⟩ := Fin.ext e
        exact hy
      simp only [hxF, ↓reduceIte] at hS2
      exact ⟨Ts, ⟨hS2.found.skip hx (Or.inr hmemF), hS2.queue, hS2.nc, hS2.offs13, hS2.len13,
        hS2.arr, hS2.var⟩, by omega⟩
    · simp only [hxF, ↓reduceIte] at hS2 ⊢
      have hsF : (⟨x, hx⟩ : Fin n) ∉ Ts.flatten := fun h => hxF (List.mem_map_of_mem h)
      refine (newComp_wp hes hS2.found hx hxs hsF
        (hR.of_eq (hS2.arr _ (by omega) (by omega) (by omega))
          (hS2.arr _ (by omega) (by omega) (by omega))) hS2.queue
        (by simp [h42]) hS2.nc hS2.offs13 hS2.len13
        (by rw [hS2.var _ (by omega) (by omega), h0]) (by rw [hS2.var _ (by omega) (by omega), h1])
        (by rw [hS2.arr _ (by omega) (by omega) (by omega), h4])
        (fun z => by rw [hS2.arr _ (by omega) (by omega) (by omega), hmk]) hw ha).mono
        fun c ρ' ⟨cur, hF', hq', h9', h13', h13l', hc, ha', hv'⟩ => ⟨Ts ++ [cur],
          ⟨hF', hq', by simpa using h9', by simpa using h13', h13l',
            fun B h₁ h₂ h₃ => by rw [ha' B h₁ h₂ h₃, hS2.arr B h₁ h₂ h₃],
          fun y h₁ h₂ => by rw [hv' y h₁ (by omega) (by omega) (by omega), hS2.var y h₁ h₂]⟩,
          by omega⟩

/-- The last offset of a family completes the table of its offsets. -/
theorem take_set_offs_last {A : List ℕ} {ls : List (List ℕ)}
    (hA : A.take ls.length = tab ls.length (offs ls)) (hl : ls.length < A.length) :
    (A.set ls.length ls.flatten.length).take (ls.length + 1) = tab (ls.length + 1) (offs ls) := by
  rw [take_set_succ hl, hA, tab_succ, offs_length_eq]

/-- The gain of a list of distinct vertices: at most `11 n + 24 m`. -/
theorem gain_le {es : List (Fin n × Fin n)} {F : List ℕ} (hF : F.Nodup) (hlt : ∀ z ∈ F, z < n) :
    gain (rowsN es) F ≤ 11 * n + 24 * es.length := by
  have h₁ := length_le_of_nodup hF hlt
  have h₂ : (F.map fun x => (rowsN es x).length).sum ≤ 2 * es.length := by
    rw [← ofsR_rowsN]; exact sum_length_le hF hlt
  rw [gain]
  omega

/-- **The search for the components.** -/
theorem search_wp {a v d : ℕ} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) {σ : HState}
    (hR : RowsAt a n (rowsN es) σ) (h0 : σ.var (v + 20) = 0) (h1 : σ.var (v + 21) = 1)
    (h22 : σ.var (v + 22) = n) (h4 : (σ.arr (d + 4)).length = n)
    (hmk : ∀ z, (σ.arr (d + 4))[z]?.getD 0 = markFn I z) (h12 : (σ.arr (d + 12)).length = n)
    (h13 : (σ.arr (d + 13)).length = n + 1) (hl : d + 20 ∉ σ.live) (hcap : σ.used + n < 2 ^ w)
    (hw : 2 * es.length + n + 1 < 2 ^ w) (ha : a + 4 ≤ d ∨ d + 100 ≤ a) :
    WP w (search a v d) (fun c τ => c ≤ 27 * n + 24 * es.length + 7 ∧
      (∃ Ts : List (List (Fin n)), Found X I n Ts ∧ τ.var (v + 9) = Ts.length ∧
        (τ.arr (d + 12)).take Ts.flatten.length = Ts.flatten.map (·.val) ∧
        (τ.arr (d + 13)).take (Ts.length + 1) =
          tab (Ts.length + 1) (offs (Ts.map fun T => T.map (·.val)))) ∧
      (τ.arr (d + 12)).length = n ∧ (τ.arr (d + 13)).length = n + 1 ∧ τ.arr (d + 20) = [] ∧
      Keeps (fun y => y = v + 9 ∨ win v 40 57 y) (fun B => B = d + 12 ∨ B = d + 13 ∨ B = d + 20)
        σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  rw [search, wp_scope, h22]
  refine ⟨hl, hcap, ?_⟩
  set σ₀ := σ.alloc (d + 20) n with hσ₀
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  set σ₁ := (σ₀.setVar (v + 9) 0).setVar (v + 40) 0 with hσ₁
  have a₁ : ∀ B, B ≠ d + 20 → σ₁.arr B = σ.arr B := fun B hB => by simp [hσ₁, hσ₀, hB]
  have v₁ : ∀ y, y ≠ v + 9 → y ≠ v + 40 → σ₁.var y = σ.var y := fun y h₁ h₂ => by
    simp [hσ₁, hσ₀, h₁, h₂]
  rw [wp_seq]
  refine (((forLoop_wp_gain (Q := fun c ρ => ∃ Ts, ScanAt v d n X I σ₁ n Ts ρ ∧
      c ≤ n * (12 + 3) + 3 + gain (rowsN es) (Ts.flatten.map Fin.val)) n
    (fun k g ρ => ∃ Ts, ScanAt v d n X I σ₁ k Ts ρ ∧ g = gain (rowsN es) (Ts.flatten.map Fin.val))
    12 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [scanBody, newComp, bfsStep, bfsEntry, forLoop, Stmt.Assigns])
    (by simp [scanBody, newComp, bfsStep, bfsEntry, forLoop, Stmt.Assigns])
    (by simp [scanBody, newComp, bfsStep, bfsEntry, forLoop, Stmt.Assigns])
    (by rw [v₁ _ (by omega) (by omega), h22]) (by rw [v₁ _ (by omega) (by omega), h1]) (by omega)
    (fun k g ρ z ⟨Ts, hS, hg⟩ => ⟨Ts, hS.setVar (by omega) (by omega) z, hg⟩)
    (fun k g ρ z ⟨Ts, hS, hg⟩ => ⟨Ts, hS.setVar (by omega) (by omega) z, hg⟩)
    ⟨[], ?_, by simp [gain]⟩
    (fun k g ρ hk ⟨Ts, hS, hg⟩ hi _ _ => ?_)
    (fun c g ρ hc ⟨Ts, hS, hg⟩ _ _ _ _ => ⟨Ts, hS, by rw [← hg]; exact hc⟩)).frame').used_frame
    (by simp [scanBody, newComp, bfsStep, bfsEntry, forLoop, Stmt.Pushes])).mono
    fun c ρ ⟨⟨⟨Ts, hS, hc⟩, hfr⟩, hu⟩ => ?_
  · exact ⟨Found.zero, ⟨by simp [hσ₁], by simp, by simp [hσ₁, hσ₀, h12],
      by simp [hσ₁, hσ₀, replicate_eq_tab]⟩, by simp [hσ₁], by simp,
      by simp [hσ₁, hσ₀, h13], fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  · refine (scanBody_wp hes hS hk hi
      (hR.of_eq (a₁ _ (by omega)) (a₁ _ (by omega))) (by rw [v₁ _ (by omega) (by omega), h0])
      (by rw [v₁ _ (by omega) (by omega), h1]) (by rw [a₁ _ (by omega), h4])
      (fun z => by rw [a₁ _ (by omega), hmk]) hw ha).mono
      fun c ρ' ⟨Ts', hS', hc⟩ => ⟨_, by rw [hg]; exact hc, Ts', hS', rfl⟩
  · have hF := hS.found
    have hFnd : (Ts.flatten.map Fin.val).Nodup := hF.nodup.map Fin.val_injective
    have hFlt : ∀ z ∈ Ts.flatten.map Fin.val, z < n := fun z hz => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact y.2
    have hFn := length_le_of_nodup hFnd hFlt
    have hFlen : (Ts.flatten.map Fin.val).length = Ts.flatten.length := List.length_map _
    have hTs : Ts.length ≤ Ts.flatten.length :=
      length_le_length_flatten fun T hT => hF.ne_nil hT
    have hg := gain_le (es := es) hFnd hFlt
    rw [wp_store]
    refine ⟨by rw [hS.nc, hS.len13]; omega, ?_⟩
    rw [hS.nc, hS.queue.tl]
    have e13 := take_set_offs_last (A := ρ.arr (d + 13)) (ls := Ts.map fun T => T.map (·.val))
      (by rw [List.length_map]; exact hS.offs13) (by rw [List.length_map, hS.len13]; omega)
    rw [List.length_map, ← List.map_flatten, List.length_map] at e13
    have hL : (ρ.setArr (d + 13) ((ρ.arr (d + 13)).set Ts.length
        (Ts.flatten.map Fin.val).length)).live = (d + 20) :: σ.live := by
      simp [hfr.live, hσ₁, hσ₀]
    have hu' := HState.used_free _ hL hl
    rw [HState.used_setArr _ (by simp), hu, hσ₁] at hu'
    simp only [HState.used_setVar, hσ₀, HState.used_alloc _ hl] at hu'
    have h20 : (ρ.arr (d + 20)).length = n := by rw [hS.queue.vis, length_tab]
    refine ⟨by omega, ⟨Ts, hF, by simp [hS.nc], ?_, ?_⟩, by simp [hS.queue.len],
      by simp [hS.len13], by simp, ⟨fun y hy => ?_, fun B hB => ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [HState.free_arr, HState.setArr_arr, show d + 12 ≠ d + 20 by omega,
        show d + 12 ≠ d + 13 by omega, ↓reduceIte]
      rw [← hFlen]; exact hS.queue.cells
    · simp only [HState.free_arr, HState.setArr_arr, show d + 13 ≠ d + 20 by omega, ↓reduceIte]
      rw [hFlen]; exact e13
    · simp only [win, not_or, not_and, not_lt] at hy
      simp only [HState.free_var, HState.setArr_var]
      rw [hS.var y hy.1 (by omega), v₁ y hy.1 (by omega)]
    · simp only [not_or] at hB
      simp only [HState.free_arr, HState.setArr_arr, hB.2.2, hB.2.1, ↓reduceIte]
      rw [hS.arr B hB.1 hB.2.1 hB.2.2, a₁ B hB.2.2]
    · simp only [HState.free_inp, HState.setArr_inp]
      rw [hfr.inp (by simp [scanBody, newComp, bfsStep, bfsEntry, forLoop, Stmt.Reads])]
      simp [hσ₁, hσ₀]
    · simp only [HState.free_out, HState.setArr_out]
      rw [hfr.out (by simp [scanBody, newComp, bfsStep, bfsEntry, forLoop, Stmt.Prints])]
      simp [hσ₁, hσ₀]
    · simp only [HState.free_tape, HState.setArr_tape]
      rw [(hfr.tape (by simp [scanBody, newComp, bfsStep, bfsEntry, forLoop, Stmt.Moves])).1]
      simp [hσ₁, hσ₀]
    · simp only [HState.free_head, HState.setArr_head]
      rw [(hfr.tape (by simp [scanBody, newComp, bfsStep, bfsEntry, forLoop, Stmt.Moves])).2]
      simp [hσ₁, hσ₀]
    · simp only [HState.free_live]; rw [hL]; rfl
    · simp only [HState.setArr_arr, show d + 20 ≠ d + 13 by omega, ↓reduceIte, h20] at hu'
      omega

end GraphLinear.Dense.Comp
