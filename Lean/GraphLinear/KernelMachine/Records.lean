import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.RecordsTail
import GraphLinear.Routines.CountingSortRun

/-!
# The kernel procedure on the machine: the records

The stage `records` gives, for every kernel arc `h`, the rank `1026` of the record of the
ordered pair of its endpoints (`recordRank`, with the rank `0` for the empty record). Its
program `recordsP`:

1. sorts the indices of the arcs by the rank of the stored word (`sortIdxProg`, arrays
   `1100, …, 1102`), then stably by head and by tail (`csortProg`, arrays `1103, …, 1106`), so
   that the arcs with the same endpoints form runs in which the stored words come in
   nondecreasing order of rank (`srtK`);
2. computes the record ranks from the sorted arcs (`recordsTail`).

The contract `records_spec` holds without hypothesis on the graph; the work is at most
`700 (A + n + 1)` operations for `A ≤ 2 m` arcs.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Structured Structured.Incidence Decomp HEGraph Kernel Routines Groups

/-- The body of the stage `records`, inside the scope of `1026` (variables
`t + 2400, …, t + 2481`). -/
def recordsBody (t a : ℕ) : Stmt :=
  sortIdxProg (t + 2400) (t + 1000) (t + 1000) (a + 1023) (a + 1100) (a + 1101) (a + 1102) <|
  csortProg (t + 2400) (t + 1000) t (a + 1102) (a + 1006) (a + 1103) (a + 1104) <|
  csortProg (t + 2400) (t + 1000) t (a + 1104) (a + 1005) (a + 1105) (a + 1106) <|
  recordsTail t a

/-- **The program of the stage `records`**: allocate `1026` (one cell per arc), run the body
and the continuation. -/
def recordsP (t a : ℕ) (k : Stmt) : Stmt :=
  .scope (a + 1026) (t + 1000) <| .seq (recordsBody t a) k

/-- The arrays that the body of the stage `records` may change. -/
abbrev recordsArrs (a B : ℕ) : Prop := B = a + 1026 ∨ a + 1100 ≤ B ∧ B < a + 1300

section Body

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] {R : ℕ → List ℕ} {w t a : ℕ}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
/-- **The body of the stage `records`.** -/
theorem recordsBody_wp (hG : Peel.IsRowsOf G R) {σ : HState} (hn : σ.var t = n)
    (h1 : σ.var (t + 4) = 1) (hA : σ.var (t + 1000) = (arcs G R).length)
    (h05 : σ.arr (a + 1005) = atab G R fun h => h.1.fst.val)
    (h06 : σ.arr (a + 1006) = atab G R fun h => vnum G ((kernel G).head h))
    (h23 : σ.arr (a + 1023) = atab G R fun h => wordRank G (storedWord G h))
    (h25 : σ.arr (a + 1025) = atab G R fun h => bit (IsStored G h))
    (h26 : (σ.arr (a + 1026)).length = (arcs G R).length)
    (hl : ∀ i, 1100 ≤ i → i < 1300 → a + i ∉ σ.live)
    (hcap : σ.used + 100 * ((arcs G R).length + n + 1) < 2 ^ w)
    (hw : 4 * ((arcs G R).length + n + 1) < 2 ^ w) :
    WP w (recordsBody t a) (fun c τ => c ≤ 700 * ((arcs G R).length + n + 1) ∧
      τ.arr (a + 1026) =
        atab G R (fun h => recordRank G ((kernel G).vtx h) ((kernel G).head h)) ∧
      Keeps (win t 2400 2500) (recordsArrs a) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set A := (arcs G R).length with hAdef
  have h05' : σ.arr (a + 1005) = tab A (tlK G R) := by rw [h05, atab_eq_tab]
  have h06' : σ.arr (a + 1006) = tab A (hdK G R) := by rw [h06, atab_eq_tab]
  have h23' : σ.arr (a + 1023) = tab A (wvK G R) := by rw [h23, atab_eq_tab]
  have h25' : σ.arr (a + 1025) = tab A (stK G R) := by rw [h25, atab_eq_tab]
  have hk3 : ∀ i < A, wvK G R i < A := fun i hi => (keys_lt hG hi).2.2
  have l00 := hl 1100 (by omega) (by omega)
  have l01 := hl 1101 (by omega) (by omega)
  have l02 := hl 1102 (by omega) (by omega)
  have sc : ∀ x, ¬ (t + 2400 ≤ x ∧ x ≤ t + 2400 + 5) → x < t + 2400 ∨ t + 2405 < x :=
    fun x hx => by omega
  unfold recordsBody
  -- the sort by the ranks of the stored words
  refine sortIdxProg_wp (m := A) (N := A) (K := A) (key := wvK G R)
    (fun i hi => ⟨hi, hk3 i hi⟩) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) l00 l02 l01 hA hA h23'
    fun τ₁ hτ₁ => ?_
  have hl₁ : (sortIdx (wvK G R) A A).length = A := length_sortIdx hk3
  have hp₁ := sortIdx_perm hk3
  have v₁ : ∀ x, x < t + 2400 ∨ t + 2405 < x → τ₁.var x = σ.var x := fun x hx =>
    hτ₁.keeps.var x (by unfold Scratch; omega)
  have a₁ : ∀ B, B ≠ a + 1100 → B ≠ a + 1101 → B ≠ a + 1102 → τ₁.arr B = σ.arr B :=
    fun B h₁ h₂ h₃ => hτ₁.keeps.arr B (by omega)
  have d₁ : ∀ i, 1103 ≤ i → i < 1300 →
      a + i ∉ (a + 1101) :: (a + 1102) :: (a + 1100) :: σ.live := fun i h₁ h₂ => by
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, hl i (by omega) h₂⟩
  have d₂ : ∀ i, 1105 ≤ i → i < 1300 → a + i ∉ (a + 1103) :: (a + 1104) :: (a + 1101) ::
      (a + 1102) :: (a + 1100) :: σ.live := fun i h₁ h₂ => by
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, by omega, by omega, hl i (by omega) h₂⟩
  -- the stable sort by the heads
  refine csortProg_wp (m := A) (K := n) (key := hdK G R) (l := sortIdx (wvK G R) A A)
    (fun x hx => by
      have hx' := List.mem_range.1 (hp₁.mem_iff.1 hx)
      exact ⟨hx', (keys_lt hG hx').2.1⟩)
    (by rw [hl₁]; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by rw [hτ₁.used, hl₁]; omega)
    (by rw [hτ₁.live]; exact d₁ 1104 (by omega) (by omega))
    (by rw [hτ₁.live]; exact d₁ 1103 (by omega) (by omega))
    (by rw [v₁ _ (by omega), hA, hl₁]) (by rw [v₁ _ (by omega), hn]) hτ₁.out
    (by rw [a₁ _ (by omega) (by omega) (by omega), h06']) fun τ₂ hτ₂ => ?_
  have hl₂ : (csort (hdK G R) n (sortIdx (wvK G R) A A)).length = A := by
    rw [length_csort fun x hx => (keys_lt hG (List.mem_range.1 (hp₁.mem_iff.1 hx))).2.1, hl₁]
  have hp₂ : (csort (hdK G R) n (sortIdx (wvK G R) A A)).Perm (List.range A) :=
    (csort_perm fun x hx => (keys_lt hG (List.mem_range.1 (hp₁.mem_iff.1 hx))).2.1).trans hp₁
  have v₂ : ∀ x, x < t + 2400 ∨ t + 2405 < x → τ₂.var x = σ.var x := fun x hx => by
    rw [hτ₂.keeps.var x (by unfold Scratch; omega)]
    exact v₁ x hx
  have a₂ : ∀ B, B < a + 1100 ∨ a + 1104 < B → τ₂.arr B = σ.arr B := fun B hB => by
    rw [hτ₂.keeps.arr B (by omega)]
    exact a₁ B (by omega) (by omega) (by omega)
  -- the stable sort by the tails
  refine csortProg_wp (m := A) (K := n) (key := tlK G R)
    (l := csort (hdK G R) n (sortIdx (wvK G R) A A))
    (fun x hx => by
      have hx' := List.mem_range.1 (hp₂.mem_iff.1 hx)
      exact ⟨hx', (keys_lt hG hx').1⟩)
    (by rw [hl₂]; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by rw [hτ₂.used, hτ₁.used, hl₁, hl₂]; omega)
    (by rw [hτ₂.live, hτ₁.live]; exact d₂ 1106 (by omega) (by omega))
    (by rw [hτ₂.live, hτ₁.live]; exact d₂ 1105 (by omega) (by omega))
    (by rw [v₂ _ (by omega), hA, hl₂]) (by rw [v₂ _ (by omega), hn]) hτ₂.out
    (by rw [a₂ _ (by omega), h05']) fun τ₃ hτ₃ => ?_
  have v₃ : ∀ x, x < t + 2400 ∨ t + 2405 < x → τ₃.var x = σ.var x := fun x hx => by
    rw [hτ₃.keeps.var x (by unfold Scratch; omega)]
    exact v₂ x hx
  have a₃ : ∀ B, B < a + 1100 ∨ a + 1106 < B → τ₃.arr B = σ.arr B := fun B hB => by
    rw [hτ₃.keeps.arr B (by omega)]
    exact a₂ B (by omega)
  have L₃ : τ₃.live = (a + 1105) :: (a + 1106) :: (a + 1103) :: (a + 1104) :: (a + 1101) ::
      (a + 1102) :: (a + 1100) :: σ.live := by
    rw [hτ₃.live, hτ₂.live, hτ₁.live]
  have U₃ : τ₃.used = σ.used + 2 * A + A + A + n + A + n := by
    rw [hτ₃.used, hτ₂.used, hτ₁.used, hl₁, hl₂]
  -- the record ranks from the sorted arcs
  refine (recordsTail_wp hG (t := t) (a := a) (σ := τ₃) (by rw [v₃ _ (by omega), hn])
    (by rw [v₃ _ (by omega), h1]) (by rw [v₃ _ (by omega), hA])
    (by rw [a₃ _ (by omega), h05']) (by rw [a₃ _ (by omega), h06'])
    (by rw [a₃ _ (by omega), h23']) (by rw [a₃ _ (by omega), h25']) hτ₃.out
    (by rw [a₃ _ (by omega), h26])
    (fun i h₁ h₂ => by
      rw [L₃]
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        hl i (by omega) h₂⟩)
    (by rw [U₃]; omega) hw).mono fun c τ₄ ⟨hc, e26, K₄, L₄⟩ => ?_
  set ρ := ((((((τ₄.free (a + 1105)).free (a + 1106)).free (a + 1103)).free (a + 1104)).free
    (a + 1101)).free (a + 1102)).free (a + 1100) with hρ
  have hLρ : ρ.live = σ.live := by simp [hρ, L₄, L₃]
  have e26' : ρ.arr (a + 1026) =
      atab G R (fun h => recordRank G ((kernel G).vtx h) ((kernel G).head h)) := by
    simp only [hρ, HState.free_arr, show a + 1026 ≠ a + 1100 by omega,
      show a + 1026 ≠ a + 1101 by omega, show a + 1026 ≠ a + 1102 by omega,
      show a + 1026 ≠ a + 1103 by omega, show a + 1026 ≠ a + 1104 by omega,
      show a + 1026 ≠ a + 1105 by omega, show a + 1026 ≠ a + 1106 by omega, ↓reduceIte, e26]
    exact (atab_eq_tab G R _).symm
  have kρ : Keeps (win t 2400 2500) (recordsArrs a) σ ρ :=
    ((((((((((hτ₁.keeps.mono (fun x h => by unfold Scratch at h; simp only [win]; omega)
      fun B h => by omega).trans
      (hτ₂.keeps.mono (fun x h => by unfold Scratch at h; simp only [win]; omega)
        fun B h => by omega)).trans
      (hτ₃.keeps.mono (fun x h => by unfold Scratch at h; simp only [win]; omega)
        fun B h => by omega)).trans
      (K₄.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by omega)).free
        (Or.inr ⟨by omega, by omega⟩)).free (Or.inr ⟨by omega, by omega⟩)).free
        (Or.inr ⟨by omega, by omega⟩)).free (Or.inr ⟨by omega, by omega⟩)).free
        (Or.inr ⟨by omega, by omega⟩)).free (Or.inr ⟨by omega, by omega⟩)).free
        (Or.inr ⟨by omega, by omega⟩)
  refine ⟨by omega, e26', kρ, hLρ, ?_⟩
  simp only [HState.used, hLρ]
  refine usedOf_congr fun B hB => ?_
  by_cases h6 : B = a + 1026
  · subst h6
    rw [e26', h26, atab, List.length_map]
  have hB' : B < a + 1100 ∨ a + 1300 ≤ B := by
    by_contra h
    push Not at h
    exact hl (B - a) (by omega) (by omega) (by rwa [show a + (B - a) = B by omega])
  rw [kρ.arr B (by omega)]

end Body

/-! ### The contract -/

set_option maxRecDepth 8192 in
/-- **The contract of the stage `records`**, for the programs `R` whose program of the stage
is `recordsP`. The hypothesis on the graph is not used. -/
theorem records_spec (R : Procs) (hR : R.records = recordsP) :
    StageSpec (fun G _ es _ _ t a => records G es R t a) fun G _ ℓ => KernelAccepts G ℓ := by
  intro n G _ es ℓ U loc t a w hes _ hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, -, -⟩ := hp
  have hG : Peel.IsRowsOf G (rows es) := Peel.isRowsOf_row_half hes
  have hA2 := length_arcs_le G (es := es)
  have mA : ∀ i ∈ [1005, 1006, 1023, 1025], i ∈ (records G es R t a).needA :=
    fun i hi => by simpa [records, recordsShape] using hi
  have mV : ∀ x ∈ [0, 4, 1000], x ∈ (records G es R t a).needV :=
    fun x hx => by simpa [records, recordsShape] using hx
  have h05 : σ.arr (a + 1005) = atab G (rows es) fun h => h.1.fst.val :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (mA _ (by simp))
  have h06 : σ.arr (a + 1006) = atab G (rows es) fun h => vnum G ((kernel G).head h) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (mA _ (by simp))
  have h23 : σ.arr (a + 1023) = atab G (rows es) fun h => wordRank G (storedWord G h) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (mA _ (by simp))
  have h25 : σ.arr (a + 1025) = atab G (rows es) fun h => bit (IsStored G h) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (mA _ (by simp))
  have hn : σ.var t = n := hH.var_eq (x := 0) (by unfold VL; mem_tac) (mV _ (by simp))
  have h1 : σ.var (t + 4) = 1 := hH.var_eq (x := 4) (by unfold VL; mem_tac) (mV _ (by simp))
  have hA : σ.var (t + 1000) = (arcs G (rows es)).length :=
    hH.var_eq (x := 1000) (by unfold VL; mem_tac) (mV _ (by simp))
  have hsc : ∀ i, 1100 ≤ i → i < 1300 → i ∈ (records G es R t a).scratch :=
    fun i h₁ h₂ => by
      simp only [records, recordsShape, sc, List.mem_range'_1]
      omega
  have hgv : 1026 ∈ (records G es R t a).giveA := by simp [records, recordsShape]
  have d26 : a + 1026 ∉ σ.live := hdead _ ⟨1026, Or.inr hgv, rfl⟩
  have dsc : ∀ i, 1100 ≤ i → i < 1300 → a + i ∉ σ.live := fun i h₁ h₂ =>
    hdead _ ⟨i, Or.inl (hsc i h₁ h₂), rfl⟩
  have hpk : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  show WP w (R.records t a k) _ σ
  rw [hR, recordsP, wp_scope, hA]
  refine ⟨d26, by omega, ?_⟩
  set σ₁ := σ.alloc (a + 1026) (arcs G (rows es)).length with hσ₁
  have L₁ : σ₁.live = (a + 1026) :: σ.live := rfl
  have u₁ : σ₁.used = σ.used + (arcs G (rows es)).length := HState.used_alloc _ d26 _
  have a₁ : ∀ B, B ≠ a + 1026 → σ₁.arr B = σ.arr B := fun B h => by simp [hσ₁, h]
  rw [wp_seq]
  refine (recordsBody_wp G hG (t := t) (a := a) (σ := σ₁) (by simp [hσ₁, hn])
    (by simp [hσ₁, h1]) (by simp [hσ₁, hA])
    (by rw [a₁ _ (by omega), h05]) (by rw [a₁ _ (by omega), h06])
    (by rw [a₁ _ (by omega), h23]) (by rw [a₁ _ (by omega), h25]) (by simp [hσ₁])
    (fun i h₁ h₂ => by
      rw [L₁]
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, dsc i h₁ h₂⟩)
    (by rw [u₁]; omega) (by omega)).mono fun c τ ⟨hc, e26, K, L, U'⟩ => ?_
  have hgive : Holds t a (FL G es ℓ loc) (VL G es ℓ U) (records G es R t a).giveA
      (records G es R t a).giveV τ := by
    refine ⟨fun p hp hi => ?_, fun p hp hx => by simp [records, recordsShape] at hx⟩
    have q6 : is 1026 (atab G (rows es) fun h =>
        recordRank G ((kernel G).vtx h) ((kernel G).head h)) ∈ FL G es ℓ loc :=
      mem_FLK (by unfold FLK; mem_tac)
    simp only [records, recordsShape, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp q6 hi
    exact e26
  have harrs : ∀ B, recordsArrs a B → (records G es R t a).arrs a B := by
    rintro B (rfl | ⟨h₁, h₂⟩)
    · exact ⟨1026, Or.inr hgv, rfl⟩
    · exact ⟨B - a, Or.inl (hsc _ (by omega) (by omega)), by omega⟩
  refine (hk (fun h => h) τ ⟨hgive, K.inp, ?_⟩).mono fun c' τ' hq =>
    hQ _ _ _ ?_ (by simpa using hq)
  · refine ⟨fun x hx => ?_, fun B hB => ?_, ?_, ?_, K.out, K.tape, K.head⟩
    · rw [K.var x hx]; rfl
    · rw [K.arr B fun h => hB (harrs B h)]
      exact a₁ B fun h => hB (harrs B (Or.inl h))
    · rw [L, L₁]; rfl
    · rw [U', u₁]; simp only [records]
  · change c + c' + (arcs G (rows es)).length + 1 ≤ 3000 * (n + es.length + 1) + c'
    nlinarith

end GraphLinear.KernelMachine
