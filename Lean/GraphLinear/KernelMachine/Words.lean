import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.WordsPass
import GraphLinear.Routines.DenseRank
import GraphLinear.Routines.ListRank

/-!
# The kernel procedure on the machine: the words

The stage `words` gives, for every kernel arc, the rank `1023` of its stored word among the
stored words, the flag `1024` of the arcs whose own word is the stored word and the flag `1025`
of the stored arcs. Its program `wordsP`:

1. reads the internal vertices `1009` through the ranks `1022` of the core vertices into the
   words (`FPass.gather`, array `1120`), whose offsets are those of the internal vertices
   (`1008`);
2. ranks the words in shortlex order (`listRankBody`, array `1121`, scratch `1100, …, 1119`);
3. computes the ranks of the stored words and the two flags (`arcPass`, array `1122`): a loop
   compares its word with its reversal, the word of its opposite arc, through their ranks, and
   compares its first internal vertex with that of its opposite arc;
4. takes the dense ranks of the ranks of the stored words (`denseRankProg`, arrays
   `1123, …, 1126`) and copies them into `1023` (`FPass.copy`).

The contract `words_spec` holds without hypothesis on the graph; the work is at most
`250 (A + L + n + 1)` operations for `A ≤ 2 m` arcs and `L ≤ 2 n` internal vertices.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Structured Structured.Incidence Decomp HEGraph Kernel Routines

/-- The body of the stage `words`, inside the scopes of `1023`, `1024`, `1025` (variables
`t + 2300, …, t + 2383`). -/
def wordsBody (t a : ℕ) : Stmt :=
  .scope (a + 1120) (t + 1002) <|
    .seq (FPass.gather (t + 2300) (t + 1002) (t + 4) (a + 1009) (a + 1022) (a + 1120)) <|
  .scope (a + 1121) (t + 1000) <|
    .seq (listRankBody (t + 2310) (t + 1000) (t + 1002) t (a + 1008) (a + 1120) (a + 1100)
      (a + 1121)) <|
  .scope (a + 1122) (t + 1000) <|
    .seq (arcPass (t + 2340) (t + 1000) (t + 4) (a + 1005) (a + 1006) (a + 1007) (a + 1121)
      (a + 1008) (a + 1009) (a + 1122) (a + 1024) (a + 1025)) <|
    denseRankProg (t + 2360) (t + 1000) (t + 1000) (a + 1122) (a + 1123) (a + 1124) (a + 1125)
      (a + 1126) (FPass.copy (t + 2380) (t + 1000) (t + 4) (a + 1123) (a + 1023))

/-- **The program of the stage `words`**: allocate `1023`, `1024`, `1025` (one cell per arc),
run the body and the continuation. -/
def wordsP (t a : ℕ) (k : Stmt) : Stmt :=
  .scope (a + 1023) (t + 1000) <| .scope (a + 1024) (t + 1000) <|
    .scope (a + 1025) (t + 1000) <| .seq (wordsBody t a) k

/-- The arrays that the body of the stage `words` may change. -/
abbrev wordsArrs (a B : ℕ) : Prop :=
  B = a + 1023 ∨ B = a + 1024 ∨ B = a + 1025 ∨ a + 1100 ≤ B ∧ B < a + 1300

section Body

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] {R : ℕ → List ℕ} {w t a : ℕ}

/-- The entries of the internal vertices are vertices. -/
theorem lt_of_mem_flatten_ints {u : ℕ} (hu : u ∈ (ints G R).flatten) : u < n := by
  simp only [List.mem_flatten, ints, List.mem_map] at hu
  obtain ⟨_, ⟨x, -, rfl⟩, hu⟩ := hu
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hu
  exact v.2

/-- The words have `L` entries in all. -/
theorem length_flatten_wds : (wds G R).flatten.length = (ints G R).flatten.length := by
  rw [← map_flatten_ints (G := G) (R := R), List.length_map]

/-- The ranks of the stored words are below the number of arcs. -/
theorem svOf_lt (hG : Peel.IsRowsOf G R) {j : ℕ} (hj : j < (arcs G R).length) :
    svOf (tlK G R) (hdK G R) (opK G R) (lsRank (wds G R)) j < (arcs G R).length := by
  have hr : ∀ i < (arcs G R).length, lsRank (wds G R) i < (arcs G R).length := fun i hi => by
    have := rankBy_lt_length (key := fun j => Lists.shortlexKey ((wds G R).getD j []))
      (List.mem_range.2 (show i < (wds G R).length by simpa using hi))
    simpa [lsRank] using this
  obtain ⟨x, rfl⟩ := exists_arcIdx_eq hG hj
  have ho : opK G R (arcIdx G R x) < (arcs G R).length := by
    rw [opK_arcIdx hG]; exact arcIdx_lt G hG _
  unfold svOf
  split_ifs
  · exact hr _ ho
  · exact hr _ hj
  · exact hr _ hj

set_option maxRecDepth 8192 in
/-- **The body of the stage `words`.** -/
theorem wordsBody_wp (hG : Peel.IsRowsOf G R) {σ : HState} (hn : σ.var t = n)
    (h1 : σ.var (t + 4) = 1) (hA : σ.var (t + 1000) = (arcs G R).length)
    (hL : σ.var (t + 1002) = (ints G R).flatten.length)
    (h05 : σ.arr (a + 1005) = atab G R fun h => h.1.fst.val)
    (h06 : σ.arr (a + 1006) = atab G R fun h => vnum G ((kernel G).head h))
    (h07 : σ.arr (a + 1007) = atab G R fun h => arcIdx G R ((kernel G).opp h))
    (h08 : σ.arr (a + 1008) = tab ((arcs G R).length + 1) (offs (ints G R)))
    (h09 : σ.arr (a + 1009) = (ints G R).flatten)
    (h22 : σ.arr (a + 1022) = List.ofFn fun v => bit (v ∈ core G) * coreRank G v)
    (h23 : (σ.arr (a + 1023)).length = (arcs G R).length)
    (h24 : (σ.arr (a + 1024)).length = (arcs G R).length)
    (h25 : (σ.arr (a + 1025)).length = (arcs G R).length)
    (hl : ∀ i, 1100 ≤ i → i < 1300 → a + i ∉ σ.live)
    (hcap : σ.used + 20 * ((arcs G R).length + (ints G R).flatten.length + n + 1) < 2 ^ w) :
    WP w (wordsBody t a) (fun c τ =>
      c ≤ 250 * ((arcs G R).length + (ints G R).flatten.length + n + 1) ∧
      τ.arr (a + 1023) = atab G R (fun h => wordRank G (storedWord G h)) ∧
      τ.arr (a + 1024) = atab G R (fun h => bit (word G h = storedWord G h)) ∧
      τ.arr (a + 1025) = atab G R (fun h => bit (IsStored G h)) ∧
      Keeps (win t 2300 2400) (wordsArrs a) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  have l20 := hl 1120 (by norm_num) (by norm_num)
  have l21 := hl 1121 (by norm_num) (by norm_num)
  have l22 := hl 1122 (by norm_num) (by norm_num)
  unfold wordsBody
  -- the words
  rw [wp_scope, hL]
  refine ⟨l20, by omega, ?_⟩
  set σ₁ := σ.alloc (a + 1120) (ints G R).flatten.length with hσ₁
  have u₁ : σ₁.used = σ.used + (ints G R).flatten.length := HState.used_alloc _ l20 _
  rw [wp_seq]
  refine (FPass.gather_wp (N := (ints G R).flatten.length) (l := (ints G R).flatten)
    (by simp [hσ₁, hL])
    (by simp [hσ₁, h1]) (by simp [hσ₁, h09]) rfl
    (fun u hu => by
      simp only [hσ₁, HState.alloc_arr, show a + 1022 ≠ a + 1120 by omega, ↓reduceIte, h22,
        List.length_ofFn]
      exact lt_of_mem_flatten_ints G hu)
    (by simp [hσ₁]) (by omega) (by omega) (by omega) (by omega) (by omega)).mono
    fun c₁ σ₂ ⟨hc₁, hWE, K₂, L₂, U₂⟩ => ?_
  rw [show σ₁.arr (a + 1022) = σ.arr (a + 1022) by simp [hσ₁], h22, map_flatten_ints] at hWE
  have v₂ : ∀ x, x < t + 2300 → σ₂.var x = σ.var x := fun x hx => by
    rw [K₂.var x (by simp only [win]; omega)]; rfl
  have a₂ : ∀ B, B ≠ a + 1120 → σ₂.arr B = σ.arr B := fun B hB => by
    rw [K₂.arr B hB]; simp [hσ₁, hB]
  -- the shortlex ranks of the words
  have d21 : a + 1121 ∉ σ₂.live := by
    rw [L₂]
    simp only [hσ₁, HState.alloc_live, List.mem_cons, not_or]
    exact ⟨by omega, l21⟩
  rw [wp_scope, v₂ _ (by omega), hA]
  refine ⟨d21, by rw [U₂, u₁]; omega, ?_⟩
  set σ₃ := σ₂.alloc (a + 1121) (arcs G R).length with hσ₃
  have L₃ : σ₃.live = (a + 1121) :: (a + 1120) :: σ.live := by simp [hσ₃, L₂, hσ₁]
  have u₃ : σ₃.used = σ.used + (ints G R).flatten.length + (arcs G R).length := by
    rw [hσ₃, HState.used_alloc _ d21, U₂, u₁]
  rw [wp_seq]
  refine (listRankBody_wp (M := n) (ls := wds G R) lt_of_mem_wds (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun B h₁ h₂ => by
      rw [L₃]
      simp only [List.mem_cons, not_or]
      refine ⟨by omega, by omega, ?_⟩
      simpa [show a + (B - a) = B by omega] using hl (B - a) (by omega) (by omega))
    (by rw [u₃, length_wds, length_flatten_wds]; omega)
    (by simp [hσ₃, v₂ _ (show t + 1000 < t + 2300 by omega), hA])
    (by rw [hσ₃, HState.alloc_var, v₂ _ (show t + 1002 < t + 2300 by omega), hL,
          length_flatten_wds])
    (by simp [hσ₃, v₂ _ (show t < t + 2300 by omega), hn])
    (by simp only [hσ₃, HState.alloc_arr, show a + 1008 ≠ a + 1121 by omega, ↓reduceIte]
        rw [a₂ _ (by omega), h08, length_wds, offs_wds])
    (by simp only [hσ₃, HState.alloc_arr, show a + 1120 ≠ a + 1121 by omega, ↓reduceIte]
        exact hWE)
    (by simp [hσ₃])).mono fun c₂ σ₄ ⟨hc₂, hR1, K₄, L₄, U₄⟩ => ?_
  rw [length_wds, length_flatten_wds] at hc₂
  rw [length_wds] at hR1
  have v₄ : ∀ x, x < t + 2300 → σ₄.var x = σ.var x := fun x hx => by
    rw [K₄.var x (by omega)]; exact v₂ x hx
  have a₄ : ∀ B, B < a + 1100 ∨ a + 1121 < B → σ₄.arr B = σ.arr B := fun B hB => by
    rw [K₄.arr B (by omega)]
    simp only [hσ₃, HState.alloc_arr, show B ≠ a + 1121 by omega, ↓reduceIte]
    exact a₂ B (by omega)
  -- the pass over the arcs
  have d22 : a + 1122 ∉ σ₄.live := by
    rw [L₄, L₃]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, l22⟩
  rw [wp_scope, v₄ _ (by omega), hA]
  refine ⟨d22, by rw [U₄, u₃]; omega, ?_⟩
  set σ₅ := σ₄.alloc (a + 1122) (arcs G R).length with hσ₅
  have L₅ : σ₅.live = (a + 1122) :: (a + 1121) :: (a + 1120) :: σ.live := by
    simp [hσ₅, L₄, L₃]
  have u₅ : σ₅.used =
      σ.used + (ints G R).flatten.length + (arcs G R).length + (arcs G R).length := by
    rw [hσ₅, HState.used_alloc _ d22, U₄, u₃]
  have a₅ : ∀ B, B < a + 1100 ∨ a + 1122 < B → σ₅.arr B = σ.arr B := fun B hB => by
    simp only [hσ₅, HState.alloc_arr, show B ≠ a + 1122 by omega, ↓reduceIte]
    exact a₄ B (by omega)
  have hop : ∀ j < (arcs G R).length, opK G R j < (arcs G R).length := fun j hj => by
    obtain ⟨x, rfl⟩ := exists_arcIdx_eq hG hj
    rw [opK_arcIdx hG]; exact arcIdx_lt G hG _
  have hoff : ∀ j < (arcs G R).length, tlK G R j = hdK G R j →
      offs (ints G R) j < (ints G R).flatten.length ∧
        offs (ints G R) (opK G R j) < (ints G R).flatten.length := fun j hj hlp => by
    obtain ⟨x, rfl⟩ := exists_arcIdx_eq hG hj
    have hl' := (loop_iff hG x).1 hlp
    have hl'' : (kernel G).vtx ((kernel G).opp x) = (kernel G).head ((kernel G).opp x) := by
      rw [head_opp]; exact hl'.symm
    rw [opK_arcIdx hG]
    exact ⟨offs_lt_of_loop hG hl', offs_lt_of_loop hG hl''⟩
  rw [wp_seq]
  refine (arcPass_wp (T := a + 1005) (H := a + 1006) (O := a + 1007) (R1 := a + 1121)
    (OFF := a + 1008) (E := a + 1009) (S := a + 1122) (F24 := a + 1024) (F25 := a + 1025)
    (N := (arcs G R).length) (tl := tlK G R) (hd := hdK G R) (op := opK G R)
    (r := lsRank (wds G R)) (off := offs (ints G R)) (EL := (ints G R).flatten)
    (by simp [hσ₅, v₄ _ (show t + 1000 < t + 2300 by omega), hA])
    (by simp [hσ₅, v₄ _ (show t + 4 < t + 2300 by omega), h1])
    (by rw [a₅ _ (by omega), h05, atab_eq_tab])
    (by rw [a₅ _ (by omega), h06, atab_eq_tab])
    (by rw [a₅ _ (by omega), h07, atab_eq_tab])
    (by simp only [hσ₅, HState.alloc_arr, show a + 1121 ≠ a + 1122 by omega, ↓reduceIte]
        exact hR1)
    (by rw [a₅ _ (by omega), h08]) (by rw [a₅ _ (by omega), h09]) hop hoff
    (by simp [hσ₅]) (by rw [a₅ _ (by omega), h24]) (by rw [a₅ _ (by omega), h25])
    (by simp)
    (by omega) (by omega) (by omega)).mono fun c₃ σ₆ ⟨hc₃, hS, hF24, hF25, K₆, L₆, U₆⟩ => ?_
  have v₆ : ∀ x, x < t + 2300 → σ₆.var x = σ.var x := fun x hx => by
    rw [K₆.var x (by simp only [win]; omega)]; exact v₄ x hx
  -- the dense ranks of the ranks of the stored words, copied into `1023`
  have dfree : ∀ i, 1123 ≤ i → i ≤ 1126 → a + i ∉ σ₆.live := fun i h₁ h₂ => by
    rw [L₆, L₅]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, hl i (by omega) (by omega)⟩
  refine denseRankProg_wp (m := (arcs G R).length) (N := (arcs G R).length) (K := (arcs G R).length)
    (key := svOf (tlK G R) (hdK G R) (opK G R) (lsRank (wds G R)))
    (fun i hi => ⟨hi, svOf_lt G hG hi⟩) (by omega) (by omega) (by omega) (by simp)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by rw [U₆, u₅]; omega)
    (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact dfree 1123 (by omega) (by omega)
      · exact dfree 1124 (by omega) (by omega)
      · exact dfree 1125 (by omega) (by omega)
      · exact dfree 1126 (by omega) (by omega))
    (by rw [v₆ _ (by omega), hA]) (by rw [v₆ _ (by omega), hA]) hS fun τ hτ => ?_
  have vτ : ∀ x, x < t + 2300 → τ.var x = σ.var x := fun x hx => by
    rw [hτ.keeps.var x (by unfold ScanVars; omega)]; exact v₆ x hx
  refine (FPass.copy_wp (N := (arcs G R).length) (by rw [vτ _ (by omega), hA])
    (by rw [vτ _ (by omega), h1])
    hτ.rk
    (by rw [hτ.keeps.arr _ (by omega), K₆.arr _ (by omega), a₅ _ (by omega), h23])
    (by omega) (by omega) (by omega) (by omega)).mono
    fun c₄ σ₈ ⟨hc₄, h23', K₈, L₈, U₈⟩ => ?_
  set ρ := (((σ₈.free (a + 1123)).free (a + 1122)).free (a + 1121)).free (a + 1120) with hρ
  have L₈' : σ₈.live = (a + 1123) :: (a + 1122) :: (a + 1121) :: (a + 1120) :: σ.live := by
    rw [L₈, hτ.live, L₆, L₅]
  have hLρ : ρ.live = σ.live := by simp [hρ, L₈']
  have k₆ : Keeps (win t 2300 2400) (wordsArrs a) σ σ₆ :=
    ((((((Keeps.refl σ).alloc (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
      (ints G R).flatten.length).trans
      (K₂.mono (fun x h => by simp only [win] at h ⊢; omega)
        fun B h => Or.inr (Or.inr (Or.inr (by omega))))).alloc
        (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) (arcs G R).length).trans
      (K₄.mono (fun x h => by simp only [win]; omega) fun B h => by omega)).alloc
        (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) (arcs G R).length).trans
      (K₆.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by omega)
  have kρ : Keeps (win t 2300 2400) (wordsArrs a) σ ρ :=
    ((((k₆.trans (hτ.keeps.mono (fun x h => by unfold ScanVars at h; simp only [win]; omega)
        fun B h => by omega)).trans
      (K₈.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => Or.inl h)).free
        (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))).free
        (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))).free
        (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) |>.free
        (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  have e23 : ρ.arr (a + 1023) = atab G R (fun h => wordRank G (storedWord G h)) := by
    simp only [hρ, HState.free_arr, show a + 1023 ≠ a + 1120 by omega,
      show a + 1023 ≠ a + 1121 by omega, show a + 1023 ≠ a + 1122 by omega,
      show a + 1023 ≠ a + 1123 by omega, ↓reduceIte, h23']
    exact tab_eq_atab hG fun x => (wordRank_eq_rankBy hG x).symm
  have e24 : ρ.arr (a + 1024) = atab G R (fun h => bit (word G h = storedWord G h)) := by
    simp only [hρ, HState.free_arr, show a + 1024 ≠ a + 1120 by omega,
      show a + 1024 ≠ a + 1121 by omega, show a + 1024 ≠ a + 1122 by omega,
      show a + 1024 ≠ a + 1123 by omega, ↓reduceIte]
    rw [K₈.arr _ (by omega), hτ.keeps.arr _ (by omega), hF24]
    exact tab_eq_atab hG (f24Of_arcIdx hG)
  have e25 : ρ.arr (a + 1025) = atab G R (fun h => bit (IsStored G h)) := by
    simp only [hρ, HState.free_arr, show a + 1025 ≠ a + 1120 by omega,
      show a + 1025 ≠ a + 1121 by omega, show a + 1025 ≠ a + 1122 by omega,
      show a + 1025 ≠ a + 1123 by omega, ↓reduceIte]
    rw [K₈.arr _ (by omega), hτ.keeps.arr _ (by omega), hF25]
    exact tab_eq_atab hG (f25Of_arcIdx hG)
  refine ⟨by omega, e23, e24, e25, kρ, hLρ, ?_⟩
  simp only [HState.used, hLρ]
  refine usedOf_congr fun B hB => ?_
  by_cases h3 : B = a + 1023
  · subst h3; rw [e23, h23, atab, List.length_map]
  by_cases h4 : B = a + 1024
  · subst h4; rw [e24, h24, atab, List.length_map]
  by_cases h5 : B = a + 1025
  · subst h5; rw [e25, h25, atab, List.length_map]
  have hB' : B < a + 1100 ∨ a + 1300 ≤ B := by
    by_contra h
    push Not at h
    exact hl (B - a) (by omega) (by omega) (by rwa [show a + (B - a) = B by omega])
  rw [kρ.arr B (by omega)]

end Body

/-! ### The contract -/

set_option maxRecDepth 8192 in
/-- **The contract of the stage `words`**, for the programs `R` whose program of the stage is
`wordsP`. The hypothesis on the graph is not used. -/
theorem words_spec (R : Procs) (hR : R.words = wordsP) :
    StageSpec (fun G _ es _ _ t a => words G es R t a) fun G _ ℓ => KernelAccepts G ℓ := by
  intro n G _ es ℓ U loc t a w hes _ hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, -, -⟩ := hp
  have hG : Peel.IsRowsOf G (rows es) := Peel.isRowsOf_row_half hes
  have hA2 := length_arcs_le G (es := es)
  have hL2 := length_flatten_ints_le hG
  have mA : ∀ i ∈ [1005, 1006, 1007, 1008, 1009, 1022], i ∈ (words G es R t a).needA :=
    fun i hi => by simpa [words, wordsShape] using hi
  have mV : ∀ x ∈ [0, 4, 1000, 1002], x ∈ (words G es R t a).needV :=
    fun x hx => by simpa [words, wordsShape] using hx
  have h05 : σ.arr (a + 1005) = atab G (rows es) fun h => h.1.fst.val :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (mA _ (by simp))
  have h06 : σ.arr (a + 1006) = atab G (rows es) fun h => vnum G ((kernel G).head h) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (mA _ (by simp))
  have h07 : σ.arr (a + 1007) = atab G (rows es) fun h => arcIdx G (rows es) ((kernel G).opp h) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (mA _ (by simp))
  have h08 : σ.arr (a + 1008) =
      tab ((arcs G (rows es)).length + 1) (offs (ints G (rows es))) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (mA _ (by simp))
  have h09 : σ.arr (a + 1009) = (ints G (rows es)).flatten :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (mA _ (by simp))
  have h22 : σ.arr (a + 1022) = List.ofFn fun v => bit (v ∈ core G) * coreRank G v :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (mA _ (by simp))
  have hn : σ.var t = n := hH.var_eq (x := 0) (by unfold VL; mem_tac) (mV _ (by simp))
  have h1 : σ.var (t + 4) = 1 := hH.var_eq (x := 4) (by unfold VL; mem_tac) (mV _ (by simp))
  have hA : σ.var (t + 1000) = (arcs G (rows es)).length :=
    hH.var_eq (x := 1000) (by unfold VL; mem_tac) (mV _ (by simp))
  have hL : σ.var (t + 1002) = (ints G (rows es)).flatten.length :=
    hH.var_eq (x := 1002) (by unfold VL; mem_tac) (mV _ (by simp))
  have hsc : ∀ i, 1100 ≤ i → i < 1300 → i ∈ (words G es R t a).scratch := fun i h₁ h₂ => by
    simp only [words, wordsShape, sc, List.mem_range'_1]
    omega
  have hgv : ∀ i ∈ [1023, 1024, 1025], i ∈ (words G es R t a).giveA :=
    fun i hi => by simpa [words, wordsShape] using hi
  have d3 : ∀ i ∈ [1023, 1024, 1025], a + i ∉ σ.live :=
    fun i hi => hdead _ ⟨i, Or.inr (hgv i hi), rfl⟩
  have dsc : ∀ i, 1100 ≤ i → i < 1300 → a + i ∉ σ.live := fun i h₁ h₂ =>
    hdead _ ⟨i, Or.inl (hsc i h₁ h₂), rfl⟩
  have d23 := d3 1023 (by simp)
  have d24 := d3 1024 (by simp)
  have d25 := d3 1025 (by simp)
  have hpk : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  show WP w (R.words t a k) _ σ
  rw [hR, wordsP, wp_scope, hA]
  refine ⟨d23, by omega, ?_⟩
  rw [wp_scope]
  simp only [HState.alloc_var, hA, HState.alloc_live, List.mem_cons, not_or]
  refine ⟨⟨by omega, d24⟩, by rw [HState.used_alloc _ d23]; omega, ?_⟩
  rw [wp_scope]
  simp only [HState.alloc_var, hA, HState.alloc_live, List.mem_cons, not_or]
  refine ⟨⟨by omega, by omega, d25⟩, by
    rw [HState.used_alloc _ (by simp; omega), HState.used_alloc _ d23]; omega, ?_⟩
  set σ₃ := ((σ.alloc (a + 1023) (arcs G (rows es)).length).alloc (a + 1024)
    (arcs G (rows es)).length).alloc (a + 1025) (arcs G (rows es)).length with hσ₃
  have L₃ : σ₃.live = (a + 1025) :: (a + 1024) :: (a + 1023) :: σ.live := rfl
  have u₃ : σ₃.used = σ.used + (arcs G (rows es)).length + (arcs G (rows es)).length +
      (arcs G (rows es)).length := by
    rw [hσ₃, HState.used_alloc _ (by simp; omega), HState.used_alloc _ (by simp; omega),
      HState.used_alloc _ d23]
  have a₃ : ∀ B, B ≠ a + 1023 → B ≠ a + 1024 → B ≠ a + 1025 → σ₃.arr B = σ.arr B :=
    fun B h₁ h₂ h₃ => by simp [hσ₃, h₁, h₂, h₃]
  rw [wp_seq]
  refine (wordsBody_wp G hG (t := t) (a := a) (σ := σ₃) (by simp [hσ₃, hn])
    (by simp [hσ₃, h1]) (by simp [hσ₃, hA]) (by simp [hσ₃, hL])
    (by rw [a₃ _ (by omega) (by omega) (by omega), h05])
    (by rw [a₃ _ (by omega) (by omega) (by omega), h06])
    (by rw [a₃ _ (by omega) (by omega) (by omega), h07])
    (by rw [a₃ _ (by omega) (by omega) (by omega), h08])
    (by rw [a₃ _ (by omega) (by omega) (by omega), h09])
    (by rw [a₃ _ (by omega) (by omega) (by omega), h22])
    (by simp [hσ₃]) (by simp [hσ₃]) (by simp [hσ₃])
    (fun i h₁ h₂ => by
      rw [L₃]
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, dsc i h₁ h₂⟩)
    (by rw [u₃]; omega)).mono fun c τ ⟨hc, e23, e24, e25, K, L, U'⟩ => ?_
  have hgive : Holds t a (FL G es ℓ loc) (VL G es ℓ U) (words G es R t a).giveA
      (words G es R t a).giveV τ := by
    refine ⟨fun p hp hi => ?_, fun p hp hx => by simp [words, wordsShape] at hx⟩
    have q3 : is 1023 (atab G (rows es) fun h => wordRank G (storedWord G h)) ∈
        FL G es ℓ loc := mem_FLK (by unfold FLK; mem_tac)
    have q4 : is 1024 (atab G (rows es) fun h => bit (word G h = storedWord G h)) ∈
        FL G es ℓ loc := mem_FLK (by unfold FLK; mem_tac)
    have q5 : is 1025 (atab G (rows es) fun h => bit (IsStored G h)) ∈ FL G es ℓ loc :=
      mem_FLK (by unfold FLK; mem_tac)
    simp only [words, wordsShape, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi | hi
    · obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp q3 hi
      exact e23
    · obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp q4 hi
      exact e24
    · obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp q5 hi
      exact e25
  have harrs : ∀ B, wordsArrs a B → (words G es R t a).arrs a B := by
    rintro B (rfl | rfl | rfl | ⟨h₁, h₂⟩)
    · exact ⟨1023, Or.inr (hgv _ (by simp)), rfl⟩
    · exact ⟨1024, Or.inr (hgv _ (by simp)), rfl⟩
    · exact ⟨1025, Or.inr (hgv _ (by simp)), rfl⟩
    · exact ⟨B - a, Or.inl (hsc _ (by omega) (by omega)), by omega⟩
  refine (hk (fun h => h) τ ⟨hgive, K.inp, ?_⟩).mono fun c' τ' hq =>
    hQ _ _ _ ?_ (by simpa using hq)
  · refine ⟨fun x hx => ?_, fun B hB => ?_, ?_, ?_, K.out, K.tape, K.head⟩
    · rw [K.var x hx]; rfl
    · rw [K.arr B fun h => hB (harrs B h)]
      exact a₃ B (fun h => hB (harrs B (Or.inl h))) (fun h => hB (harrs B (Or.inr (Or.inl h))))
        fun h => hB (harrs B (Or.inr (Or.inr (Or.inl h))))
    · rw [L, L₃]; rfl
    · rw [U', u₃]; simp only [words]; ring
  · change c + c' + (arcs G (rows es)).length + 1 + (arcs G (rows es)).length + 1 +
      (arcs G (rows es)).length + 1 ≤ 2000 * (n + es.length + 1) + c'
    omega

end GraphLinear.KernelMachine
