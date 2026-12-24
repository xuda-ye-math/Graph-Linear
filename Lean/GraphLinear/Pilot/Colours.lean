import GraphLinear.Pilot.Contracts
import GraphLinear.Pilot.Rounds

/-!
# Two rounds of refinement on the word RAM

* `build_runs`: the incidence lists (`Incidence.build`) as a routine contract;
* `refineRound_wp`: a round of refinement (`Procs.refineRound`) from the contracts of its two
  stages: the colours `refineBy X c univ` of the colouring `c` in the array `s` are written into
  the array `d`, in at most `1000 (n + m + 1)` operations;
* `colours R t a k` allocates the arrays `a + 7, a + 8, a + 9` and fills them with the colours
  after the rounds `0, 1, 2` of the machine (`mrounds`), then runs `k` (`colours_runs`).
-/

namespace GraphLinear.Pilot

open Machine Input Structured Structured.Incidence Refine

variable {w : ℕ}

/-- The contract of `build`, from `build_wp`. -/
theorem build_runs (t a : ℕ) {n : ℕ} {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Runs w (build t a)
      (fun σ => σ.used + 2 * n + 2 * es.length + 1 < 2 ^ w ∧ σ.var t = n ∧
        σ.var (t + 1) = 2 * es.length ∧ σ.arr a = flat es ∧ a + 1 ∉ σ.live ∧
        a + 2 ∉ σ.live ∧ a + 3 ∉ σ.live)
      (fun _ => False) (fun σ τ => Built t a n es σ τ)
      (fun _ => 12 * n + 30 * es.length + 19) := by
  rintro k Q σ - ⟨hcap, h0, h1, hE, hl1, hl2, hl3⟩ - hk
  exact build_wp hes hcap h0 h1 hE hl1 hl2 hl3 fun τ hb =>
    (hk not_false τ hb).mono fun c τ' h => by simpa [Nat.add_comm] using h

theorem length_vals {n : ℕ} (es : List (Fin n × Fin n)) : (vals es).length = es.length := by
  simp [vals]

/-- **A round of refinement**, from the contracts of its two stages. -/
theorem refineRound_wp {R : Procs} (hN : NbrListsSpec R.nbrLists) (hK : RankSigsSpec R.rankSigs)
    {t a s d n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (c : Fin n → ℕ) (hc : ∀ v, c v < n) {σ : HState} (hR : HasRows t a n (vals es) σ)
    (hs : σ.arr s = List.ofFn c) (hd : (σ.arr d).length = n) (hds : d ≠ s)
    (hd123 : ∀ i, 1 ≤ i → i ≤ 3 → d ≠ a + i)
    (hsc : ∀ i, 20 ≤ i → i < 80 → d ≠ a + i ∧ s ≠ a + i ∧ a + i ∉ σ.live)
    (hcap : σ.used + 2 * es.length + 128 * (n + es.length + 1) < 2 ^ w)
    (hw : 4096 * (n + es.length + 1) < 2 ^ w) :
    WP w (R.refineRound t a s d) (fun k τ => k ≤ 1000 * (n + es.length + 1) ∧
      τ.arr d = List.ofFn (refineBy X c Finset.univ) ∧ τ.inp = σ.inp ∧
      Ext (win t 60 120) (fun B => B = d ∨ a + 20 ≤ B ∧ B < a + 80) [] 0 σ τ) σ := by
  have hm2 : σ.var (t + 1) = 2 * es.length := by rw [hR.var_m2, length_vals]
  have hF := hsc 20 (by omega) (by omega)
  rw [Procs.refineRound, wp_scope, hm2]
  refine ⟨hF.2.2, by omega, ?_⟩
  set σ₁ := σ.alloc (a + 20) (2 * es.length) with hσ₁
  have ha : ∀ B, B ≠ a + 20 → σ₁.arr B = σ.arr B := fun B hB => by simp [hσ₁, hB]
  have hR₁ : HasRows t a n (vals es) σ₁ := hR.congr (by simp [hσ₁]) (by simp [hσ₁])
    (by simp [hσ₁]) (ha _ (by omega)) (ha _ (by omega)) (ha _ (by omega))
  have hl₁ : σ₁.live = (a + 20) :: σ.live := by simp [hσ₁]
  have hu₁ : σ₁.used = σ.used + 2 * es.length := HState.used_alloc _ hF.2.2 _
  rw [wp_seq]
  refine (hN w t a s (a + 20) n X es c σ₁ hes hc hR₁ (by rw [ha s hF.2.1]; exact hs)
    (by simp [hσ₁]) (Ne.symm hF.2.1) (fun i _ _ => by omega)
    (fun i h1 h2 => ⟨by omega, (hsc i (by omega) (by omega)).2.1, by
      rw [hl₁]; simp only [List.mem_cons, not_or]
      exact ⟨by omega, (hsc i (by omega) (by omega)).2.2⟩⟩)
    (by rw [hu₁]; omega) hw).mono fun c₁ τ₁ ⟨hc₁, hF₁, hi₁, e₁⟩ => ?_
  have hs_out : s < a + 20 ∨ a + 80 ≤ s := by
    by_contra h
    push Not at h
    exact (hsc (s - a) (by omega) (by omega)).2.1 (by omega)
  have hd_out : d < a + 20 ∨ a + 80 ≤ d := by
    by_contra h
    push Not at h
    exact (hsc (d - a) (by omega) (by omega)).1 (by omega)
  have hR₂ : HasRows t a n (vals es) τ₁ :=
    hR₁.ext e₁ (by simp [win]) (by simp [win]) (by simp [win]) (by omega) (by omega) (by omega)
  have hs₂ : τ₁.arr s = List.ofFn c := by
    rw [e₁.arr s (by frame_tac), ha s (by omega)]; exact hs
  have hd₂ : (τ₁.arr d).length = n := by
    rw [e₁.arr d (by frame_tac), ha d (by omega)]; exact hd
  have hl₂ : τ₁.live = (a + 20) :: σ.live := by rw [e₁.live, hl₁]; rfl
  have hu₂ : τ₁.used = σ.used + 2 * es.length := by rw [e₁.used, hu₁, Nat.add_zero]
  refine (hK w t a s (a + 20) d n X es c τ₁ hes hc hR₂ hs₂ hF₁ hd₂ hds (by omega) hd123
    (fun i h1 h2 => ⟨by omega, by omega, by omega, by
      rw [hl₂]; simp only [List.mem_cons, not_or]
      exact ⟨by omega, (hsc i (by omega) (by omega)).2.2⟩⟩)
    (by rw [hu₂]; omega) hw).mono fun c₂ τ₂ ⟨hc₂, hd₃, hi₂, e₂⟩ => ?_
  have hl₃ : τ₂.live = (a + 20) :: σ.live := by rw [e₂.live, hl₂]; rfl
  have key : usedOf τ₂.arr σ.live = usedOf σ.arr σ.live := usedOf_congr fun B hB => by
    have hB1 : B < a + 20 ∨ a + 80 ≤ B := by
      by_contra h
      push Not at h
      exact (hsc (B - a) (by omega) (by omega)).2.2 (by rwa [show a + (B - a) = B by omega])
    by_cases hBd : B = d
    · subst hBd; rw [hd₃, List.length_ofFn, hd]
    · rw [e₂.arr B (by frame_tac), e₁.arr B (by frame_tac), ha B (by omega)]
  refine ⟨by omega, by simp [show d ≠ a + 20 by omega, hd₃], by simp [hi₂, hi₁, hσ₁], ?_⟩
  exact
    { var := fun x hx => by
        simp only [win] at hx
        simp only [HState.free_var]
        rw [e₂.var x (by simp only [win]; omega), e₁.var x (by simp only [win]; omega)]
        simp [hσ₁]
      arr := fun B hB => by
        have hB' : B ≠ d ∧ (B < a + 20 ∨ a + 80 ≤ B) := by omega
        simp only [HState.free_arr, show B ≠ a + 20 by omega, ↓reduceIte]
        rw [e₂.arr B (by frame_tac), e₁.arr B (by frame_tac), ha B (by omega)]
      live := by simp [hl₃]
      used := by
        simp only [HState.used, HState.free, hl₃, List.tail_cons,
          usedOf_update_of_not_mem hF.2.2, key, Nat.add_zero]
      out := by simp [e₂.out, e₁.out, hσ₁]
      tape := by simp [e₂.tape, e₁.tape, hσ₁]
      head := by simp [e₂.head, e₁.head, hσ₁] }

/-- The colours after rounds `0`, `1`, `2` of the machine in the arrays `a + 7`, `a + 8`,
`a + 9`. -/
def colours (R : Procs) (t a : ℕ) (k : Stmt) : Stmt :=
  .scope (a + 7) t <| .scope (a + 8) t <| .scope (a + 9) t <|
    .seq (R.refineRound t a (a + 7) (a + 8)) <| .seq (R.refineRound t a (a + 8) (a + 9)) k

/-- **Two rounds of refinement** from the constant colouring. Cost
`3 (n + 1) + 2000 (n + m + 1)`. -/
theorem colours_runs {R : Procs} (hN : NbrListsSpec R.nbrLists) (hK : RankSigsSpec R.rankSigs)
    (t a : ℕ) {n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) :
    Runs w (colours R t a)
      (fun σ => HasRows t a n (vals es) σ ∧ (∀ i, 7 ≤ i → i ≤ 9 → a + i ∉ σ.live) ∧
        (∀ i, 20 ≤ i → i < 80 → a + i ∉ σ.live) ∧
        σ.used + 3 * n + 2 * es.length + 128 * (n + es.length + 1) < 2 ^ w ∧
        4096 * (n + es.length + 1) < 2 ^ w)
      (fun _ => False)
      (fun σ τ => τ.arr (a + 8) = List.ofFn (mrounds X 1) ∧
        τ.arr (a + 9) = List.ofFn (mrounds X 2) ∧ τ.inp = σ.inp ∧
        Ext (win t 60 120) (fun B => a + 7 ≤ B ∧ B ≤ a + 9 ∨ a + 20 ≤ B ∧ B < a + 80)
          [a + 9, a + 8, a + 7] (3 * n) σ τ)
      (fun _ => 3 * (n + 1) + 2000 * (n + es.length + 1)) := by
  rintro k Q σ hQ ⟨hR, hl, hl2, hcap, hw⟩ - hk
  have hk' := hk not_false
  have l7 := hl 7 (by omega) (by omega)
  have l8 := hl 8 (by omega) (by omega)
  have l9 := hl 9 (by omega) (by omega)
  have hn := hR.var_n
  simp only [colours, wp_scope, wp_seq, HState.alloc_var, HState.alloc_live, HState.free_out, hn]
  set σ₃ := ((σ.alloc (a + 7) n).alloc (a + 8) n).alloc (a + 9) n with hσ₃
  have u₁ : (σ.alloc (a + 7) n).used = σ.used + n := HState.used_alloc _ l7 _
  have u₂ : ((σ.alloc (a + 7) n).alloc (a + 8) n).used = σ.used + 2 * n := by
    rw [HState.used_alloc _ (by simp [l8]), u₁]; ring
  have u₃ : σ₃.used = σ.used + 3 * n := by
    rw [hσ₃, HState.used_alloc _ (by simp [l9]), u₂]; ring
  have r₃ : HasRows t a n (vals es) σ₃ := hR.congr (by simp [hσ₃]) (by simp [hσ₃])
    (by simp [hσ₃]) (by simp [hσ₃]) (by simp [hσ₃]) (by simp [hσ₃])
  have lv₃ : σ₃.live = (a + 9) :: (a + 8) :: (a + 7) :: σ.live := by simp [hσ₃]
  refine ⟨l7, by omega, by simp [l8], by rw [u₁]; omega, by simp [l9], by rw [u₂]; omega, ?_⟩
  -- round one
  refine (refineRound_wp hN hK hes (mrounds X 0) (fun v => by simpa using v.pos) r₃
    (by simp [hσ₃, List.ofFn_const]) (by simp [hσ₃]) (by omega) (fun i _ _ => by omega)
    (fun i h1 h2 => ⟨by omega, by omega, by simp [lv₃, hl2 i h1 h2]; omega⟩)
    (by rw [u₃]; omega) hw).mono fun c₁ τ₁ ⟨hc₁, a₁, i₁, e₁⟩ => ?_
  have r₁ : HasRows t a n (vals es) τ₁ := r₃.ext e₁ (by simp [win]) (by simp [win])
    (by simp [win]) (by frame_tac) (by frame_tac) (by frame_tac)
  -- round two
  refine (refineRound_wp hN hK hes (mrounds X 1) (fun v => mrounds_succ_lt X 0 v) r₁ a₁
    (by rw [e₁.arr _ (by frame_tac)]; simp [hσ₃]) (by omega) (fun i _ _ => by omega)
    (fun i h1 h2 => ⟨by omega, by omega, by rw [e₁.live]; simp [lv₃, hl2 i h1 h2]; omega⟩)
    (by rw [e₁.used, u₃]; omega) hw).mono fun c₂ τ₂ ⟨hc₂, a₂, i₂, e₂⟩ => ?_
  refine (hk' τ₂ ⟨by rw [e₂.arr _ (by frame_tac)]; exact a₁, a₂, ?_, ?_⟩).mono
    fun c τ' h => hQ _ _ _ (by beta_reduce; omega) h
  · rw [i₂, i₁]; simp [hσ₃]
  · refine ⟨fun x hx => ?_, fun B hB => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e₂.var x hx, e₁.var x hx]; simp [hσ₃]
    · have hB' : B ≠ a + 7 ∧ B ≠ a + 8 ∧ B ≠ a + 9 ∧ (B < a + 20 ∨ a + 80 ≤ B) := by omega
      rw [e₂.arr B (by frame_tac), e₁.arr B (by frame_tac)]
      simp [hσ₃, hB'.1, hB'.2.1, hB'.2.2.1]
    · rw [e₂.live, e₁.live, lv₃]; rfl
    · simp [e₂.used, e₁.used, u₃]
    · rw [e₂.out, e₁.out]; simp [hσ₃]
    · rw [e₂.tape, e₁.tape]; simp [hσ₃]
    · rw [e₂.head, e₁.head]; simp [hσ₃]

end GraphLinear.Pilot
