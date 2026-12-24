import GraphLinear.BlocksMachine.Contracts

/-!
# Rounds in a loop and the rounds of Cut

refinement lem::monotone, `k` times: `roundsLoop` runs `k` counting rounds on the rows of a
compact matrix, on the colours in a scratch array, in at most `k (606 (u + h + 1) + 9) + 3`
operations (`roundsLoop_wp`). The rounds of `Cut` (refinement def::cut) are `t` rounds, the
snapshot `Q_t`, `4 t` more rounds, the snapshot `Q_{5t}` and the last round into the output
colours (`cutRounds_wp`).
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured

/-- **`k` rounds in a loop** (refinement lem::monotone, `k` times): the colours `d` in the
scratch array `e` become `roundsOn A univ d k`, in at most `k (606 (u + h + 1) + 9) + 3`
operations. -/
theorem roundsLoop_wp {R : Procs} (hR : Contracts R) {w v e OFF ADJ lim u k : ℕ} {A : Mat u}
    {d : Fin u → ℕ} {ρ : HState} (hu : ρ.var v = u) (hh : ρ.var (v + 1) = onesOn A univ)
    (hrows : RowsAt A OFF ADJ ρ) (hcur : ColAt d e ρ) (hd : ∀ x, d x < u)
    (hlim : ρ.var lim = k) (hone : ρ.var (v + 13) = 1)
    (hlv : lim ≠ v + 10 ∧ lim ≠ v + 12 ∧ ¬ win v 40 200 lim)
    (hl0 : u ≤ (ρ.arr e).length) (hl1 : u ≤ (ρ.arr (e + 1)).length)
    (ho : OFF < e ∨ e + 80 ≤ OFF) (ha : ADJ < e ∨ e + 80 ≤ ADJ)
    (hdead : Dead (e + 16) 64 ρ) (hcap : ρ.used + 64 * (u + onesOn A univ + 1) < 2 ^ w)
    (hk : k + 1 < 2 ^ w) :
    WP w (roundsLoop R v e OFF ADJ lim) (fun c τ =>
      c ≤ k * (606 * (u + onesOn A univ + 1) + 9) + 3 ∧ ColAt (roundsOn A univ d k) e τ ∧
      Fr (fun x => x = v + 10 ∨ x = v + 12 ∨ win v 40 200 x)
        (fun B => B = e ∨ B = e + 1 ∨ e + 16 ≤ B ∧ B < e + 80) ρ τ) ρ := by
  obtain ⟨hl10, hl12, hlw⟩ := hlv
  have w10 : ¬ win v 40 200 (v + 10) := by simp only [win]; omega
  have w12 : ¬ win v 40 200 (v + 12) := by simp only [win]; omega
  have w13 : ¬ win v 40 200 (v + 13) := by simp only [win]; omega
  have wv : ¬ win v 40 200 v := by simp only [win]; omega
  have wv1 : ¬ win v 40 200 (v + 1) := by simp only [win]; omega
  unfold roundsLoop forLoop
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [Machine.AluOp.eval, HState.setVar_var, Function.update_self,
    Function.update_of_ne hl10]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_le (c := v + 12) k (fun i τ => ColAt (roundsOn A univ d i) e τ ∧
      Fr (fun x => x = v + 10 ∨ x = v + 12 ∨ win v 40 200 x)
        (fun B => B = e ∨ B = e + 1 ∨ e + 16 ≤ B ∧ B < e + 80) ρ τ ∧
      τ.var (v + 10) = i ∧ τ.var (v + 12) = (if i < k then 1 else 0))
    (fun _ => 606 * (u + onesOn A univ + 1) + 8) ?_ ?_ ?_ ?_
  · rintro i τ hi ⟨-, -, -, h12⟩
    rw [h12]
    split_ifs with h <;> simp <;> omega
  · rintro i τ hi ⟨hc, hf, hvi, hvf⟩
    have tu : τ.var v = u := by rw [hf.var v (by simp only [win] at *; omega), hu]
    have th : τ.var (v + 1) = onesOn A univ := by
      rw [hf.var (v + 1) (by simp only [win] at *; omega), hh]
    have tr : RowsAt A OFF ADJ τ := hrows.of_eq (hf.arr OFF (by omega)) (hf.arr ADJ (by omega))
    have td : Dead (e + 16) 64 τ := hdead.of_fr hf
    rw [wp_seq, wp_seq]
    refine (hR.round w v (e + 16) OFF ADJ e (e + 1) u A (roundsOn A univ d i) τ tu th tr hc
      (roundsOn_lt A hd i) (by rw [hf.len]; exact hl1) (by omega) (by omega) (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          omega) td (by rw [hf.used]; exact hcap)).mono ?_
    rintro k₁ τ₁ ⟨hk₁, hq₁, f₁⟩
    refine (hR.copy w v (e + 1) e u (List.ofFn (roundsOn A univ d (i + 1))) τ₁
      (by rw [f₁.var v wv, tu]) List.length_ofFn hq₁
      (by rw [f₁.len, hf.len]; exact hl0) (by omega) (by omega)).mono ?_
    rintro k₂ τ₂ ⟨hk₂, hq₂, f₂⟩
    have t10 : τ₂.var (v + 10) = i := by rw [f₂.var _ w10, f₁.var _ w10, hvi]
    have t13 : τ₂.var (v + 13) = 1 := by
      rw [f₂.var _ w13, f₁.var _ w13, hf.var _ (by simp only [win]; omega), hone]
    have tl : τ₂.var lim = k := by
      rw [f₂.var _ hlw, f₁.var _ hlw, hf.var _ (by simp only [win] at *; omega), hlim]
    rw [wp_seq, wp_alu]
    simp only [Machine.AluOp.eval, t10, t13]
    refine ⟨by omega, ?_⟩
    rw [wp_alu]
    simp only [Machine.AluOp.eval, HState.setVar_var, Function.update_self,
      Function.update_of_ne hl10, tl]
    refine ⟨by split_ifs <;> omega, ?_, hq₂, ?_, ?_, ?_⟩
    · have : 6 * u + 6 ≤ 6 * (u + onesOn A univ + 1) := by omega
      omega
    · refine ((((hf.trans (f₁.mono (fun x hx => Or.inr (Or.inr hx)) fun B hB => ?_)).trans
        (f₂.mono (fun x hx => Or.inr (Or.inr hx)) fun B hB => ?_)).trans
        (Fr.setVar _ (Or.inl rfl) _)).trans (Fr.setVar _ (Or.inr (Or.inl rfl)) _))
      · omega
      · omega
    · simp
    · simp
  · rintro c τ hc ⟨hq, hf, -, -⟩
    refine ⟨?_, hq, hf⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hc
    have e9 : k * (606 * (u + onesOn A univ + 1) + 8 + 1) =
      k * (606 * (u + onesOn A univ + 1) + 9) := rfl
    omega
  · refine ⟨hcur.of_eq rfl, (Fr.setVar _ (Or.inl rfl) _).trans
      (Fr.setVar _ (Or.inr (Or.inl rfl)) _), ?_, ?_⟩
    · simp
    · simp [hlim]

/-- The rounds of `cutStage`, after the allocation of its scratch arrays, with a continuation. -/
theorem cutRounds_wp {R : Procs} (hR : Contracts R) {w v e OFF ADJ COL OFF2 ADJ2 COL2 u t : ℕ}
    {A : Mat u} {c : Fin u → ℕ} {ρ : HState} {k : Stmt} {Q : ℕ → HState → Prop}
    (hu : ρ.var v = u) (hh : ρ.var (v + 1) = onesOn A univ) (ht : ρ.var (v + 2) = t)
    (htw : 5 * t + 2 < 2 ^ w) (hrows : RowsAt A OFF ADJ ρ)
    (hcol : ColAt c COL ρ) (hlt : ∀ x, c x < u) (hcol2 : u ≤ (ρ.arr COL2).length)
    (hl0 : u ≤ (ρ.arr e).length) (hl1 : u ≤ (ρ.arr (e + 1)).length)
    (hl2 : u ≤ (ρ.arr (e + 2)).length) (hl3 : u ≤ (ρ.arr (e + 3)).length)
    (hnd : [OFF, ADJ, COL, OFF2, ADJ2, COL2].Nodup)
    (hout : ∀ B ∈ [OFF, ADJ, COL, OFF2, ADJ2, COL2], B < e ∨ e + 80 ≤ B)
    (hdead : Dead (e + 16) 64 ρ) (hcap : ρ.used + 64 * (u + onesOn A univ + 1) < 2 ^ w)
    (hk : ∀ c₀ τ, c₀ ≤ 3030 * (t * (u + onesOn A univ + 1)) + 45 * t +
        618 * (u + onesOn A univ + 1) + 9 →
      ColAt (roundsOn A univ c t) (e + 2) τ → ColAt (roundsOn A univ c (5 * t)) (e + 3) τ →
      ColAt (roundsOn A univ c (5 * t + 1)) COL2 τ →
      Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80) ρ τ →
      WP w k (fun c' τ' => Q (c₀ + c') τ') τ) :
    WP w (cutRounds R v e OFF ADJ COL COL2 k) Q ρ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := hout
  have W40 : ∀ x, win v 40 200 x → win v 3 200 x := fun x hx => by
    simp only [win] at hx ⊢; omega
  have wv : ¬ win v 3 200 v := by simp only [win]; omega
  have wv1 : ¬ win v 3 200 (v + 1) := by simp only [win]; omega
  have wv2 : ¬ win v 3 200 (v + 2) := by simp only [win]; omega
  have nOFF : ¬ (OFF = OFF2 ∨ OFF = ADJ2 ∨ OFF = COL2 ∨ e ≤ OFF ∧ OFF < e + 80) := by
    rintro (h | h | h | ⟨h1, h2⟩)
    · subst h; simp at hnd
    · subst h; simp at hnd
    · subst h; simp at hnd
    · omega
  have nADJ : ¬ (ADJ = OFF2 ∨ ADJ = ADJ2 ∨ ADJ = COL2 ∨ e ≤ ADJ ∧ ADJ < e + 80) := by
    rintro (h | h | h | ⟨h1, h2⟩)
    · subst h; simp at hnd
    · subst h; simp at hnd
    · subst h; simp at hnd
    · omega
  have keep : ∀ τ : HState, Fr (win v 3 200)
      (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80) ρ τ →
      τ.var v = u ∧ τ.var (v + 1) = onesOn A univ ∧ τ.var (v + 2) = t ∧
        RowsAt A OFF ADJ τ ∧ Dead (e + 16) 64 τ ∧ τ.used = ρ.used := fun τ f =>
    ⟨by rw [f.var v wv, hu], by rw [f.var _ wv1, hh], by rw [f.var _ wv2, ht],
      hrows.of_eq (f.arr OFF nOFF) (f.arr ADJ nADJ), hdead.of_fr f, f.used⟩
  -- the start colours into `e`
  unfold cutRounds
  rw [wp_seq]
  refine (hR.copy w v COL e u (List.ofFn c) ρ hu List.length_ofFn hcol hl0 (by omega)
    (by omega)).mono ?_
  rintro k₁ τ₁ ⟨hk₁, hq₁, f₁⟩
  have F₁ : Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80)
      ρ τ₁ := f₁.mono W40 fun B hB => by omega
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  set τ₂ := τ₁.setVar (v + 13) 1 with hτ₂
  have F₂ : Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80)
      ρ τ₂ := F₁.trans (Fr.setVar _ (by simp only [win]; omega) _)
  obtain ⟨u₂, h₂, t₂, r₂, d₂, s₂⟩ := keep τ₂ F₂
  -- `t` rounds
  rw [wp_seq]
  refine (roundsLoop_wp hR (k := t) (d := c) u₂ h₂ r₂ hq₁ hlt t₂ (by simp [hτ₂])
    ⟨by omega, by omega, by simp only [win]; omega⟩ (by rw [F₂.len]; exact hl0)
    (by rw [F₂.len]; exact hl1) (by omega) (by omega) d₂ (by omega) (by omega)).mono ?_
  rintro k₃ τ₃ ⟨hk₃, hq₃, f₃⟩
  have F₃ : Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80)
      ρ τ₃ := F₂.trans (f₃.mono (fun x hx => by simp only [win] at hx ⊢; omega)
        fun B hB => by omega)
  obtain ⟨u₃, -, -, -, -, s₃⟩ := keep τ₃ F₃
  have o₃ : τ₃.var (v + 13) = 1 := by
    rw [f₃.var _ (by simp only [win]; omega)]; simp [hτ₂]
  -- the snapshot `Q_t` into `e + 2`
  rw [wp_seq]
  refine (hR.copy w v e (e + 2) u (List.ofFn (roundsOn A univ c t)) τ₃ u₃ List.length_ofFn
    hq₃ (by rw [F₃.len]; exact hl2) (by omega) (by omega)).mono ?_
  rintro k₄ τ₄ ⟨hk₄, hq₄, f₄⟩
  have F₄ : Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80)
      ρ τ₄ := F₃.trans (f₄.mono W40 fun B hB => by omega)
  have e₄ : τ₄.arr e = τ₃.arr e := f₄.arr e (by omega)
  have o₄ : τ₄.var (v + 13) = 1 := by rw [f₄.var _ (by simp only [win]; omega), o₃]
  -- `4 t` in `v + 14`
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [Machine.AluOp.eval, HState.setVar_var, Function.update_self,
    Function.update_of_ne (show v + 2 ≠ v + 11 by omega)]
  obtain ⟨-, -, t₄, -, -, -⟩ := keep τ₄ F₄
  rw [t₄]
  refine ⟨by omega, ?_⟩
  set τ₆ := (τ₄.setVar (v + 11) 4).setVar (v + 14) (t * 4) with hτ₆
  have F₆ : Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80)
      ρ τ₆ := (F₄.trans (Fr.setVar _ (by simp only [win]; omega) _)).trans
        (Fr.setVar _ (by simp only [win]; omega) _)
  obtain ⟨u₆, h₆, -, r₆, d₆, s₆⟩ := keep τ₆ F₆
  -- `4 t` more rounds
  rw [wp_seq]
  refine (roundsLoop_wp hR (k := t * 4) (d := roundsOn A univ c t) u₆ h₆ r₆
    (hq₃.of_eq (by simp [hτ₆, e₄])) (roundsOn_lt A hlt t) (by simp [hτ₆])
    (by simp [hτ₆, o₄]) ⟨by omega, by omega, by simp only [win]; omega⟩
    (by rw [F₆.len]; exact hl0) (by rw [F₆.len]; exact hl1) (by omega) (by omega) d₆
    (by omega) (by omega)).mono ?_
  rintro k₇ τ₇ ⟨hk₇, hq₇, f₇⟩
  have F₇ : Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80)
      ρ τ₇ := F₆.trans (f₇.mono (fun x hx => by simp only [win] at hx ⊢; omega)
        fun B hB => by omega)
  obtain ⟨u₇, -, -, -, -, s₇⟩ := keep τ₇ F₇
  have q₇ : ColAt (roundsOn A univ c (5 * t)) e τ₇ := by
    rw [show 5 * t = t + t * 4 by ring, roundsOn_add]; exact hq₇
  have a₇ : τ₇.arr (e + 2) = τ₄.arr (e + 2) := by
    rw [f₇.arr _ (by omega)]; simp [hτ₆]
  -- the snapshot `Q_{5t}` into `e + 3`
  rw [wp_seq]
  refine (hR.copy w v e (e + 3) u (List.ofFn (roundsOn A univ c (5 * t))) τ₇ u₇
    List.length_ofFn q₇ (by rw [F₇.len]; exact hl3) (by omega) (by omega)).mono ?_
  rintro k₈ τ₈ ⟨hk₈, hq₈, f₈⟩
  have F₈ : Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80)
      ρ τ₈ := F₇.trans (f₈.mono W40 fun B hB => by omega)
  obtain ⟨u₈, h₈, -, r₈, d₈, s₈⟩ := keep τ₈ F₈
  have q₈ : ColAt (roundsOn A univ c (5 * t)) e τ₈ := q₇.of_eq (f₈.arr e (by omega))
  -- the last round: `Q_{5t+1}` into `COL2`
  rw [wp_seq]
  refine (hR.round w v (e + 16) OFF ADJ e COL2 u A (roundsOn A univ c (5 * t)) τ₈ u₈ h₈ r₈ q₈
    (roundsOn_lt A hlt _) (by rw [F₈.len]; exact hcol2) (by rintro rfl; simp at hnd)
    (by rintro rfl; simp at hnd) (by omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega) d₈ (by omega)).mono ?_
  rintro k₉ τ₉ ⟨hk₉, hq₉, f₉⟩
  have F₉ : Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80)
      ρ τ₉ := F₈.trans (f₉.mono W40 fun B hB => by omega)
  have q₂ : ColAt (roundsOn A univ c t) (e + 2) τ₉ := by
    refine (show ColAt (roundsOn A univ c t) (e + 2) τ₄ from hq₄).of_eq ?_
    rw [f₉.arr _ (by omega), f₈.arr _ (by omega), a₇]
  have q₃ : ColAt (roundsOn A univ c (5 * t)) (e + 3) τ₉ :=
    (show ColAt (roundsOn A univ c (5 * t)) (e + 3) τ₈ from hq₈).of_eq (f₉.arr _ (by omega))
  have c1 : t * (606 * (u + onesOn A univ + 1) + 9) =
      606 * (t * (u + onesOn A univ + 1)) + 9 * t := by ring
  have c2 : t * 4 * (606 * (u + onesOn A univ + 1) + 9) =
      2424 * (t * (u + onesOn A univ + 1)) + 36 * t := by ring
  refine (hk (k₁ + 1 + k₃ + k₄ + 1 + 1 + k₇ + k₈ + k₉) τ₉ (by omega) q₂ q₃ hq₉ F₉).mono
    fun c' τ' h => ?_
  convert h using 1
  omega

end GraphLinear.BlocksMachine
