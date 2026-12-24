import GraphLinear.Dense.CompleteCode
import GraphLinear.Dense.CompleteRecord
import GraphLinear.Routines.Frames
import GraphLinear.Routines.TapeRelabel

/-!
# The simple loops of the completion

The loops over the `k` vertices `T[0], …, T[k - 1]` of one component, stored at the offset `o`
of the array `d + 12`: the local index (`idxLoop_wp`), the vertex colours of the local instance
(`vcLoop_wp`) and the labels with the inverse labelling (`labLoop_wp`). Each costs at most
`8 k + 3` operations and keeps everything outside a few scratch variables and its arrays.
`wp_plain` gives the frame of a statement without pushes, input, output or tape.
-/

namespace GraphLinear.Dense.Complete

open Structured Routines Routines.Tape

variable {w : ℕ}

/-- A statement without pushes, input, output or tape keeps everything outside the variables
it assigns and the arrays it writes, the live arrays and the used cells. -/
theorem wp_plain {s : Stmt} {Q : ℕ → HState → Prop} {σ : HState} (V A : ℕ → Prop)
    (h : WP w s Q σ) (hV : ∀ x, s.Assigns x → V x) (hA : ∀ B, s.Writes B → A B)
    (hP : ∀ B, ¬ s.Pushes B) (hr : ¬ s.Reads) (hp : ¬ s.Prints) (hm : ¬ s.Moves) :
    WP w s (fun c τ => Q c τ ∧ Keeps V A σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ :=
  ((h.frame').used_frame fun B _ => hP B).mono fun _ _ ⟨⟨hq, hf⟩, hu⟩ =>
    ⟨hq, hf.keeps hV hA hr hp hm, hf.live, hu⟩

/-- The entry of a list at an index where it has a value. -/
theorem getD_of_getElem? {l : List ℕ} {i x : ℕ} (h : l[i]? = some x) : l[i]?.getD 0 = x := by
  rw [h, Option.getD_some]

theorem lt_of_getElem? {l : List ℕ} {i x : ℕ} (h : l[i]? = some x) : i < l.length :=
  (List.getElem?_eq_some_iff.1 h).1

/-! ### The local index -/

section

variable {n t v d o : ℕ} {T : List (Fin n)} {σ : HState}

/-- **The local index**: `LOC[T[i]] = i` for the `k` vertices of the component, in at most
`6 k + 3` operations. -/
theorem idxLoop_wp (hT : T.Nodup) (hsep : t + 5 ≤ v ∨ v + 200 ≤ t)
    (ho : σ.var (v + 27) = o) (hk : σ.var (v + 119) = T.length) (h1 : σ.var (t + 4) = 1)
    (hF : ∀ i (hi : i < T.length), (σ.arr (d + 12))[o + i]? = some (T[i] : ℕ))
    (hL : (σ.arr (d + 11)).length = n) (hw : o + T.length + 1 < 2 ^ w) :
    WP w (idxLoop t v d) (fun c τ => (c ≤ 6 * T.length + 3 ∧
      (∀ i (hi : i < T.length), (τ.arr (d + 11))[(T[i] : ℕ)]? = some i) ∧
      (τ.arr (d + 11)).length = n) ∧ Keeps (win v 30 34) (· = d + 11) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine wp_plain (s := idxLoop t v d) (win v 30 34) (· = d + 11) ?_
    (fun x hx => by
      simp only [idxLoop, forLoop, Stmt.Assigns, or_false] at hx; simp only [win]; omega)
    (fun B hB => by simpa [idxLoop, forLoop, Stmt.Writes] using hB)
    (by simp [idxLoop, forLoop, Stmt.Pushes]) (by simp [idxLoop, forLoop, Stmt.Reads])
    (by simp [idxLoop, forLoop, Stmt.Prints]) (by simp [idxLoop, forLoop, Stmt.Moves])
  refine forLoop_wp_const T.length (fun i ρ => ρ.var (v + 27) = o ∧
      ρ.arr (d + 12) = σ.arr (d + 12) ∧ (ρ.arr (d + 11)).length = n ∧
      ∀ i' (hi' : i' < i) (hi'' : i' < T.length), (ρ.arr (d + 11))[(T[i'] : ℕ)]? = some i') 3
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega)
    hk h1 (by omega) (fun k ρ x h => by simpa [show v + 27 ≠ v + 30 by omega] using h)
    (fun k ρ x h => by simpa [show v + 27 ≠ v + 31 by omega] using h)
    ⟨ho, rfl, hL, fun i' hi' => absurd hi' (Nat.not_lt_zero _)⟩
    (fun i ρ hi ⟨ho', hF', hL', hP⟩ hiv _ _ => ?_)
    (fun c ρ hc ⟨_, _, hL', hP⟩ _ _ _ _ => ⟨by omega, fun i hi => hP i hi hi, hL'⟩)
  have hFi := hF i hi
  rw [← hF'] at hFi
  have hx : (T[i] : ℕ) < n := T[i].isLt
  wp_simp [hiv, ho', getD_of_getElem? hFi]
  refine ⟨by omega, lt_of_getElem? hFi, by rw [hL']; exact hx, le_rfl, hF', hL',
    fun i' hi' hi'' => ?_⟩
  rw [List.getElem?_set]
  by_cases he : i' = i
  · subst he
    simp [hL', hx]
  · have hne : (T[i] : ℕ) ≠ T[i'] := fun e =>
      he ((List.Nodup.getElem_inj_iff hT).1 (Fin.ext e)).symm
    simp only [hne, ↓reduceIte]
    exact hP i' (by omega) hi''

/-- **The vertex colours**: `e[i] = g i` when the array `d + 10` holds `g i` at `T[i]`, in at
most `7 k + 3` operations. -/
theorem vcLoop_wp {g : ℕ → ℕ} (hsep : t + 5 ≤ v ∨ v + 200 ≤ t)
    (ho : σ.var (v + 27) = o) (hk : σ.var (v + 119) = T.length) (h1 : σ.var (t + 4) = 1)
    (hF : ∀ i (hi : i < T.length), (σ.arr (d + 12))[o + i]? = some (T[i] : ℕ))
    (hS : ∀ i (hi : i < T.length), (σ.arr (d + 10))[(T[i] : ℕ)]? = some (g i))
    (hE : σ.arr (d + 60) = tab T.length fun _ => 0) (hw : o + T.length + 1 < 2 ^ w) :
    WP w (vcLoop t v d) (fun c τ => (c ≤ 7 * T.length + 3 ∧
      τ.arr (d + 60) = tab T.length g) ∧ Keeps (win v 30 35) (· = d + 60) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine wp_plain (s := vcLoop t v d) (win v 30 35) (· = d + 60) ?_
    (fun x hx => by
      simp only [vcLoop, forLoop, Stmt.Assigns, or_false] at hx; simp only [win]; omega)
    (fun B hB => by simpa [vcLoop, forLoop, Stmt.Writes] using hB)
    (by simp [vcLoop, forLoop, Stmt.Pushes]) (by simp [vcLoop, forLoop, Stmt.Reads])
    (by simp [vcLoop, forLoop, Stmt.Prints]) (by simp [vcLoop, forLoop, Stmt.Moves])
  refine forLoop_wp_const T.length (fun i ρ => ρ.var (v + 27) = o ∧
      ρ.arr (d + 12) = σ.arr (d + 12) ∧ ρ.arr (d + 10) = σ.arr (d + 10) ∧
      ρ.arr (d + 60) = tab T.length (fun i' => if i' < i then g i' else 0)) 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega)
    hk h1 (by omega) (fun k ρ x h => by simpa [show v + 27 ≠ v + 30 by omega] using h)
    (fun k ρ x h => by simpa [show v + 27 ≠ v + 31 by omega] using h)
    ⟨ho, rfl, rfl, by rw [hE]; exact tab_congr fun i _ => by simp⟩
    (fun i ρ hi ⟨ho', hF', hS', hE'⟩ hiv _ _ => ?_)
    (fun c ρ hc ⟨_, _, _, hE'⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · have hFi := hF i hi
    rw [← hF'] at hFi
    have hSi := hS i hi
    rw [← hS'] at hSi
    wp_simp [hiv, ho', getD_of_getElem? hFi, getD_of_getElem? hSi, hE',
      show d + 60 ≠ d + 12 by omega, show d + 60 ≠ d + 10 by omega]
    refine ⟨by omega, lt_of_getElem? hFi, lt_of_getElem? hSi, by simpa using hi, le_rfl, hF',
      hS', ?_⟩
    rw [set_tab]
    refine tab_congr fun i' _ => ?_
    rw [Function.update_apply]
    by_cases h : i' = i
    · subst h; simp
    · simp only [h, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · rw [hE']
    exact tab_congr fun i' hi' => by simp [hi']

/-- **The labels and the inverse labelling**: with the images of `ρ` in the array `d + 62`, the
array `d + 26` receives the images of `ρ⁻¹` and `LAB[T[i]] = ρ i`; the other cells of `LAB`
are kept. At most `8 k + 3` operations. -/
theorem labLoop_wp (hT : T.Nodup) {ρ : Equiv.Perm (Fin T.length)}
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t)
    (ho : σ.var (v + 27) = o) (hk : σ.var (v + 119) = T.length) (h1 : σ.var (t + 4) = 1)
    (hF : ∀ i (hi : i < T.length), (σ.arr (d + 12))[o + i]? = some (T[i] : ℕ))
    (hR : σ.arr (d + 62) = tab T.length (permTab ρ))
    (hI : σ.arr (d + 26) = tab T.length fun _ => 0) (hL : (σ.arr (d + 5)).length = n)
    (hw : o + T.length + 1 < 2 ^ w) :
    WP w (labLoop t v d) (fun c τ => (c ≤ 8 * T.length + 3 ∧
      τ.arr (d + 26) = tab T.length (permTab ρ⁻¹) ∧
      (∀ i (hi : i < T.length), (τ.arr (d + 5))[(T[i] : ℕ)]? = some (permTab ρ i)) ∧
      (∀ x, (∀ i (hi : i < T.length), x ≠ (T[i] : ℕ)) →
        (τ.arr (d + 5))[x]? = (σ.arr (d + 5))[x]?) ∧ (τ.arr (d + 5)).length = n) ∧
      Keeps (win v 30 35) (fun B => B = d + 26 ∨ B = d + 5) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine wp_plain (s := labLoop t v d) (win v 30 35) (fun B => B = d + 26 ∨ B = d + 5) ?_
    (fun x hx => by
      simp only [labLoop, forLoop, Stmt.Assigns, or_false, false_or] at hx
      simp only [win]; omega)
    (fun B hB => by simp only [labLoop, forLoop, Stmt.Writes, false_or, or_false] at hB; omega)
    (by simp [labLoop, forLoop, Stmt.Pushes]) (by simp [labLoop, forLoop, Stmt.Reads])
    (by simp [labLoop, forLoop, Stmt.Prints]) (by simp [labLoop, forLoop, Stmt.Moves])
  refine forLoop_wp_const T.length (fun i ρ' => ρ'.var (v + 27) = o ∧
      ρ'.arr (d + 12) = σ.arr (d + 12) ∧ ρ'.arr (d + 62) = σ.arr (d + 62) ∧
      ρ'.arr (d + 26) = tab T.length
        (fun a => if permTab ρ⁻¹ a < i then permTab ρ⁻¹ a else 0) ∧
      (∀ i' (hi' : i' < i) (hi'' : i' < T.length),
        (ρ'.arr (d + 5))[(T[i'] : ℕ)]? = some (permTab ρ i')) ∧
      (∀ x, (∀ i' (hi' : i' < i) (hi'' : i' < T.length), x ≠ (T[i'] : ℕ)) →
        (ρ'.arr (d + 5))[x]? = (σ.arr (d + 5))[x]?) ∧ (ρ'.arr (d + 5)).length = n) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega)
    hk h1 (by omega) (fun k ρ x h => by simpa [show v + 27 ≠ v + 30 by omega] using h)
    (fun k ρ x h => by simpa [show v + 27 ≠ v + 31 by omega] using h)
    ⟨ho, rfl, rfl, by rw [hI]; exact tab_congr fun a _ => by simp,
      fun i' hi' => absurd hi' (Nat.not_lt_zero _), fun x _ => rfl, hL⟩
    (fun i ρ' hi ⟨ho', hF', hR', hI', hP, hQ, hL'⟩ hiv _ _ => ?_)
    (fun c ρ' hc ⟨_, _, _, hI', hP, hQ, hL'⟩ _ _ _ _ => ⟨by omega, ?_, fun i hi => hP i hi hi,
      fun x hx => hQ x fun i' _ hi'' => hx i' hi'', hL'⟩)
  · have hFi := hF i hi
    rw [← hF'] at hFi
    have hri : permTab ρ i < T.length := permTab_lt ρ hi
    have hx : (T[i] : ℕ) < n := T[i].isLt
    wp_simp [hiv, ho', getD_of_getElem? hFi, hR', hR, getD_tab _ hi, hI',
      show d + 26 ≠ d + 12 by omega, show d + 5 ≠ d + 12 by omega, show d + 5 ≠ d + 26 by omega,
      show d + 26 ≠ d + 62 by omega]
    refine ⟨by simpa using hi, by simpa using hri, by omega, lt_of_getElem? hFi,
      by rw [hL']; exact hx, le_rfl, hF', ?_, fun i' hi' hi'' => ?_, fun x hx' => ?_, hL'⟩
    · rw [set_tab]
      refine tab_congr fun a ha => ?_
      rw [Function.update_apply]
      by_cases h : a = permTab ρ i
      · subst h
        simp [permTab_inv_permTab ρ hi]
      · have hne : permTab ρ⁻¹ a ≠ i := fun e => h (by
          rw [← e, permTab_permTab_inv ρ ha])
        simp only [h, ↓reduceIte]
        split_ifs <;> first | rfl | omega
    · rw [List.getElem?_set]
      by_cases he : i' = i
      · subst he
        simp [hL', hx]
      · have hne : (T[i] : ℕ) ≠ T[i'] := fun e =>
          he ((List.Nodup.getElem_inj_iff hT).1 (Fin.ext e)).symm
        simp only [hne, ↓reduceIte]
        exact hP i' (by omega) hi''
    · have hne : (T[i] : ℕ) ≠ x := fun e => hx' i (by omega) hi e.symm
      rw [List.getElem?_set]
      simp only [hne, ↓reduceIte]
      exact hQ x fun i' hi' hi'' => hx' i' (by omega) hi''
  · rw [hI']
    exact tab_congr fun a ha => by simp [permTab_lt ρ⁻¹ ha]

end

end GraphLinear.Dense.Complete
