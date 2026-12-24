import GraphLinear.Dense.CompleteBody

/-!
# The labelling loops of the completion

`output` writes the labelling array `OUT` (`d + 9`): the name number `i` gets `i`
(`outNames_wp`); then, for the components in the order `ord` of the array `d + 25`, every
vertex `T[i]` of the component number `q` gets `pos + LAB[T[i]]`, where `pos` is the number of
names plus the orders of the earlier components (`outInner_wp`, `outLoop_wp`). `output_wp` gives
the cells that the lemma `exists_output_of_order` asks for, in at most `25 n + 12` operations.
-/

namespace GraphLinear.Dense.Complete

open Finset Structured Routines Routines.Tape Residual

variable {w : ℕ}

/-- The order of the list number `j`. -/
abbrev lenOf {n : ℕ} (Ts : List (List (Fin n))) (j : ℕ) : ℕ := (Ts.getD j []).length

/-- The orders of the lists, in the order `ord`, add up to the total length. -/
theorem sum_map_lenOf {n : ℕ} {Ts : List (List (Fin n))} {ord : List ℕ}
    (h : ord.Perm (List.range Ts.length)) : (ord.map (lenOf Ts)).sum = Ts.flatten.length := by
  have hr : (List.range Ts.length).map (lenOf Ts) = Ts.map List.length := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp [lenOf, List.getElem?_eq_getElem (show i < Ts.length by simpa using h₁)]
  rw [(h.map _).sum_eq, hr, List.length_flatten]

/-- The orders of the lists before the position `q` in the order `ord`, plus the order of the
list at `q`, are at most the total length. -/
theorem sum_take_add_le {n : ℕ} {Ts : List (List (Fin n))} {ord : List ℕ}
    (h : ord.Perm (List.range Ts.length)) {q : ℕ} (hq : q < ord.length) :
    ((ord.take q).map (lenOf Ts)).sum + lenOf Ts ord[q] ≤ Ts.flatten.length := by
  have e1 : (ord.take (q + 1)).map (lenOf Ts) = (ord.take q).map (lenOf Ts) ++ [lenOf Ts ord[q]] :=
    by rw [List.take_add_one, List.getElem?_eq_getElem hq, List.map_append]; rfl
  have e2 : ((ord.take (q + 1)).map (lenOf Ts)).sum ≤ (ord.map (lenOf Ts)).sum :=
    ((List.take_sublist _ _).map _).sum_le_sum fun _ _ => Nat.zero_le _
  rw [e1, List.sum_append, List.sum_singleton, sum_map_lenOf h] at e2
  exact e2

section

variable {n t v d : ℕ} {σ : HState}

/-- **The names**: `OUT[names[i]] = i`, in at most `5 |names| + 3` operations. -/
theorem outNames_wp {names : List (Fin n)} (hI : names.Nodup) (hsep : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hnn : σ.var (v + 6) = names.length) (h1 : σ.var (t + 4) = 1)
    (hN : (σ.arr (d + 3)).take names.length = names.map (·.val))
    (hL : (σ.arr (d + 9)).length = n) (hw : n + 1 < 2 ^ w) :
    WP w (outNames t v d) (fun c τ => (c ≤ 5 * names.length + 3 ∧
      (∀ i (hi : i < names.length), (τ.arr (d + 9))[(names[i] : ℕ)]? = some i) ∧
      (τ.arr (d + 9)).length = n) ∧ Keeps (win v 86 89) (· = d + 9) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  have hnl : names.length ≤ n := by simpa using hI.length_le_card
  have hNi : ∀ i (hi : i < names.length), (σ.arr (d + 3))[i]? = some (names[i] : ℕ) := by
    intro i hi
    have := congrArg (·[i]?) hN
    simpa [List.getElem?_take, hi] using this
  refine wp_plain (s := outNames t v d) (win v 86 89) (· = d + 9) ?_
    (fun x hx => by
      simp only [outNames, forLoop, Stmt.Assigns, or_false] at hx; simp only [win]; omega)
    (fun B hB => by simpa [outNames, forLoop, Stmt.Writes] using hB)
    (by simp [outNames, forLoop, Stmt.Pushes]) (by simp [outNames, forLoop, Stmt.Reads])
    (by simp [outNames, forLoop, Stmt.Prints]) (by simp [outNames, forLoop, Stmt.Moves])
  refine forLoop_wp_const names.length (fun i ρ => ρ.arr (d + 3) = σ.arr (d + 3) ∧
      (ρ.arr (d + 9)).length = n ∧ ∀ i' (hi' : i' < i) (hi'' : i' < names.length),
        (ρ.arr (d + 9))[(names[i'] : ℕ)]? = some i') 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega)
    hnn h1 (by omega) (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨rfl, hL, fun i' hi' => absurd hi' (Nat.not_lt_zero _)⟩
    (fun i ρ hi ⟨hF', hL', hP⟩ hiv _ _ => ?_)
    (fun c ρ hc ⟨_, hL', hP⟩ _ _ _ _ => ⟨by omega, fun i hi => hP i hi hi, hL'⟩)
  have hFi := hNi i hi
  rw [← hF'] at hFi
  have hx : (names[i] : ℕ) < n := names[i].isLt
  wp_simp [hiv, getD_of_getElem? hFi, show d + 9 ≠ d + 3 by omega]
  refine ⟨lt_of_getElem? hFi, by rw [hL']; exact hx, le_rfl, hF', hL', fun i' hi' hi'' => ?_⟩
  rw [List.getElem?_set]
  by_cases he : i' = i
  · subst he
    simp [hL', hx]
  · have hne : (names[i] : ℕ) ≠ names[i'] := fun e =>
      he ((List.Nodup.getElem_inj_iff hI).1 (Fin.ext e)).symm
    simp only [hne, ↓reduceIte]
    exact hP i' (by omega) hi''

/-- **The vertices of one component** `T` at the offset `o`: `OUT[T[i]] = pos + g i` when
`LAB[T[i]] = g i`; the other cells are kept. At most `8 k + 3` operations. -/
theorem outInner_wp {T : List (Fin n)} {o pos : ℕ} {g : ℕ → ℕ} (hT : T.Nodup)
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t)
    (ho : σ.var (v + 93) = o) (hk : σ.var (v + 94) = T.length) (hp : σ.var (v + 89) = pos)
    (h1 : σ.var (t + 4) = 1)
    (hF : ∀ i (hi : i < T.length), (σ.arr (d + 12))[o + i]? = some (T[i] : ℕ))
    (hG : ∀ i (hi : i < T.length), (σ.arr (d + 5))[(T[i] : ℕ)]? = some (g i))
    (hL : (σ.arr (d + 9)).length = n) (hw : o + T.length + 1 < 2 ^ w)
    (hwg : ∀ i < T.length, pos + g i < 2 ^ w) :
    WP w (forLoop (v + 95) (v + 94) (v + 96) (t + 4) (outInner v d)) (fun c τ =>
      (c ≤ 8 * T.length + 3 ∧
      (∀ i (hi : i < T.length), (τ.arr (d + 9))[(T[i] : ℕ)]? = some (pos + g i)) ∧
      (∀ x, (∀ i (hi : i < T.length), x ≠ (T[i] : ℕ)) →
        (τ.arr (d + 9))[x]? = (σ.arr (d + 9))[x]?) ∧ (τ.arr (d + 9)).length = n) ∧
      Keeps (win v 95 99) (· = d + 9) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine wp_plain (s := forLoop (v + 95) (v + 94) (v + 96) (t + 4) (outInner v d))
    (win v 95 99) (· = d + 9) ?_
    (fun x hx => by
      simp only [outInner, forLoop, Stmt.Assigns, or_false] at hx; simp only [win]; omega)
    (fun B hB => by simpa [outInner, forLoop, Stmt.Writes] using hB)
    (by simp [outInner, forLoop, Stmt.Pushes]) (by simp [outInner, forLoop, Stmt.Reads])
    (by simp [outInner, forLoop, Stmt.Prints]) (by simp [outInner, forLoop, Stmt.Moves])
  refine forLoop_wp_const T.length (fun i ρ => ρ.var (v + 93) = o ∧ ρ.var (v + 89) = pos ∧
      ρ.arr (d + 12) = σ.arr (d + 12) ∧ ρ.arr (d + 5) = σ.arr (d + 5) ∧
      (ρ.arr (d + 9)).length = n ∧
      (∀ i' (hi' : i' < i) (hi'' : i' < T.length),
        (ρ.arr (d + 9))[(T[i'] : ℕ)]? = some (pos + g i')) ∧
      (∀ x, (∀ i' (hi' : i' < i) (hi'' : i' < T.length), x ≠ (T[i'] : ℕ)) →
        (ρ.arr (d + 9))[x]? = (σ.arr (d + 9))[x]?)) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [outInner, Stmt.Assigns]) (by simp [outInner, Stmt.Assigns])
    (by simp [outInner, Stmt.Assigns]; omega)
    hk h1 (by omega)
    (fun k ρ x h => by simpa [show v + 93 ≠ v + 95 by omega, show v + 89 ≠ v + 95 by omega] using h)
    (fun k ρ x h => by simpa [show v + 93 ≠ v + 96 by omega, show v + 89 ≠ v + 96 by omega] using h)
    ⟨ho, hp, rfl, rfl, hL, fun i' hi' => absurd hi' (Nat.not_lt_zero _), fun x _ => rfl⟩
    (fun i ρ hi ⟨ho', hp', hF', hG', hL', hP, hQ⟩ hiv _ _ => ?_)
    (fun c ρ hc ⟨_, _, _, _, hL', hP, hQ⟩ _ _ _ _ => ⟨by omega, fun i hi => hP i hi hi,
      fun x hx => hQ x fun i' _ hi'' => hx i' hi'', hL'⟩)
  have hFi := hF i hi
  rw [← hF'] at hFi
  have hGi := hG i hi
  rw [← hG'] at hGi
  have hx : (T[i] : ℕ) < n := T[i].isLt
  have hgi := hwg i hi
  wp_simp [outInner, hiv, ho', hp', getD_of_getElem? hFi, getD_of_getElem? hGi,
    show d + 9 ≠ d + 12 by omega, show d + 9 ≠ d + 5 by omega]
  refine ⟨by omega, lt_of_getElem? hFi, lt_of_getElem? hGi, hgi, by rw [hL']; exact hx, le_rfl,
    hF', hG', hL', fun i' hi' hi'' => ?_, fun x hx' => ?_⟩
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

/-- The entries of the lists of a family, as stored by the offsets. -/
theorem valsOf_getD {Ts : List (List (Fin n))} (j : ℕ) :
    (valsOf Ts).getD j [] = (Ts.getD j []).map (·.val) := by
  by_cases hj : j < Ts.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      ← List.getD_eq_getElem _ [] hj]
  · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega)]
    rfl

/-- **The components in the order `ord`** (array `d + 25`): every vertex `T[i]` of the component
number `q` gets the number of names, plus the orders of the components before `q`, plus
`lab ord[q] i`, its value in `LAB`. The names keep their cells. At most
`8 |rest| + 12 N + 3` operations. -/
theorem outLoop_wp {X : Graph n} {I : Input n} {Ts : List (List (Fin n))} (hTs : Listing X I Ts)
    (hI : I.names.Nodup) {ord : List ℕ} (hord : ord.Perm (List.range Ts.length))
    {lab : ℕ → ℕ → ℕ} (hlab : ∀ j i, i < lenOf Ts j → lab j i < lenOf Ts j)
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (hN : σ.var (v + 9) = Ts.length)
    (h1 : σ.var (t + 4) = 1) (hp : σ.var (v + 89) = I.names.length) (hO : σ.arr (d + 25) = ord)
    (hoc : ∀ j ≤ Ts.length, (σ.arr (d + 13))[j]? = some (offs (valsOf Ts) j))
    (hfa : ∀ j < Ts.length, ∀ i (hi : i < lenOf Ts j),
      (σ.arr (d + 12))[offs (valsOf Ts) j + i]? = some ((Ts.getD j [])[i] : ℕ))
    (hLAB : ∀ j < Ts.length, ∀ i (hi : i < lenOf Ts j),
      (σ.arr (d + 5))[((Ts.getD j [])[i] : ℕ)]? = some (lab j i))
    (hL : (σ.arr (d + 9)).length = n)
    (hnm : ∀ i (hi : i < I.names.length), (σ.arr (d + 9))[(I.names[i] : ℕ)]? = some i)
    (hw : 2 * n + 2 < 2 ^ w) :
    WP w (forLoop (v + 90) (v + 9) (v + 91) (t + 4) (outComp t v d)) (fun c τ =>
      (c ≤ 8 * Ts.flatten.length + 12 * Ts.length + 3 ∧ (τ.arr (d + 9)).length = n ∧
      (∀ i (hi : i < I.names.length), (τ.arr (d + 9))[(I.names[i] : ℕ)]? = some i) ∧
      ∀ q (hq : q < ord.length) i (hi : i < lenOf Ts ord[q]),
        (τ.arr (d + 9))[((Ts.getD ord[q] [])[i] : ℕ)]? =
          some (I.names.length + ((ord.take q).map (lenOf Ts)).sum + lab ord[q] i)) ∧
      Keeps (win v 89 99) (· = d + 9) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  have hol : ord.length = Ts.length := by simpa using hord.length_eq
  have hmem : ∀ q (hq : q < ord.length), ord[q] < Ts.length := fun q hq =>
    List.mem_range.1 (hord.mem_iff.1 (List.getElem_mem hq))
  have hrest := card_rest hI
  have hfl := hTs.length_flatten
  have hNn := hTs.length_le
  refine wp_plain (s := forLoop (v + 90) (v + 9) (v + 91) (t + 4) (outComp t v d))
    (win v 89 99) (· = d + 9) ?_
    (fun x hx => by
      simp only [outComp, outInner, forLoop, Stmt.Assigns, or_false] at hx
      simp only [win]; omega)
    (fun B hB => by simpa [outComp, outInner, forLoop, Stmt.Writes] using hB)
    (by simp [outComp, outInner, forLoop, Stmt.Pushes])
    (by simp [outComp, outInner, forLoop, Stmt.Reads])
    (by simp [outComp, outInner, forLoop, Stmt.Prints])
    (by simp [outComp, outInner, forLoop, Stmt.Moves])
  refine forLoop_wp Ts.length (fun q ρ =>
      ρ.var (v + 89) = I.names.length + ((ord.take q).map (lenOf Ts)).sum ∧
      ρ.arr (d + 25) = ord ∧ ρ.arr (d + 13) = σ.arr (d + 13) ∧ ρ.arr (d + 12) = σ.arr (d + 12) ∧
      ρ.arr (d + 5) = σ.arr (d + 5) ∧ (ρ.arr (d + 9)).length = n ∧
      (∀ i (hi : i < I.names.length), (ρ.arr (d + 9))[(I.names[i] : ℕ)]? = some i) ∧
      ∀ q' (hq' : q' < q) (hq'' : q' < ord.length) i (hi : i < lenOf Ts ord[q']),
        (ρ.arr (d + 9))[((Ts.getD ord[q'] [])[i] : ℕ)]? =
          some (I.names.length + ((ord.take q').map (lenOf Ts)).sum + lab ord[q'] i))
    (fun q => 8 * lenOf Ts (ord.getD q 0) + 9)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [outComp, outInner, forLoop, Stmt.Assigns])
    (by simp [outComp, outInner, forLoop, Stmt.Assigns])
    (by simp [outComp, outInner, forLoop, Stmt.Assigns]; omega) hN h1 (by omega)
    (fun k ρ x h => by simpa [show v + 89 ≠ v + 90 by omega] using h)
    (fun k ρ x h => by simpa [show v + 89 ≠ v + 91 by omega] using h)
    ⟨by simp [hp], hO, rfl, rfl, rfl, hL, hnm, fun q' hq' => absurd hq' (Nat.not_lt_zero _)⟩
    (fun q ρ hq ⟨hp', hO', hoc', hfa', hLAB', hL', hnm', hP⟩ hqv _ h1' => ?_)
    (fun c ρ hc ⟨_, _, _, _, _, hL', hnm', hP⟩ _ _ _ _ => ⟨?_, hL', hnm',
      fun q hq i hi => hP q (by omega) hq i hi⟩)
  · have hq' : q < ord.length := by omega
    set j := ord[q] with hjdef
    have hj : j < Ts.length := hmem q hq'
    have hoj := hoc j hj.le
    have hoj1 := hoc (j + 1) hj
    rw [← hoc'] at hoj hoj1
    have hOq : (ρ.arr (d + 25))[q]? = some j := by rw [hO', List.getElem?_eq_getElem hq']
    have hsucc : offs (valsOf Ts) (j + 1) = offs (valsOf Ts) j + lenOf Ts j := by
      rw [offs_succ (by simpa using hj), len, valsOf_getD, List.length_map]
    have hfl1 := offs_le_length (valsOf Ts) (j + 1)
    rw [hsucc, ← List.map_flatten, List.length_map] at hfl1
    have hsum := sum_take_add_le hord hq'
    rw [← hjdef] at hsum
    wp_simp [outComp, hqv, getD_of_getElem? hOq, getD_of_getElem? hoj, getD_of_getElem? hoj1,
      h1', show t ≠ v + 88 by omega, show t ≠ v + 89 by omega, hsucc]
    refine ⟨by rw [hO']; exact hq', lt_of_getElem? hoj, by omega, lt_of_getElem? hoj1, by omega,
      ?_⟩
    have hTj : ∀ i (hi : i < lenOf Ts j), (Ts.getD j [])[i] ∈ rest I := fun i hi =>
      hTs.mem_rest (Listing.getD_mem hj) (List.getElem_mem hi)
    have hlj : (Ts.getD j []).length = lenOf Ts j := rfl
    refine (outInner_wp (T := Ts.getD j []) (o := offs (valsOf Ts) j)
      (pos := I.names.length + ((ord.take q).map (lenOf Ts)).sum) (g := lab j)
      (hTs.nodup_getD j) hsep (by simp) (by simp [lenOf]) (by simp [hp'])
      (by simp [h1', show t ≠ v + 88 by omega, show t ≠ v + 89 by omega,
        show t ≠ v + 90 by omega])
      (fun i hi => by simp only [HState.setVar_arr]; rw [hfa']; exact hfa j hj i hi)
      (fun i hi => by simp only [HState.setVar_arr]; rw [hLAB']; exact hLAB j hj i hi)
      (by simpa using hL') (by omega) (fun i hi => by have := hlab j i hi; omega)).mono
      fun c₁ τ ⟨⟨hc₁, hW, hQ, hL₁⟩, hK, _, _⟩ => ?_
    have hv89 : τ.var (v + 89) = I.names.length + ((ord.take q).map (lenOf Ts)).sum := by
      rw [hK.var _ (by simp only [win]; omega)]; simp [hp']
    have hv94 : τ.var (v + 94) = lenOf Ts j := by
      rw [hK.var _ (by simp only [win]; omega)]; simp
    have hτa : ∀ A, A ≠ d + 9 → τ.arr A = ρ.arr A := fun A hA => by
      rw [hK.arr A hA]; simp
    have htake : ((ord.take (q + 1)).map (lenOf Ts)).sum =
        ((ord.take q).map (lenOf Ts)).sum + lenOf Ts j := by
      rw [List.take_add_one, List.getElem?_eq_getElem hq', List.map_append, List.sum_append]
      simp [hjdef]
    have hnd : ord.Nodup := hord.nodup_iff.2 List.nodup_range
    wp_simp [hv89, hv94]
    refine ⟨by omega, ?_, ?_, by rw [hτa _ (by omega)]; exact hO',
      by rw [hτa _ (by omega)]; exact hoc',
      by rw [hτa _ (by omega)]; exact hfa', by rw [hτa _ (by omega)]; exact hLAB', hL₁,
      fun i hi => ?_, fun q' hq₁ hq₂ i hi => ?_⟩
    · rw [List.getD_eq_getElem _ _ hq', ← hjdef]; omega
    · rw [htake]; ring
    · rw [hQ _ fun i' hi' he => ?_]
      · exact hnm' i hi
      · have hr := hTj i' hi'
        rw [← Fin.ext he] at hr
        exact (mem_rest_iff I _).1 hr (List.getElem_mem hi)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hq₁ with hlt | rfl
      · rw [hQ _ fun i' hi' he => ?_]
        · exact hP q' hlt hq₂ i hi
        · have hjq : ord[q'] ≠ j := fun e =>
            absurd ((List.Nodup.getElem_inj_iff hnd).1 e) (by omega)
          exact hjq (hTs.eq_of_mem (hmem q' hq₂) hj (List.getElem_mem hi)
            (by rw [Fin.ext he]; exact List.getElem_mem hi'))
      · exact hW i hi
  · have hs := sum_range_getD ord (lenOf Ts) 0
    rw [hol, sum_map_lenOf hord] at hs
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum] at hc
    omega

/-- **The labelling array**: the names, then the components in the order `ord`; at most
`5 |names| + 8 |rest| + 12 N + 8` operations. -/
theorem output_wp {X : Graph n} {I : Input n} {Ts : List (List (Fin n))} (hTs : Listing X I Ts)
    (hI : I.names.Nodup) {ord : List ℕ} (hord : ord.Perm (List.range Ts.length))
    {lab : ℕ → ℕ → ℕ} (hlab : ∀ j i, i < lenOf Ts j → lab j i < lenOf Ts j)
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (hnn : σ.var (v + 6) = I.names.length)
    (hN : σ.var (v + 9) = Ts.length) (h1 : σ.var (t + 4) = 1)
    (hD3 : (σ.arr (d + 3)).take I.names.length = I.names.map (·.val))
    (hO : σ.arr (d + 25) = ord)
    (hoc : ∀ j ≤ Ts.length, (σ.arr (d + 13))[j]? = some (offs (valsOf Ts) j))
    (hfa : ∀ j < Ts.length, ∀ i (hi : i < lenOf Ts j),
      (σ.arr (d + 12))[offs (valsOf Ts) j + i]? = some ((Ts.getD j [])[i] : ℕ))
    (hLAB : ∀ j < Ts.length, ∀ i (hi : i < lenOf Ts j),
      (σ.arr (d + 5))[((Ts.getD j [])[i] : ℕ)]? = some (lab j i))
    (hL : (σ.arr (d + 9)).length = n) (hw : 2 * n + 2 < 2 ^ w) :
    WP w (output t v d) (fun c τ =>
      (c ≤ 5 * I.names.length + 8 * Ts.flatten.length + 12 * Ts.length + 8 ∧
      (τ.arr (d + 9)).length = n ∧
      (∀ i (hi : i < I.names.length), (τ.arr (d + 9))[(I.names[i] : ℕ)]? = some i) ∧
      ∀ q (hq : q < ord.length) i (hi : i < lenOf Ts ord[q]),
        (τ.arr (d + 9))[((Ts.getD ord[q] [])[i] : ℕ)]? =
          some (I.names.length + ((ord.take q).map (lenOf Ts)).sum + lab ord[q] i)) ∧
      Keeps (win v 86 99) (· = d + 9) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  have hnl : I.names.length ≤ n := by simpa using hI.length_le_card
  rw [output, wp_seq]
  refine (outNames_wp hI hsep hnn h1 hD3 hL (by omega)).mono
    fun c₁ σ₁ ⟨⟨hc₁, hnm₁, hL₁⟩, hK₁, hl₁, hu₁⟩ => ?_
  have hv₁ : ∀ x, ¬ win v 86 89 x → σ₁.var x = σ.var x := hK₁.var
  have ha₁ : ∀ A, A ≠ d + 9 → σ₁.arr A = σ.arr A := hK₁.arr
  have h6 : σ₁.var (v + 6) = I.names.length := by
    rw [hv₁ _ (by simp only [win]; omega), hnn]
  wp_simp [h6]
  refine ⟨by omega, ?_⟩
  refine (outLoop_wp hTs hI hord
    hlab hsep (by simp; rw [hv₁ _ (by simp only [win]; omega), hN])
    (by simp [show t ≠ v + 85 by omega]; rw [hv₁ _ (by simp only [win]; omega), h1])
    (by simp) (by simp; rw [ha₁ _ (by omega), hO])
    (fun j hj => by simp; rw [ha₁ _ (by omega)]; exact hoc j hj)
    (fun j hj i hi => by simp; rw [ha₁ _ (by omega)]; exact hfa j hj i hi)
    (fun j hj i hi => by simp; rw [ha₁ _ (by omega)]; exact hLAB j hj i hi)
    (by simpa using hL₁) (fun i hi => by simpa using hnm₁ i hi) hw).mono
    fun c₂ τ ⟨⟨hc₂, hL₂, hnm₂, hP₂⟩, hK₂, hl₂, hu₂⟩ => ?_
  have hfl := hTs.flatten_le
  have hNn := hTs.length_le
  refine ⟨⟨by omega, hL₂, hnm₂, hP₂⟩, ?_, by rw [hl₂]; simp [hl₁], by rw [hu₂]; simp [hu₁]⟩
  refine (hK₁.mono (fun x hx => by simp only [win] at hx ⊢; omega) fun _ h => h).trans
    ((((Keeps.refl σ₁).setVar (by simp only [win]; omega) 0).setVar
      (by simp only [win]; omega) _).trans
      (hK₂.mono (fun x hx => by simp only [win] at hx ⊢; omega) fun _ h => h))

end

end GraphLinear.Dense.Complete
