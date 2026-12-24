import GraphLinear.BlocksMachine.Code

/-!
# The pass of the symmetrization over the pairs

`symPass v A B S D Q` reads the pairs `(x, y)` of a pair form (`x` from `S`, `y` from `D`, the
count in `v + 48`), the colours `c x`, `c y` from `Q`, and writes the pairs of `symPairs c P`
into the arrays `A` (first components) and `B` (second components): `(x, y)` and `(y, x)` when
`c x < c y`, `(x, y)` when `c x = c y`, nothing otherwise. The number of written pairs is in
`v + 50`. The pass costs at most `15 N + 3` operations for `N` pairs (`symPass_wp`).
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured Routines

/-- Write the pair (`x`, `y`) (variables) at the position `v + 50` of `A` and `B`, and count it
(the constant one in `v + 41`). -/
def symPut (v A B x y : ℕ) : Stmt :=
  .seq (.store A (v + 50) x) <| .seq (.store B (v + 50) y) (.alu .add (v + 50) (v + 50) (v + 41))

/-- One round of the pass: the pair `i` (`i` in `v + 40`) and its images. -/
def symBody (v A B S D Q : ℕ) : Stmt :=
  .seq (.load (v + 51) S (v + 40)) <| .seq (.load (v + 52) D (v + 40)) <|
  .seq (.load (v + 53) Q (v + 51)) <| .seq (.load (v + 54) Q (v + 52)) <|
  .seq (.alu .lt (v + 55) (v + 53) (v + 54)) <|
  .ite (v + 55) (.seq (symPut v A B (v + 51) (v + 52)) (symPut v A B (v + 52) (v + 51))) <|
    .seq (.alu .eq (v + 56) (v + 53) (v + 54)) <|
    .ite (v + 56) (symPut v A B (v + 51) (v + 52)) .skip

/-- The pass over the `N` pairs (`N` in `v + 48`; variables `v + 40, …, v + 56`). -/
def symPass (v A B S D Q : ℕ) : Stmt := forLoop (v + 40) (v + 48) (v + 42) (v + 41)
  (symBody v A B S D Q)

namespace SymPass

variable {u : ℕ}

/-- One more entry after a prefix. -/
theorem prefix_set {l T : List ℕ} {n a : ℕ} (h : l <+: T) (hn : n = l.length)
    (hT : n < T.length) : l ++ [a] <+: T.set n a := by
  subst hn
  have e1 : T.take l.length = (l ++ [a]).take l.length := by
    rw [← List.prefix_iff_eq_take.1 h]
    simp
  rw [List.prefix_iff_eq_take, List.length_append, List.length_singleton,
    Code.take_succ_set hT (by simp) e1]
  simp

/-- The images of one pair under the symmetrization. -/
def img (c : Fin u → ℕ) (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  if natCol c p.1 < natCol c p.2 then [p, p.swap]
  else if natCol c p.1 = natCol c p.2 then [p] else []

theorem symPairs_take_succ (c : Fin u → ℕ) {P : List (ℕ × ℕ)} {k : ℕ} (hk : k < P.length) :
    symPairs c (P.take (k + 1)) = symPairs c (P.take k) ++ img c P[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, symPairs, symPairs,
    List.flatMap_append, List.flatMap_singleton]
  rfl

theorem length_symPairs_le (c : Fin u → ℕ) (P : List (ℕ × ℕ)) :
    (symPairs c P).length ≤ 2 * P.length := by
  induction P with
  | nil => simp [symPairs]
  | cons p P ih =>
    rw [symPairs, List.flatMap_cons, List.length_append, List.length_cons]
    rw [symPairs] at ih
    have : (img c p).length ≤ 2 := by unfold img; split_ifs <;> simp
    unfold img at this
    omega

/-- Replacing an array of the written set by a list of the same length stays inside a frame. -/
theorem fr_setArr {W B : ℕ → Prop} {ρ : HState} {X : ℕ} (hX : B X) (l : List ℕ)
    (hl : l.length = (ρ.arr X).length) : Fr W B ρ (ρ.setArr X l) where
  var _ _ := rfl
  arr C hC := by
    simp only [HState.setArr_arr]
    split_ifs with e
    · exact absurd (e ▸ hX) hC
    · rfl
  len C := by
    simp only [HState.setArr_arr]
    split_ifs with e
    · rw [e, hl]
    · rfl
  live := rfl
  inp := rfl
  out := rfl
  tape := rfl
  head := rfl

/-- The rule of `symPut`. -/
theorem symPut_wp {w v A B x y : ℕ} {L : List (ℕ × ℕ)} {p : ℕ × ℕ} {ρ : HState}
    {Q : ℕ → HState → Prop}
    (hx : ρ.var x = p.1) (hy : ρ.var y = p.2) (hn : ρ.var (v + 50) = L.length)
    (h1 : ρ.var (v + 41) = 1) (hA : L.map Prod.fst <+: ρ.arr A)
    (hB : L.map Prod.snd <+: ρ.arr B) (hlA : L.length < (ρ.arr A).length)
    (hlB : L.length < (ρ.arr B).length) (hw : L.length + 1 < 2 ^ w) (hAB : A ≠ B)
    (hQ : ∀ τ, τ.var (v + 50) = (L ++ [p]).length → (L ++ [p]).map Prod.fst <+: τ.arr A →
      (L ++ [p]).map Prod.snd <+: τ.arr B → (∀ z, z ≠ v + 50 → τ.var z = ρ.var z) →
      Fr (fun z => z = v + 50) (fun X => X = A ∨ X = B) ρ τ → Q 3 τ) :
    WP w (symPut v A B x y) Q ρ := by
  unfold symPut
  wp_simp [hn, hx, hy, h1, hAB.symm]
  refine ⟨hlA, hlB, hw, hQ _ (by simp) ?_ ?_ ?_ ?_⟩
  · simp only [HState.setArr_arr, hAB, ↓reduceIte, HState.setVar_arr, List.map_append,
      List.map_singleton]
    exact prefix_set hA (by simp) hlA
  · simp only [HState.setArr_arr, HState.setVar_arr, ↓reduceIte, List.map_append,
      List.map_singleton]
    exact prefix_set hB (by simp) hlB
  · intro z hz
    simp [hz]
  · refine (fr_setArr (Or.inl rfl) _ ?_).trans ((fr_setArr (Or.inr rfl) _ ?_).trans
      (Fr.setVar (W := fun z => z = v + 50) _ rfl _))
    · simp
    · simp [hAB.symm]

end SymPass

open SymPass in
/-- **The pass over the pairs.** From a pair list `P` (`N` pairs, first components a prefix of
`S`, second components a prefix of `D`, the count in `v + 48`) with points below `u` and the
colouring `c` in `Q`, the pass writes the pairs of `symPairs c P` as prefixes of `A` and `B`
(each at least `2 N` long) and their number into `v + 50`, in at most `15 N + 3` operations; the
constant one stays in `v + 41`. -/
theorem symPass_wp {w v A B S D Q u N : ℕ} {c : Fin u → ℕ} {P : List (ℕ × ℕ)} {σ : HState}
    (hN : σ.var (v + 48) = N) (hP : P.length = N) (h1 : σ.var (v + 41) = 1)
    (h0 : σ.var (v + 50) = 0)
    (hS : P.map Prod.fst <+: σ.arr S) (hD : P.map Prod.snd <+: σ.arr D) (hQ : ColAt c Q σ)
    (hlt : ∀ p ∈ P, p.1 < u ∧ p.2 < u)
    (hA : 2 * N ≤ (σ.arr A).length) (hB : 2 * N ≤ (σ.arr B).length) (hAB : A ≠ B)
    (hAS : A ∉ [S, D, Q]) (hBS : B ∉ [S, D, Q]) (hw : 2 * N + 1 < 2 ^ w) :
    WP w (symPass v A B S D Q) (fun k τ => k ≤ 15 * N + 3 ∧ τ.var (v + 41) = 1 ∧
      τ.var (v + 50) = (symPairs c P).length ∧ (symPairs c P).map Prod.fst <+: τ.arr A ∧
      (symPairs c P).map Prod.snd <+: τ.arr B ∧
      Fr (win v 40 200) (fun X => X = A ∨ X = B) σ τ) σ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hAS hBS
  obtain ⟨hAS, hAD, hAQ⟩ := hAS
  obtain ⟨hBS, hBD, hBQ⟩ := hBS
  have hSg : ∀ k (hk : k < P.length), (σ.arr S)[k]?.getD 0 = P[k].1 := by
    intro k hk
    obtain ⟨r, hr⟩ := hS
    rw [← hr, List.getElem?_append_left (by simpa using hk)]
    simp [hk]
  have hDg : ∀ k (hk : k < P.length), (σ.arr D)[k]?.getD 0 = P[k].2 := by
    intro k hk
    obtain ⟨r, hr⟩ := hD
    rw [← hr, List.getElem?_append_left (by simpa using hk)]
    simp [hk]
  have hSl : N ≤ (σ.arr S).length := by
    obtain ⟨r, hr⟩ := hS
    rw [← hr]
    simp [hP]
  have hDl : N ≤ (σ.arr D).length := by
    obtain ⟨r, hr⟩ := hD
    rw [← hr]
    simp [hP]
  have hQl : u ≤ (σ.arr Q).length := by
    obtain ⟨r, hr⟩ := hQ
    rw [← hr]
    simp
  have hQg : ∀ x, x < u → (σ.arr Q)[x]?.getD 0 = natCol c x := by
    intro x hx
    obtain ⟨r, hr⟩ := hQ
    rw [← hr, List.getElem?_append_left (by simpa using hx)]
    simp [natCol, hx]
  have nA : ∀ X, X = S ∨ X = D ∨ X = Q → ¬ (X = A ∨ X = B) := by
    rintro X hX (e | e) <;> subst e <;> rcases hX with e' | e' | e' <;> simp_all
  refine forLoop_wp_const N (fun k ρ => ρ.var (v + 50) = (symPairs c (P.take k)).length ∧
      (symPairs c (P.take k)).map Prod.fst <+: ρ.arr A ∧
      (symPairs c (P.take k)).map Prod.snd <+: ρ.arr B ∧
      Fr (win v 40 200) (fun X => X = A ∨ X = B) σ ρ) 12 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by simp [symBody, symPut, Stmt.Assigns])
    (by simp [symBody, symPut, Stmt.Assigns]) (by simp [symBody, symPut, Stmt.Assigns]) hN h1
    (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro k ρ x ⟨a, b, b', d⟩
    exact ⟨by simpa using a, b, b', d.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · rintro k ρ x ⟨a, b, b', d⟩
    exact ⟨by simpa using a, b, b', d.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · exact ⟨by simp [h0, symPairs], by simp [symPairs], by simp [symPairs], Fr.refl σ⟩
  · rintro k ρ hk ⟨hn, hA', hB', hf⟩ hi hlim hone
    have hk' : k < P.length := by omega
    rw [symPairs_take_succ c hk']
    have hρS : ρ.arr S = σ.arr S := hf.arr S (nA S (Or.inl rfl))
    have hρD : ρ.arr D = σ.arr D := hf.arr D (nA D (Or.inr (Or.inl rfl)))
    have hρQ : ρ.arr Q = σ.arr Q := hf.arr Q (nA Q (Or.inr (Or.inr rfl)))
    have hlA : (ρ.arr A).length = (σ.arr A).length := hf.len A
    have hlB : (ρ.arr B).length = (σ.arr B).length := hf.len B
    have hLk : (symPairs c (P.take k)).length ≤ 2 * k := by
      have := length_symPairs_le c (P.take k)
      rw [List.length_take] at this
      omega
    have hp := hlt P[k] (List.getElem_mem hk')
    unfold symBody
    wp_simp [hi, hρS, hρD, hρQ, hSg k hk', hDg k hk', hQg _ hp.1, hQg _ hp.2]
    have hw1 : 1 < 2 ^ w := by omega
    have fs : ∀ {τ : HState} (x y : ℕ), v + 40 ≤ x → x < v + 200 →
        Fr (win v 40 200) (fun X => X = A ∨ X = B) τ (τ.setVar x y) :=
      fun x y h₁ h₂ => Fr.setVar _ ⟨h₁, h₂⟩ y
    have fm : ∀ {τ τ' : HState}, Fr (fun z => z = v + 50) (fun X => X = A ∨ X = B) τ τ' →
        Fr (win v 40 200) (fun X => X = A ∨ X = B) τ τ' := fun h =>
      h.mono (fun z hz => by subst hz; simp only [win]; omega) fun _ h => h
    have f5 : ∀ a, Fr (win v 40 200) (fun X => X = A ∨ X = B) σ
        (((((ρ.setVar (v + 51) P[k].1).setVar (v + 52) P[k].2).setVar (v + 53)
          (natCol c P[k].1)).setVar (v + 54) (natCol c P[k].2)).setVar (v + 55) a) := fun a =>
      ((((hf.trans (fs (v + 51) _ (by omega) (by omega))).trans
        (fs (v + 52) _ (by omega) (by omega))).trans (fs (v + 53) _ (by omega) (by omega))).trans
        (fs (v + 54) _ (by omega) (by omega))).trans (fs (v + 55) a (by omega) (by omega))
    refine ⟨by omega, by omega, by omega, by omega, by split_ifs <;> omega, ?_⟩
    by_cases hlt' : natCol c P[k].1 < natCol c P[k].2
    · have him : img c P[k] = [P[k], P[k].swap] := by simp [img, hlt']
      simp only [eq_true hlt', ↓reduceIte, one_ne_zero]
      refine symPut_wp (L := symPairs c (P.take k)) (p := P[k]) (by simp) (by simp)
        (by simp [hn]) (by simp [hone]) (by simp only [HState.setVar_arr]; exact hA')
        (by simp only [HState.setVar_arr]; exact hB') (by simp only [HState.setVar_arr]; omega)
        (by simp only [HState.setVar_arr]; omega) (by omega) hAB fun τ t50 tA tB tv tf => ?_
      refine symPut_wp (L := symPairs c (P.take k) ++ [P[k]]) (p := P[k].swap)
        (by rw [tv _ (by omega)]; simp) (by rw [tv _ (by omega)]; simp) t50
        (by rw [tv _ (by omega)]; simp [hone]) tA tB
        (by rw [tf.len]; simp only [HState.setVar_arr, List.length_append]; simp; omega)
        (by rw [tf.len]; simp only [HState.setVar_arr, List.length_append]; simp; omega)
        (by simp; omega) hAB fun τ' t50' tA' tB' _ tf' => ?_
      have e : symPairs c (P.take k) ++ img c P[k] =
          symPairs c (P.take k) ++ [P[k]] ++ [P[k].swap] := by simp [him]
      refine ⟨by omega, ?_, by rw [e]; exact tA', by rw [e]; exact tB',
        ((f5 _).trans (fm tf)).trans (fm tf')⟩
      rw [t50', him]
      simp
    · simp only [eq_false hlt', ↓reduceIte]
      refine ⟨by split_ifs <;> omega, ?_⟩
      have f6 : ∀ a b, _ := fun a b => (f5 a).trans (fs (v + 56) b (by omega) (by omega))
      by_cases heq : natCol c P[k].1 = natCol c P[k].2
      · have him : img c P[k] = [P[k]] := by simp [img, heq]
        simp only [eq_true heq, ↓reduceIte, one_ne_zero]
        refine symPut_wp (L := symPairs c (P.take k)) (p := P[k]) (by simp) (by simp)
          (by simp [hn]) (by simp [hone]) (by simp only [HState.setVar_arr]; exact hA')
          (by simp only [HState.setVar_arr]; exact hB') (by simp only [HState.setVar_arr]; omega)
          (by simp only [HState.setVar_arr]; omega) (by omega) hAB fun τ t50 tA tB _ tf => ?_
        refine ⟨by omega, by rw [t50, him]; simp, by rw [him]; exact tA, by rw [him]; exact tB,
          (f6 _ _).trans (fm tf)⟩
      · have him : img c P[k] = [] := by simp [img, hlt', heq]
        simp only [eq_false heq, ↓reduceIte, him, List.append_nil, List.length_nil,
          Nat.add_zero]
        exact ⟨by omega, hn, hA', hB', f6 _ _⟩
  · rintro c' ρ hc ⟨a, b, b', d⟩ - - - h1'
    rw [List.take_of_length_le (by omega)] at a b b'
    exact ⟨by omega, h1', a, b, b', d⟩

end GraphLinear.BlocksMachine
