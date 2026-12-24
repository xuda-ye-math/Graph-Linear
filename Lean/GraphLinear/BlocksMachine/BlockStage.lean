import GraphLinear.BlocksMachine.BlockPrep

/-!
# One block change on a pair form

`blockStage b v e nI S D Q nO S' D'` (refinement lem::thin, lem::cut: "bucket nonzero entries by
row and target cell"): the count `N` into `v + 48`; the points sorted by colour into `e + 3`
with the ends of the cells in `e + 2` (`sortIdxProg`) and the cell sizes in `e` (`countPass`);
the cells and rows of the pairs into `e + 4`, `e + 5` (`keyPass`); the pair indices sorted by
(row, cell of the column) into `e + 10` (`radix2Prog`); a zero stamp array `e + 11` and the
scan over the buckets. It meets `BlockSpec` (`blockStage_spec`): at most
`54 u + 111 N + 66 ≤ 300 (u + N + 1)` operations, at most `7 u + 5 N` scratch cells.
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured Routines Machine BlockRun

/-- **One block change on rows** (`BlockSpec`): variables `v + 40, …, v + 105` and `nO`,
scratch arrays `e, …, e + 11`, all allocated in scopes (the stamps are allocated zero in every
call). -/
def blockStage (b : Bool) (v e nI S D Q nO S' D' : ℕ) : Stmt :=
  .seq (.const (v + 40) 1) <| .seq (.const (v + 41) 0) <| .seq (.alu .add (v + 48) nI (v + 41)) <|
  sortIdxProg (v + 60) v v Q (e + 1) (e + 2) (e + 3) <|
  .scope e v <| .seq (countPass (v + 60) v (e + 1) Q e) <|
  .scope (e + 4) (v + 48) <| .scope (e + 5) (v + 48) <| .seq (keyPass v e S D Q) <|
  radix2Prog (v + 70) (v + 48) v v (e + 5) (e + 4) (e + 6) (e + 7) (e + 8) (e + 9) (e + 10) <|
  .scope (e + 11) v (scan b v e D nO S' D')

theorem blockStage_spec : BlockSpec blockStage := by
  intro w b v e nI S D Q nO S' D' u M q σ hu hpairs hcol hq hS'l hD'l hSD hS'n hD'n hout hnO
    hnOw hnIw hdead hcap
  obtain ⟨P, hP, hnI, hSp, hDp⟩ := hpairs
  rw [← hP.length_eq] at hS'l hD'l hcap ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'n hD'n
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
  obtain ⟨oS, oD, oQ, oS', oD'⟩ := hout
  have hL : Lay v e D nO S' D' := ⟨oS', oD', oD, fun h => hS'n.2.1 h.symm,
    fun h => hD'n.2.1 h.symm, hSD, hnOw⟩
  have hd : ∀ i, i < 64 → e + i ∉ σ.live ∧ σ.arr (e + i) = [] := hdead
  have hd0 : e ∉ σ.live := by simpa using (hd 0 (by omega)).1
  have hwI : ∀ i, 40 ≤ i → i < 200 → nI ≠ v + i := fun i h1 h2 h =>
    hnIw (by rw [h]; simp only [win]; omega)
  set N := P.length with hNdef
  set key : ℕ → ℕ := fun i => (σ.arr Q)[i]?.getD 0 with hkey
  have hkq : ∀ i < u, key i = natCol q i := fun i hi => (colAt_getD hcol hi).2
  have hkl : ∀ i < u, i < (σ.arr Q).length ∧ key i < u := fun i hi =>
    ⟨(colAt_getD hcol hi).1, by rw [hkq i hi]; exact natCol_lt hq hi⟩
  unfold blockStage
  wp_simp [hwI 41 (by omega) (by omega), hwI 40 (by omega) (by omega), hnI]
  refine ⟨by omega, by omega, ?_⟩
  set σ₁ := ((σ.setVar (v + 40) 1).setVar (v + 41) 0).setVar (v + 48) N with hσ₁
  have v1 : σ₁.var v = u := by simp [hσ₁, hu]
  refine sortIdxProg_wp (w := w) (t := v + 60) (nv := v) (kv := v) (KEY := Q) (IN := e + 1)
    (C := e + 2) (OUT := e + 3) (N := u) (K := u) (m := (σ.arr Q).length) (key := key) hkl
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by simp [hσ₁]; omega) (by simp [hσ₁, (hd 1 (by omega)).1])
    (by simp [hσ₁, (hd 3 (by omega)).1]) (by simp [hσ₁, (hd 2 (by omega)).1]) v1 v1
    (by simp [hσ₁]; exact eq_tab rfl) fun τ₁ hτ₁ => ?_
  -- the cell sizes
  have k1v : ∀ x, x < v + 60 ∨ v + 65 < x → τ₁.var x = σ₁.var x := fun x hx =>
    hτ₁.keeps.var x (by unfold Scratch; omega)
  have k1a : ∀ A, A ≠ e + 1 → A ≠ e + 2 → A ≠ e + 3 → τ₁.arr A = σ₁.arr A := fun A h1 h2 h3 =>
    hτ₁.keeps.arr A (by simp only [not_or]; exact ⟨h1, h2, h3⟩)
  have u1 : τ₁.used = σ.used + 2 * u + u := by rw [hτ₁.used]; simp [hσ₁]
  rw [wp_scope]
  refine ⟨by rw [hτ₁.live]; simp [hσ₁, hd0], by rw [k1v v (by omega), v1]; omega,
    ?_⟩
  rw [k1v v (by omega), v1, wp_seq]
  have hQ1 : (τ₁.alloc e u).arr Q = tab (σ.arr Q).length key := by
    simp only [HState.alloc_arr, show Q ≠ e by omega, ↓reduceIte]
    rw [k1a Q (by omega) (by omega) (by omega)]
    simp [hσ₁]; exact eq_tab rfl
  refine (((countPass_wp (w := w) (m := (σ.arr Q).length) (K := u) (key := key) (l := List.range u)
    (fun x hx => hkl x (List.mem_range.1 hx)) (by simp; exact lt_of_le_of_lt (by omega) hcap)
    (by omega) (by omega)
    (by omega) (by simp [k1v v (by omega), v1])
    (by simpa using hτ₁.one)
    (by simp [hτ₁.idx]) hQ1 (by simp [replicate_eq_tab])).frame').used_frame
    fun B _ => by simp [countPass, countRound, Stmt.Pushes]).mono
    fun c₂ τ₂ ⟨⟨⟨hc₂, hCS⟩, hF₂⟩, hU₂⟩ => ?_
  have K₂ : Keeps (Scratch (v + 60)) (· = e) (τ₁.alloc e u) τ₂ := countPass_keeps hF₂ rfl
  -- the keys of the pairs
  have v2 : ∀ x, x < v + 60 → τ₂.var x = σ₁.var x := fun x hx => by
    rw [K₂.var x (by unfold Scratch; omega)]; simp [k1v x (by omega)]
  have a2 : ∀ A, A ≠ e → A ≠ e + 1 → A ≠ e + 2 → A ≠ e + 3 → τ₂.arr A = σ.arr A :=
    fun A h0 h1 h2 h3 => by
      rw [K₂.arr A h0]
      simp only [HState.alloc_arr, h0, ↓reduceIte]
      rw [k1a A h1 h2 h3]
      simp [hσ₁]
  have hN2 : τ₂.var (v + 48) = N := by rw [v2 _ (by omega)]; simp [hσ₁]
  rw [wp_scope]
  refine ⟨by rw [hF₂.live]; simp [hτ₁.live, hσ₁, (hd 4 (by omega)).1], by
    rw [hN2, hU₂, HState.used_alloc _ (by rw [hτ₁.live]; simp [hσ₁, hd0]), u1]
    omega, ?_⟩
  rw [wp_scope]
  refine ⟨by simp [hF₂.live, hτ₁.live, hσ₁, (hd 5 (by omega)).1], by
    simp only [HState.alloc_var, hN2]
    rw [HState.used_alloc _ (by rw [hF₂.live]; simp [hτ₁.live, hσ₁, (hd 4 (by omega)).1]), hU₂,
      HState.used_alloc _ (by rw [hτ₁.live]; simp [hσ₁, hd0]), u1]
    omega, ?_⟩
  simp only [HState.alloc_var, hN2]
  rw [wp_seq]
  set τ₂b := (τ₂.alloc (e + 4) N).alloc (e + 5) N with hτ₂b
  have a2b : ∀ A, (A < e ∨ e + 64 ≤ A) → τ₂b.arr A = σ.arr A := fun A hA => by
    simp only [hτ₂b, HState.alloc_arr, show A ≠ e + 5 by omega, show A ≠ e + 4 by omega,
      ↓reduceIte]
    exact a2 A (by omega) (by omega) (by omega) (by omega)
  refine (keyPass_wp (w := w) (v := v) (e := e) (ρ := τ₂b) (S := S) (D := D) (Q := Q) (q := q) hP
    (by simp [hτ₂b, v2 _ (show v + 40 < v + 60 by omega), hσ₁]) (by simp [hτ₂b, hN2, hNdef])
    (by rw [a2b S oS]; exact hSp) (by rw [a2b D oD]; exact hDp)
    (by unfold ColAt; rw [a2b Q oQ]; exact hcol)
    (by simp [hτ₂b, hNdef]) (by simp [hτ₂b, hNdef])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega) (by omega)).mono fun c₃ τ₃ ⟨hc₃, hKQ, hKS, K₃, hL₃, hU₃⟩ => ?_
  -- the sorted pair indices
  have hl2 : τ₂.live = e :: (e + 2) :: (e + 3) :: (e + 1) :: σ.live := by
    rw [hF₂.live]; simp [hτ₁.live, hσ₁]
  have hl3 : τ₃.live =
      (e + 5) :: (e + 4) :: e :: (e + 2) :: (e + 3) :: (e + 1) :: σ.live := by
    rw [hL₃]; simp [hτ₂b, hl2]
  have hu3 : τ₃.used = σ.used + 4 * u + 2 * N := by
    rw [hU₃, hτ₂b, HState.used_alloc _ (by simp [hl2, (hd 5 (by omega)).1]),
      HState.used_alloc _ (by simp [hl2, (hd 4 (by omega)).1]), hU₂,
      HState.used_alloc _ (by rw [hτ₁.live]; simp [hσ₁, hd0]), u1]
    omega
  have v3 : ∀ x, x < v + 42 ∨ v + 45 < x → x < v + 60 → τ₃.var x = σ₁.var x := fun x hx hx' => by
    rw [K₃.var x (by simp only [win]; omega)]; simp [hτ₂b, v2 x hx']
  have a3 : ∀ A, (A < e ∨ e + 64 ≤ A) → τ₃.arr A = σ.arr A := fun A hA => by
    rw [K₃.arr A (by omega), a2b A hA]
  have hrl : ∀ i, 6 ≤ i → i ≤ 10 → e + i ∉ τ₃.live := fun i h1 h2 => by
    rw [hl3]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, (hd i (by omega)).1⟩
  refine radix2Prog_wp (w := w) (t := v + 70) (nv := v + 48) (kv₁ := v) (kv₂ := v)
    (KEY₁ := e + 5) (KEY₂ := e + 4) (IN := e + 6) (C₁ := e + 7) (OUT₁ := e + 8) (C₂ := e + 9)
    (OUT₂ := e + 10) (m := N) (N := N) (K₁ := u) (K₂ := u) (k₁ := rowK P) (k₂ := colK q P)
    (fun i hi => ⟨hi, rowK_lt hP hi, colK_lt hq hP hi⟩) (by omega) (by omega) (by omega)
    (by omega) (by simp) (by simp) (by simp) (by rw [hu3]; omega)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro A (rfl | rfl | rfl | rfl | rfl)
      exacts [hrl 6 le_rfl (by omega), hrl 7 (by omega) (by omega), hrl 8 (by omega) (by omega),
        hrl 9 (by omega) (by omega), hrl 10 (by omega) le_rfl])
    (by rw [v3 _ (by omega) (by omega)]; simp [hσ₁]) (by rw [v3 _ (by omega) (by omega), v1])
    (by rw [v3 _ (by omega) (by omega), v1]) hKS hKQ fun τ₄ hτ₄ => ?_
  -- the stamps and the scan
  have v4 : ∀ x, x < v + 42 ∨ v + 45 < x → x < v + 60 → τ₄.var x = σ₁.var x := fun x hx hx' => by
    rw [hτ₄.keeps.var x (by unfold Scratch; omega), v3 x hx hx']
  have a4 : ∀ A, (A < e ∨ e + 64 ≤ A) → τ₄.arr A = σ.arr A := fun A hA => by
    rw [hτ₄.keeps.arr A (by omega), a3 A hA]
  have s4 : ∀ A, A < e + 4 → τ₄.arr A = τ₂.arr A := fun A hA => by
    rw [hτ₄.keeps.arr A (by omega), K₃.arr A (by omega)]
    simp only [hτ₂b, HState.alloc_arr, show A ≠ e + 5 by omega, show A ≠ e + 4 by omega,
      ↓reduceIte]
  have s2 : ∀ A, e < A → A < e + 4 → τ₂.arr A = τ₁.arr A := fun A h1 h2 => by
    rw [K₂.arr A (by omega)]
    simp only [HState.alloc_arr, show A ≠ e by omega, ↓reduceIte]
  have hl4 : τ₄.live = (e + 9) :: (e + 10) :: (e + 7) :: (e + 8) :: (e + 6) :: (e + 5) :: (e + 4) ::
      e :: (e + 2) :: (e + 3) :: (e + 1) :: σ.live := by rw [hτ₄.live, hl3]
  rw [wp_scope]
  refine ⟨by
    rw [hl4]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, (hd 11 (by omega)).1⟩,
    by rw [v4 v (by omega) (by omega), v1, hτ₄.used, hu3]; omega, ?_⟩
  rw [v4 v (by omega) (by omega), v1]
  set τ₄a := τ₄.alloc (e + 11) u with hτ₄a
  have a4a : ∀ A, A ≠ e + 11 → τ₄a.arr A = τ₄.arr A := fun A hA => by
    simp only [hτ₄a, HState.alloc_arr, hA, ↓reduceIte]
  have hC := ctx_mk (v := v) (e := e) (D := D) (ρ := τ₄a) hq hP hkq
    (by simp only [hτ₄a, HState.alloc_var]; rw [v4 _ (by omega) (by omega)]; simp [hσ₁])
    (by simp only [hτ₄a, HState.alloc_var]; rw [v4 _ (by omega) (by omega)]; simp [hσ₁, hNdef])
    (by rw [a4a _ (by omega)]; exact hτ₄.out)
    (by rw [a4a _ (by omega), hτ₄.keeps.arr _ (by omega)]; exact hKS)
    (by rw [a4a _ (by omega), hτ₄.keeps.arr _ (by omega)]; exact hKQ)
    (by rw [a4a _ (by omega), s4 _ (by omega)]; simpa using hCS)
    (by rw [a4a _ (by omega), s4 _ (by omega), s2 _ (by omega) (by omega)]; exact hτ₁.ends)
    (by rw [a4a _ (by omega), s4 _ (by omega), s2 _ (by omega) (by omega)]; exact hτ₁.out)
    (by rw [a4a _ (by omega), a4 _ oD]; exact hDp)
  refine (scan_wp (w := w) (b := b) (M := M) hC hL hq hP
    (length_sortIdx fun i hi => (hkl i hi).2)
    (by rw [a4a _ (by omega), a4 _ oS']; exact hS'l)
    (by rw [a4a _ (by omega), a4 _ oD']; exact hD'l) (by omega)
    (by simp [hτ₄a, replicate_eq_tab])).mono fun c₅ τ₅ ⟨hc₅, W, hW, hO₅, hF₅⟩ => ?_
  -- the end: the frees, the pair form and the frame
  set ρ := (((((((((((τ₅.free (e + 11)).free (e + 9)).free (e + 10)).free (e + 7)).free
    (e + 8)).free (e + 6)).free (e + 5)).free (e + 4)).free e).free (e + 2)).free (e + 3)).free
    (e + 1) with hρ
  have hfr : ∀ A, (A < e ∨ e + 12 ≤ A) → ρ.arr A = τ₅.arr A := fun A hA => by
    simp only [hρ, HState.free_arr, show A ≠ e + 11 by omega, show A ≠ e + 10 by omega,
      show A ≠ e + 9 by omega, show A ≠ e + 8 by omega, show A ≠ e + 7 by omega,
      show A ≠ e + 6 by omega, show A ≠ e + 5 by omega, show A ≠ e + 4 by omega,
      show A ≠ e + 3 by omega, show A ≠ e + 2 by omega, show A ≠ e + 1 by omega,
      show A ≠ e by omega, ↓reduceIte]
  have hfr0 : ∀ i, i < 12 → ρ.arr (e + i) = [] := fun i hi => by
    interval_cases i <;> simp [hρ]
  have hS5 : (τ₅.arr S').take W.length = W.map Prod.fst := hO₅.s
  have hD5 : (τ₅.arr D').take W.length = W.map Prod.snd := hO₅.d
  have hWS : (W.map Prod.fst).length = W.length := List.length_map _
  have hWD : (W.map Prod.snd).length = W.length := List.length_map _
  have B1 : ∀ i, i < 12 → e ≤ e + i ∧ e + i < e + 12 := fun i hi => ⟨by omega, by omega⟩
  have K : Keeps (fun x => x = nO ∨ win v 40 200 x)
      (fun A => A = S' ∨ A = D' ∨ e ≤ A ∧ A < e + 12) σ ρ := by
    have K01 : Keeps (fun x => x = nO ∨ win v 40 200 x)
        (fun A => A = S' ∨ A = D' ∨ e ≤ A ∧ A < e + 12) σ σ₁ :=
      (((Keeps.refl σ).setVar (Or.inr (by simp only [win]; omega)) 1).setVar
        (Or.inr (by simp only [win]; omega)) 0).setVar (Or.inr (by simp only [win]; omega)) N
    have Kw := fun {V A : ℕ → Prop} {σ' τ' : HState} (h : Keeps V A σ' τ')
        (hV : ∀ x, V x → (fun x => x = nO ∨ win v 40 200 x) x)
        (hA : ∀ B, A B → (fun A => A = S' ∨ A = D' ∨ e ≤ A ∧ A < e + 12) B) => h.mono hV hA
    have K1 := Kw hτ₁.keeps (fun x h => Or.inr (by unfold Scratch at h; simp only [win]; omega))
      (fun B h => Or.inr (Or.inr (by omega)))
    have K2 := Kw K₂ (fun x h => Or.inr (by unfold Scratch at h; simp only [win]; omega))
      (fun B h => Or.inr (Or.inr (by omega)))
    have K3 := Kw K₃ (fun x h => Or.inr (by simp only [win] at h ⊢; omega))
      (fun B h => Or.inr (Or.inr (by omega)))
    have K4 := Kw hτ₄.keeps (fun x h => Or.inr (by unfold Scratch at h; simp only [win]; omega))
      (fun B h => Or.inr (Or.inr (by omega)))
    have K5 := Kw (Keeps.of_fr hF₅) (fun x h => by
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [win] at h ⊢; omega))
      (fun B h => by
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by omega)))
    exact ((((((((((((((((((((K01.trans K1).alloc (Or.inr (Or.inr (B1 0 (by omega)))) u).trans
      K2).alloc (Or.inr (Or.inr (B1 4 (by omega)))) N).alloc
      (Or.inr (Or.inr (B1 5 (by omega)))) N).trans K3).trans K4).alloc
      (Or.inr (Or.inr (B1 11 (by omega)))) u).trans K5).free
      (Or.inr (Or.inr (B1 11 (by omega))))).free (Or.inr (Or.inr (B1 9 (by omega))))).free
      (Or.inr (Or.inr (B1 10 (by omega))))).free (Or.inr (Or.inr (B1 7 (by omega))))).free
      (Or.inr (Or.inr (B1 8 (by omega))))).free (Or.inr (Or.inr (B1 6 (by omega))))).free
      (Or.inr (Or.inr (B1 5 (by omega))))).free (Or.inr (Or.inr (B1 4 (by omega))))).free
      (Or.inr (Or.inr (B1 0 (by omega))))).free (Or.inr (Or.inr (B1 2 (by omega))))).free
      (Or.inr (Or.inr (B1 3 (by omega))))).free (Or.inr (Or.inr (B1 1 (by omega))))
  have hlive : ρ.live = σ.live := by simp [hρ, hF₅.live, hτ₄a, hl4]
  have hlen : ∀ A, (A = S' ∨ A = D' ∨ e ≤ A ∧ A < e + 12) →
      (ρ.arr A).length = (σ.arr A).length := by
    rintro A (rfl | rfl | ⟨h1, h2⟩)
    · rw [hfr _ (by omega), hF₅.len, a4a _ (by omega), a4 _ oS']
    · rw [hfr _ (by omega), hF₅.len, a4a _ (by omega), a4 _ oD']
    · obtain ⟨i, rfl⟩ : ∃ i, A = e + i := ⟨A - e, by omega⟩
      rw [hfr0 i (by omega), (hd i (by omega)).2]
  simp only [List.length_range] at hc₂
  refine ⟨by omega, ⟨W, hW, by simp [hρ, hO₅.n], ?_, ?_⟩,
    (Fr.of_keeps K hlive hlen).mono (fun _ h => h) fun A h => ?_⟩
  · rw [hfr _ (by omega), List.prefix_iff_eq_take, hWS, hS5]
  · rw [hfr _ (by omega), List.prefix_iff_eq_take, hWD, hD5]
  · rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h.1, by omega⟩)

end GraphLinear.BlocksMachine
