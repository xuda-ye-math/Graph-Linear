import GraphLinear.BlocksMachine.BlockCode

/-!
# The inner loops of the scan of a block change

The three counting loops of one bucket, at the bucket of `k` pairs starting at the position
`j₀` of the sorted pair indices `O`: `stampLoop_wp` stamps the columns of the bucket with
`j₀ + 1`, `listLoop_wp` lists a cell and writes the row with its unstamped points, and
`copyLoop_wp` copies the pairs of the bucket. Each loop keeps the frame `Fr (SW v nO) (SB e S' D')`
of the scan, the variables outside its own and the arrays it does not write.
-/

namespace GraphLinear.BlocksMachine.BlockRun

open Finset Blocks Structured Routines Machine

variable {w v e D nO S' D' u : ℕ} {q : Fin u → ℕ} {P : List (ℕ × ℕ)} {O CL : List ℕ}
  {en : ℕ → ℕ} {σ : HState}

/-- The bucket of `kk` pair indices from the position `j₀`. -/
def bkt (O : List ℕ) (j₀ kk : ℕ) : List ℕ := (O.drop j₀).take kk

theorem bkt_succ {j₀ k : ℕ} (h : j₀ + k < O.length) :
    bkt O j₀ (k + 1) = bkt O j₀ k ++ [O[j₀ + k]] := by
  rw [bkt, bkt, List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem h]
  rfl

theorem lt_of_mem_O (hC : Ctx v e D q P O CL en σ) {t : ℕ} (ht : t < O.length) :
    O[t] < P.length :=
  (hC.oMem _).1 (List.getElem_mem ht)

/-- Replacing an array of the written set by a list of its length stays inside a frame. -/
theorem fr_setArr {W B : ℕ → Prop} {ρ : HState} (h : Fr W B σ ρ) {A : ℕ} (hA : B A)
    (L : List ℕ) (hl : L.length = (ρ.arr A).length) : Fr W B σ (ρ.setArr A L) :=
  h.trans ⟨fun _ _ => rfl, fun C hC => by
      simp only [HState.setArr_arr]
      split_ifs with e
      · exact absurd (by subst e; exact hA) hC
      · rfl, fun C => by
      simp only [HState.setArr_arr]
      split_ifs with e
      · subst e; exact hl
      · rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The stamps** of the columns of the bucket. -/
theorem stampLoop_wp {ρ : HState} {j₀ kk : ℕ} {st : ℕ → ℕ}
    (hC : Ctx v e D q P O CL en σ) (hL : Lay v e D nO S' D') (hf : Fr (SW v nO) (SB e S' D') σ ρ)
    (hJ : ρ.var (v + 80) = j₀) (hk : ρ.var (v + 93) = kk) (hm : ρ.var (v + 83) = j₀ + 1)
    (hjk : j₀ + kk ≤ P.length) (hcol : ∀ i < P.length, (pr P i).2 < u)
    (hst : ρ.arr (e + 11) = tab u st) (hw : P.length + 1 < 2 ^ w) :
    WP w (stampLoop v e D) (fun c ρ' => c ≤ 7 * kk + 3 ∧
      ρ'.arr (e + 11) = tab u (fun z =>
        if z ∈ (bkt O j₀ kk).map (fun i => (pr P i).2) then j₀ + 1 else st z) ∧
      Fr (SW v nO) (SB e S' D') σ ρ' ∧ (∀ y, ¬ win v 100 105 y → ρ'.var y = ρ.var y) ∧
      (∀ A, A ≠ e + 11 → ρ'.arr A = ρ.arr A)) ρ := by
  have hone : ρ.var (v + 40) = 1 := (hC.of_fr hL hf).one
  refine forLoop_wp_const kk (fun k ρ' => Fr (SW v nO) (SB e S' D') σ ρ' ∧
      (∀ y, ¬ win v 100 105 y → ρ'.var y = ρ.var y) ∧ (∀ A, A ≠ e + 11 → ρ'.arr A = ρ.arr A) ∧
      ρ'.arr (e + 11) = tab u (fun z =>
        if z ∈ (bkt O j₀ k).map (fun i => (pr P i).2) then j₀ + 1 else st z)) 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    hk hone (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro k ρ' x ⟨h1, h2, h3, h4⟩
    refine ⟨fr_setVar h1 (by simp only [win]; omega) _, fun y hy => ?_, h3, h4⟩
    rw [HState.setVar_apply, ite_eq_right (by simp only [win] at hy; omega)]
    exact h2 y hy
  · rintro k ρ' x ⟨h1, h2, h3, h4⟩
    refine ⟨fr_setVar h1 (by simp only [win]; omega) _, fun y hy => ?_, h3, h4⟩
    rw [HState.setVar_apply, ite_eq_right (by simp only [win] at hy; omega)]
    exact h2 y hy
  · refine ⟨hf, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    rw [hst]
    exact tab_congr fun z _ => by simp [bkt]
  · rintro k ρ' hk' ⟨h1, h2, h3, h4⟩ hi _ _
    have hC' := hC.of_fr hL h1
    have hJ' : ρ'.var (v + 80) = j₀ := by rw [h2 _ (by simp only [win]; omega), hJ]
    have hm' : ρ'.var (v + 83) = j₀ + 1 := by rw [h2 _ (by simp only [win]; omega), hm]
    have hjk' : j₀ + k < O.length := by rw [hC.oLen]; omega
    have hiN := lt_of_mem_O hC hjk'
    have hD := hC'.d _ hiN
    have hy := hcol _ hiN
    wp_simp [hi, hJ', hC'.o, getD_eq hjk', hD.2, h4, hm', length_tab, set_tab]
    refine ⟨by omega, hjk', hD.1, hy, by omega, ?_, ?_, ?_, ?_⟩
    · exact fr_setArr (fr_setVar (x := v + 104) (fr_setVar (x := v + 103)
        (fr_setVar (x := v + 102) h1 (by simp only [win]; omega) _)
        (by simp only [win]; omega) _) (by simp only [win]; omega) _) (Or.inr (Or.inr rfl)) _
        (by simp [h4])
    · intro y hy'
      have := h2 y hy'
      simp only [win] at hy'
      split_ifs <;> omega
    · intro A hA
      simp only [hA, ↓reduceIte]
      exact h3 A hA
    · refine tab_congr fun z _ => ?_
      rw [bkt_succ hjk', List.map_append, Function.update_apply]
      by_cases hz : z = (pr P O[j₀ + k]).2
      · simp [hz]
      · simp [hz]
  · rintro c ρ' hc ⟨h1, h2, h3, h4⟩ _ _ _ _
    exact ⟨by omega, h4, h1, h2, h3⟩

theorem length_bkt {j₀ k : ℕ} (h : j₀ + k ≤ O.length) : (bkt O j₀ k).length = k := by
  simp only [bkt, List.length_take, List.length_drop]
  omega

/-- **The copy** of the pairs of the bucket, all of the row `x`. -/
theorem copyLoop_wp {ρ : HState} {j₀ kk x : ℕ} {W : List (ℕ × ℕ)}
    (hC : Ctx v e D q P O CL en σ) (hL : Lay v e D nO S' D') (hf : Fr (SW v nO) (SB e S' D') σ ρ)
    (hJ : ρ.var (v + 80) = j₀) (hk : ρ.var (v + 93) = kk) (hx : ρ.var (v + 85) = x)
    (hjk : j₀ + kk ≤ P.length) (hrow : ∀ i ∈ bkt O j₀ kk, (pr P i).1 = x)
    (ho : Out nO S' D' W ρ) (hS : W.length + kk ≤ (σ.arr S').length)
    (hD : W.length + kk ≤ (σ.arr D').length) (hw : W.length + P.length + 1 < 2 ^ w) :
    WP w (copyLoop v e D nO S' D') (fun c ρ' => c ≤ 9 * kk + 3 ∧
      Out nO S' D' (W ++ (bkt O j₀ kk).map (pr P)) ρ' ∧
      Fr (SW v nO) (SB e S' D') σ ρ' ∧
      (∀ y, ¬ win v 100 105 y → y ≠ nO → ρ'.var y = ρ.var y) ∧
      (∀ A, A ≠ S' → A ≠ D' → ρ'.arr A = ρ.arr A)) ρ := by
  have hone : ρ.var (v + 40) = 1 := (hC.of_fr hL hf).one
  have hn : ∀ i, 40 ≤ i → i < 200 → v + i ≠ nO := fun i h1 h2 e =>
    hL.n (by rw [← e]; simp only [win]; omega)
  refine forLoop_wp_const kk (fun k ρ' => Fr (SW v nO) (SB e S' D') σ ρ' ∧
      (∀ y, ¬ win v 100 105 y → y ≠ nO → ρ'.var y = ρ.var y) ∧
      (∀ A, A ≠ S' → A ≠ D' → ρ'.arr A = ρ.arr A) ∧
      Out nO S' D' (W ++ (bkt O j₀ k).map (pr P)) ρ') 6
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns, writeP]; exact hn 100 (by omega) (by omega))
    (by simp [Stmt.Assigns, writeP]; exact hn 93 (by omega) (by omega))
    (by simp [Stmt.Assigns, writeP]; exact hn 40 (by omega) (by omega))
    hk hone (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro k ρ' y ⟨h1, h2, h3, h4⟩
    refine ⟨fr_setVar h1 (by simp only [win]; omega) _, fun z hz hz' => ?_, h3,
      h4.setVar (hn 100 (by omega) (by omega)) _⟩
    rw [HState.setVar_apply, ite_eq_right (by simp only [win] at hz; omega)]
    exact h2 z hz hz'
  · rintro k ρ' y ⟨h1, h2, h3, h4⟩
    refine ⟨fr_setVar h1 (by simp only [win]; omega) _, fun z hz hz' => ?_, h3,
      h4.setVar (hn 101 (by omega) (by omega)) _⟩
    rw [HState.setVar_apply, ite_eq_right (by simp only [win] at hz; omega)]
    exact h2 z hz hz'
  · exact ⟨hf, fun _ _ _ => rfl, fun _ _ _ => rfl, by simpa [bkt] using ho⟩
  · rintro k ρ' hk' ⟨h1, h2, h3, h4⟩ hi _ _
    have hC' := hC.of_fr hL h1
    have hJ' : ρ'.var (v + 80) = j₀ := by
      rw [h2 _ (by simp only [win]; omega) (hn 80 (by omega) (by omega)), hJ]
    have hx' : ρ'.var (v + 85) = x := by
      rw [h2 _ (by simp only [win]; omega) (hn 85 (by omega) (by omega)), hx]
    have hjk' : j₀ + k < O.length := by rw [hC.oLen]; omega
    have hiN := lt_of_mem_O hC hjk'
    have hD := hC'.d _ hiN
    have hlb : (bkt O j₀ k).length = k := length_bkt (by omega)
    simp only [wp_seq, wp_alu, wp_load, AluOp.eval, HState.setVar_apply, HState.setVar_arr,
      hi, hJ', ↓reduceIte, hC'.o, getD_eq hjk']
    refine ⟨by omega, hjk', ?_⟩
    simp only [hD.2]
    refine ⟨hD.1, ?_⟩
    have ho' : Out nO S' D' (W ++ (bkt O j₀ k).map (pr P)) (((ρ'.setVar (v + 102) (j₀ + k)).setVar
        (v + 103) O[j₀ + k]).setVar (v + 104) (pr P O[j₀ + k]).2) :=
      ((h4.setVar (hn 102 (by omega) (by omega)) _).setVar (hn 103 (by omega) (by omega)) _).setVar
        (hn 104 (by omega) (by omega)) _
    refine (writeP_wp (σ := σ) hL (hn 85 (by omega) (by omega)) (hn 104 (by omega) (by omega))
      (by simp [hC'.one]) ho' (fr_setVar (fr_setVar (fr_setVar h1 (by simp only [win]; omega) _)
        (by simp only [win]; omega) _) (by simp only [win]; omega) _)
      (by simp only [List.length_append, List.length_map, hlb]; omega)
      (by simp only [List.length_append, List.length_map, hlb]; omega)
      (by simp only [List.length_append, List.length_map, hlb]; omega)).mono
      fun c' ρ'' ⟨hc', ho'', hf'', hv'', ha''⟩ => ⟨by omega, hf'', fun z hz hz' => ?_,
        fun A h1' h2' => ?_, ?_⟩
    · rw [hv'' z hz']
      simp only [win] at hz
      simp only [HState.setVar_apply]
      split_ifs <;> first | omega | exact h2 z (by simp only [win]; omega) hz'
    · rw [ha'' A h1' h2']
      simp only [HState.setVar_arr]
      exact h3 A h1' h2'
    · have hrw : (pr P O[j₀ + k]) = (x, (pr P O[j₀ + k]).2) := by
        refine Prod.ext ?_ rfl
        exact hrow _ (by
          rw [bkt]
          refine List.mem_iff_getElem.2 ⟨k, by
            simp only [List.length_take, List.length_drop]; omega, ?_⟩
          simp)
      simp only [HState.setVar_apply, ↓reduceIte, Nat.reduceEqDiff, Nat.left_eq_add,
        OfNat.ofNat_ne_zero, hx'] at ho''
      rw [bkt_succ hjk', List.map_append, List.map_singleton, ← List.append_assoc, hrw]
      exact ho''
  · rintro c ρ' hc ⟨h1, h2, h3, h4⟩ _ _ _ _
    exact ⟨by omega, h4, h1, h2, h3⟩

/-- The pairs written when listing the points `L` of a cell for the row `x` against the stamps
`st` and the mark `mk`: the row with every unstamped point. -/
def listOut (x mk : ℕ) (st : ℕ → ℕ) (L : List ℕ) : List (ℕ × ℕ) :=
  (L.filter fun z => !decide (st z = mk)).map fun z => (x, z)

theorem listOut_take_succ {x mk k : ℕ} {st : ℕ → ℕ} {L : List ℕ} (hk : k < L.length) :
    listOut x mk st (L.take (k + 1)) = listOut x mk st (L.take k) ++
      (if st L[k] = mk then [] else [(x, L[k])]) := by
  rw [listOut, listOut, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.filter_append, List.map_append]
  congr 1
  by_cases h : st L[k] = mk <;> simp [h]

theorem length_listOut_take_le {x mk k : ℕ} {st : ℕ → ℕ} {L : List ℕ} :
    (listOut x mk st (L.take k)).length ≤ (listOut x mk st L).length := by
  simp only [listOut, List.length_map]
  exact ((List.take_sublist k L).filter _).length_le

/-- **The listing** of the cell `a` for the row `x`: the row with every point of the cell whose
stamp is not the mark is written. -/
theorem listLoop_wp {ρ : HState} {a x mk : ℕ} {st : ℕ → ℕ} {W : List (ℕ × ℕ)}
    (hC : Ctx v e D q P O CL en σ) (hL : Lay v e D nO S' D') (hf : Fr (SW v nO) (SB e S' D') σ ρ)
    (ha : a < u) (hs : ρ.var (v + 94) = (cellL q a).length)
    (hs0 : ρ.var (v + 98) = en a - (cellL q a).length) (hx : ρ.var (v + 85) = x)
    (hm : ρ.var (v + 83) = mk) (hstamp : ρ.arr (e + 11) = tab u st) (ho : Out nO S' D' W ρ)
    (hS : (W ++ listOut x mk st (cellL q a)).length ≤ (σ.arr S').length)
    (hD : (W ++ listOut x mk st (cellL q a)).length ≤ (σ.arr D').length)
    (hw : W.length + u + CL.length + 1 < 2 ^ w) :
    WP w (listLoop v e nO S' D') (fun c ρ' => c ≤ 11 * (cellL q a).length + 3 ∧
      Out nO S' D' (W ++ listOut x mk st (cellL q a)) ρ' ∧
      Fr (SW v nO) (SB e S' D') σ ρ' ∧
      (∀ y, ¬ win v 100 106 y → y ≠ nO → ρ'.var y = ρ.var y) ∧
      (∀ A, A ≠ S' → A ≠ D' → ρ'.arr A = ρ.arr A)) ρ := by
  have hone : ρ.var (v + 40) = 1 := (hC.of_fr hL hf).one
  have hn : ∀ i, 40 ≤ i → i < 200 → v + i ≠ nO := fun i h1 h2 e =>
    hL.n (by rw [← e]; simp only [win]; omega)
  have hsl : (cellL q a).length ≤ u := by
    rw [length_cellL]
    exact (card_filter_le _ _).trans (by simp)
  have hS'e : S' ≠ e + 11 := fun h => by have := hL.s'; omega
  have hD'e : D' ≠ e + 11 := fun h => by have := hL.d'; omega
  refine forLoop_wp_const (cellL q a).length (fun k ρ' => Fr (SW v nO) (SB e S' D') σ ρ' ∧
      (∀ y, ¬ win v 100 106 y → y ≠ nO → ρ'.var y = ρ.var y) ∧
      (∀ A, A ≠ S' → A ≠ D' → ρ'.arr A = ρ.arr A) ∧
      Out nO S' D' (W ++ listOut x mk st ((cellL q a).take k)) ρ') 8
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns, writeP]; exact hn 100 (by omega) (by omega))
    (by simp [Stmt.Assigns, writeP]; exact hn 94 (by omega) (by omega))
    (by simp [Stmt.Assigns, writeP]; exact hn 40 (by omega) (by omega))
    hs hone (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro k ρ' y ⟨h1, h2, h3, h4⟩
    refine ⟨fr_setVar h1 (by simp only [win]; omega) _, fun z hz hz' => ?_, h3,
      h4.setVar (hn 100 (by omega) (by omega)) _⟩
    rw [HState.setVar_apply, ite_eq_right (by simp only [win] at hz; omega)]
    exact h2 z hz hz'
  · rintro k ρ' y ⟨h1, h2, h3, h4⟩
    refine ⟨fr_setVar h1 (by simp only [win]; omega) _, fun z hz hz' => ?_, h3,
      h4.setVar (hn 101 (by omega) (by omega)) _⟩
    rw [HState.setVar_apply, ite_eq_right (by simp only [win] at hz; omega)]
    exact h2 z hz hz'
  · exact ⟨hf, fun _ _ _ => rfl, fun _ _ _ => rfl, by simpa [listOut] using ho⟩
  · rintro k ρ' hk' ⟨h1, h2, h3, h4⟩ hi _ _
    have hC' := hC.of_fr hL h1
    have hs0' : ρ'.var (v + 98) = en a - (cellL q a).length := by
      rw [h2 _ (by simp only [win]; omega) (hn 98 (by omega) (by omega)), hs0]
    have hx' : ρ'.var (v + 85) = x := by
      rw [h2 _ (by simp only [win]; omega) (hn 85 (by omega) (by omega)), hx]
    have hm' : ρ'.var (v + 83) = mk := by
      rw [h2 _ (by simp only [win]; omega) (hn 83 (by omega) (by omega)), hm]
    have hst' : ρ'.arr (e + 11) = tab u st := by rw [h3 _ (Ne.symm hS'e) (Ne.symm hD'e), hstamp]
    have hcell := (hC.cell a ha).2 k hk'
    have hz : (cellL q a)[k] < u := by
      obtain ⟨y, -, hy⟩ := mem_cellL.1 (List.getElem_mem hk')
      rw [hy]
      exact y.2
    have hlo : (listOut x mk st ((cellL q a).take k)).length + 1 ≤
        (listOut x mk st (cellL q a)).length ∨ st (cellL q a)[k] = mk := by
      by_cases h : st (cellL q a)[k] = mk
      · exact Or.inr h
      · left
        have := length_listOut_take_le (x := x) (mk := mk) (st := st) (k := k + 1)
          (L := cellL q a)
        rw [listOut_take_succ hk', ite_eq_right h, List.length_append,
          List.length_singleton] at this
        exact this
    have hlw : (listOut x mk st ((cellL q a).take k)).length ≤ (cellL q a).length := by
      refine length_listOut_take_le.trans ?_
      simp only [listOut, List.length_map]
      exact List.length_filter_le _ _
    wp_simp [hi, hs0', hC'.cl, hcell.2, getD_eq hk', hst', length_tab, getD_tab _ hz, hm']
    refine ⟨by omega, hcell.1, hz, by split_ifs <;> omega, ?_⟩
    have hf4 : ∀ y₁ y₂ y₃ y₄, Fr (SW v nO) (SB e S' D') σ ((((ρ'.setVar (v + 102) y₁).setVar
        (v + 103) y₂).setVar (v + 104) y₃).setVar (v + 105) y₄) := fun y₁ y₂ y₃ y₄ =>
      fr_setVar (fr_setVar (fr_setVar (fr_setVar h1 (by simp only [win]; omega) _)
        (by simp only [win]; omega) _) (by simp only [win]; omega) _) (by simp only [win]; omega) _
    have ho4 : ∀ y₁ y₂ y₃ y₄, Out nO S' D' (W ++ listOut x mk st ((cellL q a).take k))
        ((((ρ'.setVar (v + 102) y₁).setVar (v + 103) y₂).setVar (v + 104) y₃).setVar
          (v + 105) y₄) := fun y₁ y₂ y₃ y₄ =>
      (((h4.setVar (hn 102 (by omega) (by omega)) _).setVar (hn 103 (by omega) (by omega)) _).setVar
        (hn 104 (by omega) (by omega)) _).setVar (hn 105 (by omega) (by omega)) _
    by_cases hzm : st (cellL q a)[k] = mk
    · simp only [hzm, ↓reduceIte, one_ne_zero]
      refine ⟨by omega, hf4 _ _ _ _, fun y hy hy' => ?_, h3, ?_⟩
      · simp only [win] at hy
        split_ifs <;> first | omega | exact h2 y (by simp only [win]; omega) hy'
      · rw [listOut_take_succ hk', ite_eq_left hzm, List.append_nil]
        exact ho4 _ _ _ _
    · simp only [hzm, ↓reduceIte]
      have hlo' := hlo.resolve_right hzm
      refine (writeP_wp (σ := σ) hL (hn 85 (by omega) (by omega)) (hn 103 (by omega) (by omega))
        (by simp [hC'.one]) (ho4 _ _ _ _) (hf4 _ _ _ _)
        (by simp only [List.length_append] at hS ⊢; omega)
        (by simp only [List.length_append] at hD ⊢; omega)
        (by simp only [List.length_append]; omega)).mono
        fun c' ρ'' ⟨hc', ho'', hf'', hv'', ha''⟩ => ⟨by omega, hf'', fun z hz' hz'' => ?_,
          fun A h1' h2' => ?_, ?_⟩
      · rw [hv'' z hz'']
        simp only [win] at hz'
        simp only [HState.setVar_apply]
        split_ifs <;> first | omega | exact h2 z (by simp only [win]; omega) hz''
      · rw [ha'' A h1' h2']
        simp only [HState.setVar_arr]
        exact h3 A h1' h2'
      · simp only [HState.setVar_apply, ↓reduceIte, Nat.reduceEqDiff, Nat.left_eq_add,
          OfNat.ofNat_ne_zero, hx'] at ho''
        rw [listOut_take_succ hk', ite_eq_right hzm, ← List.append_assoc]
        exact ho''
  · rintro c ρ' hc ⟨h1, h2, h3, h4⟩ _ _ _ _
    refine ⟨by omega, ?_, h1, h2, h3⟩
    rwa [List.take_length] at h4

end GraphLinear.BlocksMachine.BlockRun
