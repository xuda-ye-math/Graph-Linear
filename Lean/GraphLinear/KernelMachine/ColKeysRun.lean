import GraphLinear.KernelMachine.ColKeys

/-!
# The kernel procedure on the machine: the pass of the keys of the colours, run

The pass `keysP` writes the keys `key1`, `key2` of every vertex into the arrays `1106` and
`1107` (`keys_wp`), in at most `23 n + 18 A + 3` operations: a constant per vertex and `18` per
arc at a kernel vertex that is not a seed.
-/

namespace GraphLinear.KernelMachine.ColKeys

open Structured Machine ColIns ColKey

variable {w : ℕ}

/-- The kept ranks are ranks of arcs. -/
theorem lt_of_mem_tops {ko op len mr : ℕ → ℕ} {A B v : ℕ} (hkoA : ko (v + 1) ≤ A)
    (hopA : ∀ j < A, op j < A) (hmB : ∀ i < A, mr i < B) {x : ℕ}
    (hx : x ∈ tops ko op len mr v) : x < B := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (mem_top2 hx)
  have := List.mem_range'_1.1 (List.mem_filter.1 hj).1
  exact hmB _ (hopA j (by omega))

theorem getD_tops_lt {ko op len mr : ℕ → ℕ} {A B v : ℕ} (hB : 0 < B) (hkoA : ko (v + 1) ≤ A)
    (hopA : ∀ j < A, op j < A) (hmB : ∀ i < A, mr i < B) (i : ℕ) :
    (tops ko op len mr v).getD i 0 < B := by
  rcases Nat.lt_or_ge i (tops ko op len mr v).length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact lt_of_mem_tops hkoA hopA hmB (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]
    exact hB

/-- One more vertex of the pass of the keys. -/
theorem KeyAt.next {t a n A B : ℕ} {br ko op len mr sn : ℕ → ℕ} {k : ℕ} {ρ ρ' : HState}
    (h : KeyAt t a n A B br ko op len mr sn k ρ)
    (v0 : ρ'.var t = ρ.var t) (v4 : ρ'.var (t + 4) = ρ.var (t + 4))
    (v5 : ρ'.var (t + 1805) = ρ.var (t + 1805)) (v7 : ρ'.var (t + 1807) = ρ.var (t + 1807))
    (v29 : ρ'.var (t + 1829) = ρ.var (t + 1829))
    (a1 : ρ'.arr (a + 1001) = ρ.arr (a + 1001)) (a4 : ρ'.arr (a + 1004) = ρ.arr (a + 1004))
    (a7 : ρ'.arr (a + 1007) = ρ.arr (a + 1007)) (a13 : ρ'.arr (a + 1013) = ρ.arr (a + 1013))
    (a14 : ρ'.arr (a + 1014) = ρ.arr (a + 1014)) (a100 : ρ'.arr (a + 1100) = ρ.arr (a + 1100))
    (k1 : ρ'.arr (a + 1106) = tab n (Function.update
      (fun v => if v < k then key1 B br sn (tops ko op len mr) v else 0) k
      (key1 B br sn (tops ko op len mr) k)))
    (k2 : ρ'.arr (a + 1107) = tab n (Function.update
      (fun v => if v < k then key2 br sn (tops ko op len mr) v else 0) k
      (key2 br sn (tops ko op len mr) k))) :
    KeyAt t a n A B br ko op len mr sn (k + 1) ρ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -⟩ := h
  refine ⟨v0.trans h1, v4.trans h2, v5.trans h3, v7.trans h4, v29.trans h5, a1.trans h6,
    a4.trans h7, a7.trans h8, a13.trans h9, a14.trans h10, a100.trans h11, ?_, ?_⟩
  · rw [k1]
    refine tab_congr fun v _ => ?_
    by_cases hv : v = k
    · subst hv
      simp
    · rw [Function.update_of_ne hv]
      simp only [show v < k + 1 ↔ v < k by omega]
  · rw [k2]
    refine tab_congr fun v _ => ?_
    by_cases hv : v = k
    · subst hv
      simp
    · rw [Function.update_of_ne hv]
      simp only [show v < k + 1 ↔ v < k by omega]

theorem update_zero {f : ℕ → ℕ} {k : ℕ} (hk : f k = 0) (c : ℕ) (hc : c = 0) :
    Function.update f k c = f := by
  rw [hc, ← hk]
  exact Function.update_eq_self k f

/-- **The pass of the keys.** -/
theorem keys_wp {t a n A B : ℕ} {br ko op len mr sn : ℕ → ℕ} {ρ : HState}
    (h0 : KeyAt t a n A B br ko op len mr sn 0 ρ) (hko : Monotone ko) (hkoA : ko n ≤ A)
    (hopA : ∀ j < A, op j < A) (hmB : ∀ i < A, mr i < B) (hB : 0 < B)
    (hsnB : ∀ v < n, sn v ≤ B) (hw : 5 * B + n + A + 1 < 2 ^ w) :
    WP w (keysP t a) (fun c ρ' => c ≤ 23 * n + 18 * A + 3 ∧
      KeyAt t a n A B br ko op len mr sn n ρ') ρ := by
  refine forLoop_wp n (fun k ρ => KeyAt t a n A B br ko op len mr sn k ρ)
    (fun v => 20 + 18 * (ko (v + 1) - ko v))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns, keyBody, msgCase, innerP, innerBody, forLoop, insP])
    (by simp [Stmt.Assigns, keyBody, msgCase, innerP, innerBody, forLoop, insP])
    (by simp [Stmt.Assigns, keyBody, msgCase, innerP, innerBody, forLoop, insP])
    h0.var_n h0.var_one (by omega) (fun k ρ v h => h.setVar (Or.inl rfl) v)
    (fun k ρ v h => h.setVar (Or.inr rfl) v) h0 (fun k ρ hk hP hi _ _ => ?_)
    fun c ρ hc hP _ _ _ _ => ⟨?_, hP⟩
  swap
  · have e := sum_range_sub hko n
    have : ∑ k ∈ Finset.range n, (20 + 18 * (ko (k + 1) - ko k) + 3) =
        23 * n + 18 * ∑ k ∈ Finset.range n, (ko (k + 1) - ko k) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
      ring
    omega
  have hkk : ko (k + 1) ≤ A := (hko (show k + 1 ≤ n by omega)).trans hkoA
  have hkk' : ko k ≤ ko (k + 1) := hko (by omega)
  have ebr : (tab n br)[k]?.getD 0 = br k := getD_tab _ hk
  have esn : (tab n sn)[k]?.getD 0 = sn k := getD_tab _ hk
  have eko : (tab (n + 1) ko)[k]?.getD 0 = ko k := getD_tab _ (by omega)
  have eko' : (tab (n + 1) ko)[k + 1]?.getD 0 = ko (k + 1) := getD_tab _ (by omega)
  have hP' := hP
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hP'
  have hsk := hsnB k hk
  by_cases hbr : br k = 0
  · wp_simp [keyBody, hi, h6, ebr, hbr, h4, h12, length_tab, set_tab]
    and_intros
    all_goals try omega
    refine hP.next (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp [key1, hbr]) ?_
    simp only [HState.setArr_arr, HState.setVar_arr, show a + 1107 ≠ a + 1106 by omega,
      ↓reduceIte]
    rw [h13, update_zero (by simp) _ (by simp [key2, hbr])]
  by_cases hsn : sn k ≠ 0
  · wp_simp [keyBody, hi, h6, ebr, hbr, h9, esn, hsn, h2, h12, length_tab, set_tab]
    and_intros
    all_goals try omega
    refine hP.next (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp [key1, hbr, hsn]) ?_
    simp only [HState.setArr_arr, HState.setVar_arr, show a + 1107 ≠ a + 1106 by omega,
      ↓reduceIte]
    rw [h13, update_zero (by simp) _ (by simp [key2, hbr, hsn])]
  have hsn0 : sn k = 0 := not_not.1 hsn
  wp_simp [keyBody, msgCase, hi, h6, ebr, hbr, h9, esn, hsn0, h7, eko, eko', h2, length_tab]
  and_intros
  all_goals try omega
  set ρ1 := (((((((((ρ.setVar (t + 1816) (br k)).setVar (t + 1817) 0).setVar (t + 1815)
    (ko k)).setVar (t + 1825) (k + 1)).setVar (t + 1826) (ko (k + 1))).setVar (t + 1813)
    (ko (k + 1) - ko k)).setVar (t + 1821) 0).setVar (t + 1822) 0).setVar (t + 1823) 0)
    with hρ1
  refine (inner_wp (A := A) (lo := ko k) (cnt := ko (k + 1) - ko k) (op := op) (len := len)
    (mr := mr) (ρ := ρ1) (by simp [hρ1, h2]) (by simp [hρ1]) (by simp [hρ1])
    (by simp [hρ1, h5]) (by simp [hρ1, h8]) (by simp [hρ1, h10]) (by simp [hρ1, h11])
    ⟨by simp [hρ1], by simp [hρ1], by simp [hρ1]⟩ (by omega) hopA (by omega)
    (fun i hi => by have := hmB i hi; omega)).frame'.mono
    fun c ρ2 ⟨⟨hc, ⟨kc, kb1, kb2⟩⟩, hfr⟩ => ?_
  have hv : ∀ x, x < t + 1812 ∨ t + 1827 < x → ρ2.var x = ρ1.var x := fun x b1 =>
    hfr.var x fun h => by have := innerP_assigns h; omega
  have ha : ∀ B, ρ2.arr B = ρ1.arr B := fun B => hfr.arr B innerP_writes
  have e : pre op len mr (ko k) (ko (k + 1) - ko k) = arrG ko op len mr k := rfl
  rw [e] at kc kb1 kb2
  have hb1 := getD_tops_lt (len := len) hB hkk hopA hmB 0 (v := k)
  have hb2 := getD_tops_lt (len := len) hB hkk hopA hmB 1 (v := k)
  have hlen2 := length_top2_le (arrG ko op len mr k)
  have r1 : ρ2.var (t + 1805) = B := by rw [hv _ (by omega)]; simp [hρ1, h3]
  have r2 : ρ2.var (t + 1810) = k := by
    rw [hv _ (by omega)]; simp [hρ1, hi]
  have r3 : ρ2.var (t + 4) = 1 := by rw [hv _ (by omega)]; simp [hρ1, h2]
  have r4 : ρ2.arr (a + 1106) = ρ.arr (a + 1106) := by rw [ha]; simp [hρ1]
  have r5 : ρ2.arr (a + 1107) = ρ.arr (a + 1107) := by rw [ha]; simp [hρ1]
  have hm : ((top2 (arrG ko op len mr k)).length + 1) * B ≤ 3 * B :=
    Nat.mul_le_mul_right _ (by omega)
  unfold tops at hb1 hb2
  wp_simp [kc, kb1, kb2, r1, r2, r3, r4, r5, h12, h13, length_tab, set_tab]
  and_intros
  all_goals try omega
  refine hP.next (by simp [hv t (by omega), hρ1]) (by simp [hv (t + 4) (by omega), hρ1])
    (by simp [hv (t + 1805) (by omega), hρ1]) (by simp [hv (t + 1807) (by omega), hρ1])
    (by simp [hv (t + 1829) (by omega), hρ1]) (by simp [ha, hρ1]) (by simp [ha, hρ1])
    (by simp [ha, hρ1]) (by simp [ha, hρ1]) (by simp [ha, hρ1]) (by simp [ha, hρ1]) ?_
    (by simp [key2, hbr, hsn0, tops])
  simp [key1, hbr, hsn0, tops, Nat.add_comm 1]

end GraphLinear.KernelMachine.ColKeys
