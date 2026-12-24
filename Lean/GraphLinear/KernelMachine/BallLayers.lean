import GraphLinear.KernelMachine.BallSearch

/-!
# The kernel procedure on the machine: the layers of the search of a ball

The processing of a whole layer of the search (`layerStep_wp`): its arcs are taken from the
queue one by one (`arcStep_wp`), their heads are stamped, and the next layer is put into the
queue; the flag `ok` stays the bit of the absence of repetitions among the stamped vertices
(`okOf`). The last layer is only compared with the stamps (`finLoop_wp`).
-/

namespace GraphLinear.KernelMachine

open Machine Structured Routines

namespace BallSearch

variable {w : ℕ}

/-- The bit of the absence of repetitions. -/
def okOf (S : List ℕ) : ℕ := if S.Nodup then 1 else 0

theorem okOf_append (S : List ℕ) (h : ℕ) :
    okOf S - (if h ∈ S then 1 else 0) = okOf (S ++ [h]) := by
  unfold okOf
  by_cases hS : S.Nodup <;> by_cases hh : h ∈ S <;> simp [hS, hh, List.nodup_append]

/-- The arcs of the next layer: the arcs at the heads of the arcs of a layer other than their
opposite arcs. -/
def next (koff hd op : ℕ → ℕ) (L : List ℕ) : List ℕ :=
  L.flatMap fun j => (outOf koff (hd j)).filter (· ≠ op j)

/-- The processing of a layer: as many rounds of `arcStep` as the queue has arcs. -/
def layerStep (t a : ℕ) : Stmt :=
  .seq (.alu .sub (t + 1322) (t + 1309) (t + 1308)) <|
    forLoop (t + 1323) (t + 1322) (t + 1324) (t + 4) (arcStep t a)

theorem layerStep_wp {t a n A s Δ : ℕ} {koff hd op M0 : ℕ → ℕ} {S D L : List ℕ} {ρ : HState}
    (hq : QueueAt (a + 1101) (t + 1308) (t + 1309) n D L ρ)
    (h1 : ρ.var (t + 4) = 1) (hs : ρ.var (t + 1306) = s) (hok : ρ.var (t + 1307) = okOf S)
    (hK : ρ.arr (a + 1004) = tab (n + 1) koff) (hH : ρ.arr (a + 1006) = tab A hd)
    (hO : ρ.arr (a + 1007) = tab A op) (hM : ρ.arr (a + 1100) = marks n s M0 S)
    (hL : ∀ j ∈ L, j < A ∧ hd j < n) (hko : ∀ v < n, koff v ≤ koff (v + 1) ∧ koff (v + 1) ≤ A)
    (hdeg : ∀ v < n, (outOf koff v).length ≤ Δ) (hM0 : ∀ v < n, M0 v < s)
    (hcap : D.length + L.length + (next koff hd op L).length ≤ n)
    (hw : A + n + 1 < 2 ^ w) (hws : s < 2 ^ w) :
    WP w (layerStep t a) (fun c τ => c ≤ L.length * (18 + 8 * Δ) + 4 ∧
      QueueAt (a + 1101) (t + 1308) (t + 1309) n (D ++ L) (next koff hd op L) τ ∧
      τ.arr (a + 1100) = marks n s M0 (S ++ L.map hd) ∧
      τ.var (t + 1307) = okOf (S ++ L.map hd) ∧
      Keeps (win t 1307 1334) (fun B => B = a + 1100 ∨ B = a + 1101) ρ τ) ρ := by
  have hql := hq.length_le
  rw [layerStep, wp_seq, wp_alu]
  simp only [AluOp.eval, hq.var_tl, hq.var_hd, Nat.add_sub_cancel_left]
  refine ⟨by omega, ?_⟩
  set ρ₀ := ρ.setVar (t + 1322) L.length with hρ₀
  have hW : ∀ i, 1307 ≤ i ∧ i < 1334 → win t 1307 1334 (t + i) :=
    fun i h => ⟨Nat.add_le_add_left h.1 t, Nat.add_lt_add_left h.2 t⟩
  refine (forLoop_wp_const L.length (fun r ρ' =>
      QueueAt (a + 1101) (t + 1308) (t + 1309) n (D ++ L.take r)
        (L.drop r ++ next koff hd op (L.take r)) ρ' ∧
      ρ'.arr (a + 1100) = marks n s M0 (S ++ (L.take r).map hd) ∧
      ρ'.var (t + 1307) = okOf (S ++ (L.take r).map hd) ∧
      Keeps (win t 1307 1334) (fun B => B = a + 1100 ∨ B = a + 1101) ρ ρ') (15 + 8 * Δ)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [arcStep, expLoop, forLoop, expRound, enq, deq, Stmt.Assigns])
    (by simp [arcStep, expLoop, forLoop, expRound, enq, deq, Stmt.Assigns])
    (by simp [arcStep, expLoop, forLoop, expRound, enq, deq, Stmt.Assigns])
    (by rw [hρ₀, HState.setVar_apply]; simp)
    (by rw [hρ₀, HState.setVar_apply]; simp [h1]) (by omega)
    (fun r ρ' v ⟨h1, h2, h3, h4⟩ => ⟨h1.setVar (by omega) (by omega) v, by simpa using h2,
      by simpa using h3, h4.setVar (hW 1323 (by decide)) v⟩)
    (fun r ρ' v ⟨h1, h2, h3, h4⟩ => ⟨h1.setVar (by omega) (by omega) v, by simpa using h2,
      by simpa using h3, h4.setVar (hW 1324 (by decide)) v⟩)
    ⟨by simpa [hρ₀, next] using hq.setVar (y := t + 1322) (by omega) (by omega) L.length,
      by simp [hρ₀, hM], by simp [hρ₀, hok],
      (Keeps.refl ρ).setVar (hW 1322 (by decide)) _⟩
    (fun r ρ' hr ⟨hq', hM', hok', K'⟩ _ _ h1' => ?_)
    (fun c ρ' hc ⟨hq', hM', hok', K'⟩ _ _ _ _ => ⟨by
      rw [show 15 + 8 * Δ + 3 = 18 + 8 * Δ by ring] at hc
      omega, by simpa using hq', by simpa using hM', by simpa using hok', K'⟩))
  have htake := List.take_succ_eq_append_getElem hr
  have hjL : L[r] ∈ L := List.getElem_mem hr
  obtain ⟨hjA, hjn⟩ := hL _ hjL
  rw [List.drop_eq_getElem_cons hr, List.cons_append] at hq'
  have hnext : ∀ k, (next koff hd op (L.take k)).length ≤ (next koff hd op L).length := by
    intro k
    have : next koff hd op L = next koff hd op (L.take k) ++ next koff hd op (L.drop k) := by
      rw [next, next, next, ← List.flatMap_append, List.take_append_drop]
    rw [this, List.length_append]
    omega
  have hnext' : next koff hd op (L.take (r + 1)) = next koff hd op (L.take r) ++
      (outOf koff (hd L[r])).filter (· ≠ op L[r]) := by
    rw [htake, next, List.flatMap_append, List.flatMap_singleton]
    rfl
  have hc1 := hnext (r + 1)
  rw [hnext', List.length_append] at hc1
  have hdl : (L.drop (r + 1)).length = L.length - (r + 1) := List.length_drop
  have hb : okOf (S ++ (L.take r).map hd) ≤ 1 := by unfold okOf; split_ifs <;> omega
  refine (arcStep_wp (koff := koff) (hd := hd) (op := op) hq' h1'
    (by rw [K'.var _ (by simp [win])]; exact hs) hok'
    (by rw [K'.arr _ (by simp)]; exact hK) (by rw [K'.arr _ (by simp)]; exact hH)
    (by rw [K'.arr _ (by simp)]; exact hO) hM' hjA hjn (hko _ hjn).1 (hM0 _ hjn)
    (by simp only [List.length_append, List.length_take, hdl]
        have : min r L.length = r := by omega
        omega)
    (by have := (hko _ hjn).2; omega) hws (by omega)).mono
    fun c τ ⟨hc, hqτ, hMτ, hokτ, Kτ⟩ => ⟨?_, ?_, ?_, ?_, K'.trans Kτ⟩
  · have := hdeg _ hjn
    omega
  · rw [hnext', htake]
    simpa only [List.append_assoc] using hqτ
  · rw [hMτ, htake, List.map_append, List.map_singleton, List.append_assoc]
  · rw [hokτ, okOf_append, htake, List.map_append, List.map_singleton, List.append_assoc]

/-! ### The last layer -/

/-- The bit of the test of the last layer: the stamped vertices `S` are distinct and no arc of
`L` ends at one of them. -/
def finOf (hd : ℕ → ℕ) (S L : List ℕ) : ℕ := if S.Nodup ∧ ∀ j ∈ L, hd j ∉ S then 1 else 0

theorem finOf_nil (hd : ℕ → ℕ) (S : List ℕ) : finOf hd S [] = okOf S := by
  simp [finOf, okOf]

theorem finOf_concat (hd : ℕ → ℕ) (S L : List ℕ) (j : ℕ) :
    finOf hd S L - (if hd j ∈ S then 1 else 0) = finOf hd S (L ++ [j]) := by
  have e : (∀ i ∈ L ++ [j], hd i ∉ S) ↔ (∀ i ∈ L, hd i ∉ S) ∧ hd j ∉ S := by
    simp [or_imp, forall_and]
  unfold finOf
  simp only [e]
  split_ifs <;> first | omega | (exfalso; tauto)

/-- The comparison of the head of one arc of the last layer with the stamps. -/
def finStep (t a : ℕ) : Stmt :=
  .seq (deq (a + 1101) (t + 1308) (t + 4) (t + 1325)) <|
  .seq (.load (t + 1326) (a + 1006) (t + 1325)) <|
  .seq (.load (t + 1327) (a + 1100) (t + 1326)) <|
  .seq (.alu .eq (t + 1328) (t + 1327) (t + 1306)) <|
  .alu .sub (t + 1307) (t + 1307) (t + 1328)

/-- The test of the last layer: as many rounds of `finStep` as the queue has arcs. -/
def finLoop (t a : ℕ) : Stmt :=
  .seq (.alu .sub (t + 1322) (t + 1309) (t + 1308)) <|
    forLoop (t + 1323) (t + 1322) (t + 1324) (t + 4) (finStep t a)

theorem finLoop_wp {t a n A s : ℕ} {hd M0 : ℕ → ℕ} {S D L : List ℕ} {ρ : HState}
    (hq : QueueAt (a + 1101) (t + 1308) (t + 1309) n D L ρ)
    (h1 : ρ.var (t + 4) = 1) (hs : ρ.var (t + 1306) = s) (hok : ρ.var (t + 1307) = okOf S)
    (hH : ρ.arr (a + 1006) = tab A hd) (hM : ρ.arr (a + 1100) = marks n s M0 S)
    (hL : ∀ j ∈ L, j < A ∧ hd j < n) (hM0 : ∀ v < n, M0 v < s) (hw : n + 1 < 2 ^ w) :
    WP w (finLoop t a) (fun c τ => c ≤ L.length * 9 + 4 ∧
      τ.var (t + 1307) = finOf hd S L ∧
      Keeps (win t 1307 1334) (fun _ => False) ρ τ) ρ := by
  have hql := hq.length_le
  rw [finLoop, wp_seq, wp_alu]
  simp only [AluOp.eval, hq.var_tl, hq.var_hd, Nat.add_sub_cancel_left]
  refine ⟨by omega, ?_⟩
  set ρ₀ := ρ.setVar (t + 1322) L.length with hρ₀
  have hW : ∀ i, 1307 ≤ i ∧ i < 1334 → win t 1307 1334 (t + i) :=
    fun i h => ⟨Nat.add_le_add_left h.1 t, Nat.add_lt_add_left h.2 t⟩
  refine forLoop_wp_const L.length (fun r ρ' =>
      QueueAt (a + 1101) (t + 1308) (t + 1309) n (D ++ L.take r) (L.drop r) ρ' ∧
      ρ'.var (t + 1307) = finOf hd S (L.take r) ∧
      Keeps (win t 1307 1334) (fun _ => False) ρ ρ') 6
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [finStep, deq, Stmt.Assigns]) (by simp [finStep, deq, Stmt.Assigns])
    (by simp [finStep, deq, Stmt.Assigns])
    (by rw [hρ₀, HState.setVar_apply]; simp)
    (by rw [hρ₀, HState.setVar_apply]; simp [h1]) (by omega)
    (fun r ρ' v ⟨h1, h2, h4⟩ => ⟨h1.setVar (by omega) (by omega) v, by simpa using h2,
      h4.setVar (hW 1323 (by decide)) v⟩)
    (fun r ρ' v ⟨h1, h2, h4⟩ => ⟨h1.setVar (by omega) (by omega) v, by simpa using h2,
      h4.setVar (hW 1324 (by decide)) v⟩)
    ⟨by simpa [hρ₀] using hq.setVar (y := t + 1322) (by omega) (by omega) L.length,
      by simp [hρ₀, hok, finOf_nil], (Keeps.refl ρ).setVar (hW 1322 (by decide)) _⟩
    (fun r ρ' hr ⟨hq', hok', K'⟩ _ _ h1' => ?_)
    (fun c ρ' hc ⟨_, hok', K'⟩ _ _ _ _ => ⟨by omega, by simpa using hok', K'⟩)
  have htake := List.take_succ_eq_append_getElem hr
  obtain ⟨hjA, hjn⟩ := hL _ (List.getElem_mem hr)
  rw [List.drop_eq_getElem_cons hr] at hq'
  have hql' := hq'.length_le
  simp only [List.length_cons] at hql'
  have hb : finOf hd S (L.take r) ≤ 1 := by unfold finOf; split_ifs <;> omega
  have hH' : ρ'.arr (a + 1006) = tab A hd := (K'.arr _ (by simp)).trans hH
  have hM' : ρ'.arr (a + 1100) = marks n s M0 S := (K'.arr _ (by simp)).trans hM
  have hs' : ρ'.var (t + 1306) = s := (K'.var _ (by simp [win])).trans hs
  have hm : (if hd L[r] ∈ S then s else M0 (hd L[r])) = s ↔ hd L[r] ∈ S := by
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false]
      have := hM0 _ hjn
      omega
  simp only [finStep, wp_seq]
  refine wp_deq hq' (by omega) (by omega) h1' (by omega) ?_
  wp_simp [hH', getD_tab hd hjA, hM', getD_marks hjn, hm, hok', hs']
  refine ⟨by simp; omega, by simp; omega, by split_ifs <;> omega, by omega, le_rfl, ?_, ?_, ?_⟩
  · rw [htake, ← List.append_assoc]
    exact ((hq'.setVar (y := t + 1325) (by omega) (by omega) L[r]).deq (by omega)).of_eq
      (by simp) (by simp) (by simp)
  · rw [htake, finOf_concat]
  · exact K'.trans (((((((Keeps.refl _).setVar (hW 1325 (by decide)) _).setVar
      (hW 1308 (by decide)) _).setVar (hW 1326 (by decide)) _).setVar
      (hW 1327 (by decide)) _).setVar (hW 1328 (by decide)) _).setVar (hW 1307 (by decide)) _)

end BallSearch

end GraphLinear.KernelMachine
