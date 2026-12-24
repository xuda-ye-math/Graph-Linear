import GraphLinear.Dense.Contracts
import GraphLinear.Dense.RefineRank
import GraphLinear.Dense.RefineSort

/-!
# Refinement by a marked set on the word RAM

`refineStage t a v e s mk o` computes the refinement `refineBy X c A` of a colouring `c` below
`n` (array `s`) by a marked set `A` (indicator in the array `mk`) into the array `o`, reading
only the rows of the marked vertices (refinement lem::cost):

1. `sumPass`: the number `D = ∑_{x ∈ A} deg x` of incidences of the marked vertices;
2. five scoped arrays: the targets `e` and the colours `e + 1` of the incidences, the sorted
   colours `e + 7`, their offsets `e + 8` (`n + 1` cells) and the shortlex ranks `e + 9`;
3. `pairPass`: the incidences `(u, c x)` for the marked `x` and the entries `u` of their rows;
4. `groupStage`: the colours grouped by target, every group sorted;
5. `rankStage`: the shortlex ranks of the groups, the dense ranks of the pairs (old colour,
   shortlex rank), copied into `o`.

It costs at most `445 n + 219 D + 258 ≤ 600 (n + D + 1)` operations and
`3 D + 2 n + 1 + 16 (2 n + D + 1) ≤ 64 (n + D + 1)` cells (`refineStage_wp`).

The contract `RefineStageSpec` has the hypothesis `2 m < 2 ^ w` (`refineStage_spec`): the
entry `off x + j` of the row of a marked vertex `x` is addressed by a computed word, and the
other hypotheses do not bound the positions of the rows (the array of the entries need not be
live, so the capacity hypothesis does not count it). When that array is live the hypothesis
follows from the capacity (`two_mul_length_lt_of_live`).
-/

namespace GraphLinear.Dense

open Finset Input Structured Refine Routines RefineStage

/-- Refinement by a marked set (scratch variables `v + 20, …, v + 79`, scratch arrays
`e, …, e + 59`). -/
def refineStage (t a v e s mk o : ℕ) : Stmt :=
  .seq (sumPass t a v mk) <|
  .scope e (v + 20) <| .scope (e + 1) (v + 20) <| .scope (e + 7) (v + 20) <|
  .scope (e + 8) (v + 34) <| .scope (e + 9) t <|
  .seq (pairPass t a v e (e + 1) s mk) <| .seq (groupStage t v e) (rankStage t v e s o)

namespace RefineStage

variable {w n : ℕ}

theorem wp_scope_of {A x N : ℕ} {s : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (hA : A ∉ σ.live) (hx : σ.var x = N) (hcap : σ.used + N < 2 ^ w)
    (h : WP w s (fun k σ' => Q (k + N + 1) (σ'.free A)) (σ.alloc A N)) :
    WP w (.scope A x s) Q σ :=
  wp_scope.2 ⟨hA, by rw [hx]; exact hcap, by rw [hx]; exact h⟩

theorem ofFn_eq_tab_natFn (c : Fin n → ℕ) : List.ofFn c = tab n (natFn c) :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by
    simp only [List.getElem_ofFn, tab, List.getElem_map, List.getElem_range]
    rw [natFn_val c ⟨i, by simpa using h₁⟩]

theorem ofFn_eq_tab_indFn (A : Finset (Fin n)) :
    List.ofFn (fun x : Fin n => if x ∈ A then 1 else 0) = tab n (indFn A) :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by
    simp only [List.getElem_ofFn, tab, List.getElem_map, List.getElem_range]
    rw [indFn_val A ⟨i, by simpa using h₁⟩]

/-- The incidences of the marked vertices have targets and colours below `n`. -/
theorem tgt_clr_lt {R : ℕ → List ℕ} {mark col : ℕ → ℕ} (hR : ∀ x < n, ∀ u ∈ R x, u < n)
    (hcol : ∀ x < n, col x < n) {i : ℕ} (hi : i < (pairs R mark col n).length) :
    tgt (pairs R mark col n) i < n ∧ clr (pairs R mark col n) i < n := by
  have hm : (pairs R mark col n).getD i (0, 0) ∈ pairs R mark col n := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  unfold tgt clr
  generalize (pairs R mark col n).getD i (0, 0) = q at hm ⊢
  rw [pairs, List.mem_flatMap] at hm
  obtain ⟨x, hx, hb⟩ := hm
  have hx' := List.mem_range.1 hx
  unfold block at hb
  split_ifs at hb
  · simp at hb
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hb
    exact ⟨hR x hx' u hu, hcol x hx'⟩

/-- The entries of the family of the sorted incidences are colours, below `n`. -/
theorem lt_of_mem_fam {P : List (ℕ × ℕ)} (hP : ∀ i < P.length, clr P i < n) :
    ∀ l ∈ fam P n, ∀ x ∈ l, x < n := by
  intro l hl x hx
  simp only [fam, List.mem_map, List.mem_range] at hl
  obtain ⟨u, -, rfl⟩ := hl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have hi' := (List.mem_filter.1 hi).1
  rw [sortIdx, mem_csort, List.mem_range] at hi'
  exact hP i hi'.1

/-- The table of the ranks of the pairs (old colour, shortlex rank of the sorted incidences)
is the refinement by the marked set. -/
theorem tab_rank_eq_refineBy {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (c : Fin n → ℕ) (hc : ∀ x, c x < n) (A : Finset (Fin n)) :
    tab n (fun i => rankBy (fun x => toLex (natFn c x,
      lsRank (fam (pairs (rowsN es) (indFn A) (natFn c) n) n) x)) (List.range n) i) =
      List.ofFn (refineBy X c A) := by
  rw [fam_rowsN hes c hc A]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [tab, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact refineTab_eq hes c A ⟨i, by simpa using h₂⟩

end RefineStage

/-- **Refinement by a marked set** meets its contract: at most
`600 (n + ∑_{x ∈ A} deg x + 1)` operations. -/
theorem refineStage_spec : RefineStageSpec refineStage := by
  intro w t a v e s mk o n X es c A σ hes hc hR ht hs hmk ho hnd hB hea hl hcap hm
  set H := Incidence.half (Incidence.vals es) with hH
  set P := pairs (rowsN es) (indFn A) (natFn c) n with hP
  set Dm := ∑ x ∈ A, deg X x with hDm
  have hPD : P.length = Dm := length_pairs_rowsN hes c A
  have hmark : ∀ x < n, indFn A x ≤ 1 := fun x hx => by unfold indFn; split_ifs <;> omega
  have hsum : ∑ x ∈ Finset.range n, cnt H (indFn A) x = Dm := by
    rw [← length_pairs_eq_sum (col := natFn c) hmark le_rfl]; exact hPD
  have hdeg : ∀ x < n, Incidence.deg H x ≤ n := fun x hx => by
    have h := length_rowsN hes ⟨x, hx⟩
    rw [Incidence.deg]
    rw [h]
    exact (Finset.card_le_univ (nbrs X _)).trans_eq (Fintype.card_fin n)
  have hH2 : ∀ p ∈ H, p.1 < n := Incidence.fst_mem_half fun e he => by
    simp only [Incidence.vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  have hoffn : Incidence.off H n = 2 * es.length := by
    rw [Incidence.off_eq_length hH2, Incidence.length_half]; simp [Incidence.vals]
  have hPb : ∀ i < P.length, tgt P i < n ∧ clr P i < n := fun i hi =>
    tgt_clr_lt (fun x hx u hu => lt_of_mem_rowsN hes hx hu)
      (fun x hx => by rw [natFn_val c ⟨x, hx⟩]; exact hc _) hi
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hB
  obtain ⟨⟨sa, se⟩, ⟨ma, me⟩, ⟨oa, oe⟩⟩ := hB
  have hso : s ≠ o := fun h => by simp [h] at hnd
  have l₀ : ∀ i < 60, e + i ∉ σ.live := hl
  -- the number of incidences
  rw [refineStage, wp_seq]
  refine (sumPass_wp (H := H) (mark := indFn A) ht hR.var_n hR.var_one hR.offs
    (by rw [hmk, ofFn_eq_tab_indFn]) hdeg hmark (by rw [hsum]; omega)).mono
    fun c₁ σ₁ ⟨hc₁, h20, h34, K₁, hL₁, hU₁⟩ => ?_
  rw [hsum] at h20
  have v₁ : ∀ x, x < v + 20 ∨ v + 35 ≤ x → σ₁.var x = σ.var x := fun x hx =>
    K₁.var x (by simp only [win]; omega)
  have l₁ : ∀ i < 60, e + i ∉ σ₁.live := by rw [hL₁]; exact l₀
  have l₁0 : e ∉ σ₁.live := by simpa using l₁ 0 (by omega)
  -- the five arrays
  refine wp_scope_of l₁0 h20 (by rw [hU₁]; omega) ?_
  refine wp_scope_of (A := e + 1) (by simp [l₁ 1 (by omega)]) (by simpa using h20)
    (by rw [HState.used_alloc _ l₁0, hU₁]; omega) ?_
  refine wp_scope_of (A := e + 7) (by simp [l₁ 7 (by omega)]) (by simpa using h20)
    (by rw [HState.used_alloc _ (by simp [l₁ 1 (by omega)]), HState.used_alloc _ l₁0, hU₁]
        omega) ?_
  refine wp_scope_of (A := e + 8) (N := n + 1) (by simp [l₁ 8 (by omega)])
    (by simpa using h34)
    (by rw [HState.used_alloc _ (by simp [l₁ 7 (by omega)]),
          HState.used_alloc _ (by simp [l₁ 1 (by omega)]), HState.used_alloc _ l₁0, hU₁]
        omega) ?_
  refine wp_scope_of (A := e + 9) (N := n) (by simp [l₁ 9 (by omega)])
    (by simp [v₁ t (by omega), hR.var_n])
    (by rw [HState.used_alloc _ (by simp [l₁ 8 (by omega)]),
          HState.used_alloc _ (by simp [l₁ 7 (by omega)]),
          HState.used_alloc _ (by simp [l₁ 1 (by omega)]), HState.used_alloc _ l₁0, hU₁]
        omega) ?_
  set σ₂ := ((((σ₁.alloc e Dm).alloc (e + 1) Dm).alloc (e + 7) Dm).alloc (e + 8) (n + 1)).alloc
    (e + 9) n with hσ₂
  have var₂ : ∀ x, x < v + 20 ∨ v + 35 ≤ x → σ₂.var x = σ.var x := fun x hx => by
    simp only [hσ₂, HState.alloc_var]; exact v₁ x hx
  have arr₂ : ∀ B, B < e ∨ e + 60 ≤ B → σ₂.arr B = σ.arr B := fun B hB => by
    simp only [hσ₂, HState.alloc_arr]
    split_ifs <;> first | omega | exact K₁.arr B id
  have live₂ : σ₂.live = [e + 9, e + 8, e + 7, e + 1, e] ++ σ.live := by
    simp [hσ₂, hL₁]
  have used₂ : σ₂.used = σ.used + 3 * Dm + 2 * n + 1 := by
    rw [hσ₂, HState.used_alloc _ (by simp [l₁ 9 (by omega)]),
      HState.used_alloc _ (by simp [l₁ 8 (by omega)]),
      HState.used_alloc _ (by simp [l₁ 7 (by omega)]),
      HState.used_alloc _ (by simp [l₁ 1 (by omega)]), HState.used_alloc _ l₁0, hU₁]
    ring
  have hn₂ : σ₂.var t = n := by rw [var₂ t (by omega), hR.var_n]
  have h1₂ : σ₂.var (t + 4) = 1 := by rw [var₂ _ (by omega), hR.var_one]
  -- the incidences of the marked vertices
  rw [wp_seq]
  refine (pairPass_wp (TGT := e) (COL := e + 1) (H := H) (mark := indFn A) (col := natFn c)
    (D := Dm) ht hn₂ h1₂ (by rw [arr₂ _ (by omega)]; exact hR.offs)
    (by rw [arr₂ _ (by omega)]; exact hR.placed.2.2)
    (by rw [arr₂ _ (by omega), hmk, ofFn_eq_tab_indFn])
    (by rw [arr₂ _ (by omega), hs, ofFn_eq_tab_natFn]) hdeg hmark hPD
    (by simp [hσ₂, replicate_eq_tab]) (by simp [hσ₂, replicate_eq_tab])
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      omega)
    (by omega) (by omega) (by rw [hoffn]; exact hm)).mono
    fun c₂ σ₃ ⟨hc₂, hT₃, hC₃, K₃, hL₃, hU₃⟩ => ?_
  have var₃ : ∀ x, x < v + 21 ∨ v + 35 ≤ x → σ₃.var x = σ₂.var x := fun x hx =>
    K₃.var x (by simp only [win]; omega)
  have arr₃ : ∀ B, B ≠ e → B ≠ e + 1 → σ₃.arr B = σ₂.arr B := fun B h₁ h₂ =>
    K₃.arr B (by omega)
  -- grouping by target
  rw [wp_seq]
  refine (groupStage_wp (P := P) ht (by rw [var₃ _ (by omega), hn₂])
    (by rw [var₃ _ (by omega), h1₂]) (by rw [var₃ _ (by omega)]; simpa [hσ₂, hPD] using h20)
    hPb (by rw [hT₃, hPD]) (by rw [hC₃, hPD])
    (by rw [arr₃ _ (by omega) (by omega)]; simp [hσ₂, hPD])
    (by rw [arr₃ _ (by omega) (by omega)]; simp [hσ₂, replicate_eq_tab])
    (fun i h₁ h₂ => by rw [hL₃, live₂]; simp; refine ⟨by omega, by omega, by omega, by omega,
      by omega, l₀ i (by omega)⟩)
    (by rw [hU₃, used₂, hPD]; omega)).mono
    fun c₃ σ₄ ⟨hc₃, hE₄, hO₄, K₄, hL₄, hU₄⟩ => ?_
  have var₄ : ∀ x, x < v + 21 ∨ v + 69 ≤ x → σ₄.var x = σ₂.var x := fun x hx => by
    rw [K₄.var x (by simp only [win]; omega), var₃ x (by omega)]
  have arr₄ : ∀ B, B < e ∨ e + 8 < B → σ₄.arr B = σ₂.arr B := fun B hB => by
    rw [K₄.arr B (by omega), arr₃ B (by omega) (by omega)]
  have hfl : (fam P n).flatten.length = Dm := by
    rw [← map_clr_srt, List.length_map, length_srt hPb, hPD]
  -- the ranks
  refine (rankStage_wp (ls := fam P n) (col := natFn c) ht (by rw [var₄ _ (by omega), hn₂])
    (by rw [var₄ _ (by omega), h1₂])
    (by rw [K₄.var _ (by simp only [win]; omega), K₃.var _ (by simp only [win]; omega), hfl]
        simpa [hσ₂] using h20)
    (length_fam P n) (lt_of_mem_fam fun i hi => (hPb i hi).2)
    (fun i hi => by rw [natFn_val c ⟨i, hi⟩]; exact hc _) hE₄ hO₄
    (by rw [arr₄ _ (by omega)]; simp [hσ₂])
    (by rw [arr₄ _ (by omega), arr₂ _ (by omega), hs, ofFn_eq_tab_natFn])
    (by rw [arr₄ _ (by omega), arr₂ _ (by omega), ho]) se oe hso
    (fun i h₁ h₂ => by rw [hL₄, hL₃, live₂]; simp; refine ⟨by omega, by omega, by omega,
      by omega, by omega, l₀ i (by omega)⟩)
    (by rw [hU₄, hU₃, used₂, hfl]; omega)).mono
    fun c₄ σ₅ ⟨hc₄, ho₅, K₅, hL₅, hU₅⟩ => ?_
  set ρ := ((((σ₅.free (e + 9)).free (e + 8)).free (e + 7)).free (e + 1)).free e with hρ
  have K₂ : Keeps (win v 20 80) (fun B => B = o ∨ e ≤ B ∧ B < e + 60) σ σ₂ :=
    (((((K₁.mono (V' := win v 20 80) (A' := fun B => B = o ∨ e ≤ B ∧ B < e + 60)
      (fun x h => by simp only [win] at h ⊢; omega) fun B h => h.elim).alloc
      (Or.inr ⟨le_rfl, by omega⟩) Dm).alloc (Or.inr ⟨by omega, by omega⟩) Dm).alloc
      (Or.inr ⟨by omega, by omega⟩) Dm).alloc (Or.inr ⟨by omega, by omega⟩) (n + 1)).alloc
      (Or.inr ⟨by omega, by omega⟩) n
  have K₅' : Keeps (win v 20 80) (fun B => B = o ∨ e ≤ B ∧ B < e + 60) σ σ₅ :=
    ((K₂.trans (K₃.mono (fun x h => by simp only [win] at h ⊢; omega)
      fun B h => Or.inr (by omega))).trans
      (K₄.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => Or.inr (by omega))).trans
      (K₅.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
        · exact Or.inr (by omega))
  have K : Keeps (win v 20 80) (fun B => B = o ∨ e ≤ B ∧ B < e + 60) σ ρ :=
    ((((K₅'.free (Or.inr ⟨by omega, by omega⟩)).free (Or.inr ⟨by omega, by omega⟩)).free
      (Or.inr ⟨by omega, by omega⟩)).free (Or.inr ⟨by omega, by omega⟩)).free
      (Or.inr ⟨le_rfl, by omega⟩)
  have hLρ : ρ.live = σ.live := by simp [hρ, hL₅, hL₄, hL₃, live₂]
  have hoρ : ρ.arr o = List.ofFn (refineBy X c A) := by
    have : ρ.arr o = σ₅.arr o := by
      simp only [hρ, HState.free_arr]
      split_ifs <;> first | omega | rfl
    rw [this, ho₅, ← tab_rank_eq_refineBy hes c hc A]
  refine ⟨by rw [hfl] at hc₄; omega, hoρ, K.inp, K.ext (by simpa using hLρ) ?_⟩
  simp only [HState.used, hLρ, Nat.add_zero]
  refine usedOf_congr fun B hB => ?_
  by_cases hBo : B = o
  · subst hBo; rw [hoρ, List.length_ofFn, ho]
  have hB' : B < e ∨ e + 60 ≤ B := by
    by_contra h
    exact l₀ (B - e) (by omega) (by rwa [show e + (B - e) = B by omega])
  rw [K.arr B (by omega)]

/-- The hypothesis `2 m < 2 ^ w` of `RefineStageSpec` holds as soon as the array of the entries
of the incidence lists is live and some number of further cells fits. -/
theorem two_mul_length_lt_of_live {w t a n M : ℕ} {es : List (Fin n × Fin n)} {σ : HState}
    (hR : Pilot.HasRows t a n (Incidence.vals es) σ) (h : a + 2 ∈ σ.live)
    (hcap : σ.used + M < 2 ^ w) : 2 * es.length < 2 ^ w := by
  have hlen : (σ.arr (a + 2)).length = 2 * es.length := by
    rw [hR.placed.2.1, Incidence.length_half]; simp [Incidence.vals]
  have hle : (σ.arr (a + 2)).length ≤ σ.used :=
    List.le_sum_of_mem (List.mem_map.2 ⟨a + 2, h, rfl⟩)
  omega
