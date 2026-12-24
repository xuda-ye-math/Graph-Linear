import GraphLinear.Dense.CompCopy
import GraphLinear.Dense.CompFill
import GraphLinear.Dense.Invariants
import GraphLinear.Routines.DenseRank2
import GraphLinear.Routines.ListRank
import GraphLinear.Routines.SortWithin

/-!
# The global colours of the residual completion on the word RAM

`colStage a v d` computes the global colours `Residual.sigRank X I` of the remaining vertices
into the array `d + 10` (records prop::residual, step 1): the positions of the names
(`posFill`), the remaining vertices `K` in increasing order (`kBuild`), the unsorted lists of
the positions of the named neighbours (`famFill`), sorted list by list (`sortWithinBody`), their
shortlex ranks (`listRankBody`), the colours of `K` (`gatherCols`), the dense ranks of the pairs
(colour, list rank) (`denseRank2Prog`) and their copy to `d + 10[K[i]]` (`storeRanks`).
`colStage_wp`: at most `290 n + 460 m + 300` operations; it changes the variables
`v + 23, …, v + 119`, the array `d + 10` and scratch arrays `d + 20, …, d + 99`, which it frees.
-/

namespace GraphLinear.Dense.Comp

open Finset Machine Input Structured Routines
open scoped Classical

variable {w : ℕ}

/-- The shortlex ranks of the sorted lists into `d + 25`, then the ranks of the pairs. -/
def colRank (v d : ℕ) : Stmt :=
  .scope (d + 25) (v + 26) <|
  .seq (listRankBody (v + 80) (v + 26) (v + 28) (v + 6) (d + 22) (d + 24) (d + 40) (d + 25)) <|
  colTail v d

/-- Every list sorted into `d + 24`, then the ranks. -/
def colSort (v d : ℕ) : Stmt :=
  .scope (d + 24) (v + 28) <|
  .seq (sortWithinBody (v + 60) (v + 26) (v + 28) (v + 6) (d + 22) (d + 23) (d + 30) (d + 24)) <|
  colRank v d

/-- The unsorted family of the positions of the named neighbours, then the rest. -/
def colFam (a v d : ℕ) : Stmt :=
  .scope (d + 22) (v + 27) <| .scope (d + 23) (v + 20) <| .seq (famFill a v d) (colSort v d)

/-- The global colours of the remaining vertices into `d + 10`. The variables `v + 20`,
`v + 21`, `v + 22` hold `0`, `1` and `n`. -/
def colStage (a v d : ℕ) : Stmt :=
  .scope (d + 20) (v + 22) <| .seq (posFill v d) <|
  .scope (d + 21) (v + 20) <| .seq (kBuild v d) <|
  .seq (.alu .add (v + 27) (v + 26) (v + 21)) (colFam a v d)

/-! ### Facts about the family -/

theorem offs_map_msetSort (ls : List (List ℕ)) (i : ℕ) :
    offs (ls.map Lists.msetSort) i = offs ls i := by
  have h : (ls.map Lists.msetSort).map List.length = ls.map List.length := by
    rw [List.map_map]
    exact List.map_congr_left fun l _ => (Lists.msetSort_perm l).length_eq
  rw [offs, offs, h]

theorem length_flatten_map_msetSort (ls : List (List ℕ)) :
    (ls.map Lists.msetSort).flatten.length = ls.flatten.length := by
  rw [← offs_length, ← offs_length, offs_map_msetSort, List.length_map]

theorem lsRank_lt {ls : List (List ℕ)} {i : ℕ} (hi : i < ls.length) : lsRank ls i < ls.length := by
  have h := rankBy_lt_length (key := fun j => Lists.shortlexKey (ls.getD j []))
    (List.mem_range.2 hi)
  simpa [lsRank] using h

variable {n : ℕ}

/-- The ranks of the pairs (colour, list rank) are the global colours. -/
theorem rankBy_eq_sigRank {X : Graph n} {I : Residual.Input n} {col : ℕ → ℕ}
    (hcol : ∀ i (hi : i < (restList I).length), col i = I.col (restList I)[i]) {i : ℕ}
    (hi : i < (restList I).length) :
    rankBy (fun x => toLex (col x, lsRank ((restList I).map (Residual.namedPositions X I)) x))
      (List.range (restList I).length) i = Residual.sigRank X I (restList I)[i] := by
  rw [← sigRank_eq X I (restList I) toFinset_restList i hi, sigTab, List.length_map]
  refine rankBy_congr_on (fun j hj => ?_) (List.mem_range.2 hi)
  have hj' := List.mem_range.1 hj
  rw [hcol j hj', List.getElem?_eq_getElem hj']
  rfl

/-- **Sorting, list ranks and ranks of pairs.** From the unsorted family `fam0` in the arrays
`d + 22` (offsets) and `d + 23` (concatenation), the array `d + 10` receives at `K[i]` the rank
of the pair (colour of `K[i]`, shortlex rank of the sorted list `i`). -/
theorem colSort_wp {v d n M : ℕ} {K : List ℕ} {fam0 : List (List ℕ)} {ρ : HState}
    (hlen : fam0.length = K.length) (hM : ∀ l ∈ fam0, ∀ x ∈ l, x < M)
    (h22 : ρ.arr (d + 22) = tab (fam0.length + 1) (offs fam0))
    (h23 : ρ.arr (d + 23) = fam0.flatten) (h28 : ρ.var (v + 28) = fam0.flatten.length)
    (h26 : ρ.var (v + 26) = K.length) (h6 : ρ.var (v + 6) = M) (h22v : ρ.var (v + 22) = n)
    (h1 : ρ.var (v + 21) = 1) (h21 : ρ.arr (d + 21) = K) (hnd : K.Nodup)
    (hKd : ∀ x ∈ K, x < (ρ.arr d).length)
    (hcol : ∀ i < K.length, (ρ.arr d)[K.getD i 0]?.getD 0 < n)
    (h10 : ∀ x ∈ K, x < (ρ.arr (d + 10)).length)
    (hl : ∀ B, d + 24 ≤ B → B < d + 100 → B ∉ ρ.live)
    (hcap : ρ.used + 20 * (K.length + fam0.flatten.length + M + 1) + n < 2 ^ w) :
    WP w (colSort v d) (fun c τ =>
      c ≤ 217 * fam0.flatten.length + 259 * K.length + 168 * M + 7 * n + 251 ∧
      τ.arr (d + 10) = tab (ρ.arr (d + 10)).length (fun y => if y ∈ K then
        rankBy (fun x => toLex ((ρ.arr d)[K.getD x 0]?.getD 0,
          lsRank (fam0.map Lists.msetSort) x)) (List.range K.length) (K.idxOf y)
        else (ρ.arr (d + 10))[y]?.getD 0) ∧
      Keeps (win v 23 112) (fun B => B = d + 10 ∨ d + 24 ≤ B ∧ B < d + 100) ρ τ ∧
      τ.live = ρ.live ∧ τ.used = ρ.used) ρ := by
  set L := fam0.flatten.length with hLdef
  set fam := fam0.map Lists.msetSort with hfamdef
  have hflen : fam.length = K.length := by simp [hfamdef, hlen]
  have hfL : fam.flatten.length = L := length_flatten_map_msetSort fam0
  have hM' : ∀ l ∈ fam, ∀ x ∈ l, x < M := by
    intro l hl x hx
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    exact hM l0 hl0 x ((Lists.msetSort_perm l0).mem_iff.1 hx)
  have hl24 : d + 24 ∉ ρ.live := hl _ le_rfl (by omega)
  -- sorting every list
  rw [colSort, wp_scope, h28]
  refine ⟨hl24, by omega, ?_⟩
  set ρ₁ := ρ.alloc (d + 24) L with hρ₁
  have hU₁ : ρ₁.used = ρ.used + L := HState.used_alloc _ hl24 _
  rw [wp_seq]
  refine (sortWithinBody_wp (M := M) (ls := fam0) hM (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (fun B h₁ h₂ => by simp [hρ₁, hl B (by omega) (by omega), show B ≠ d + 24 by omega])
    (by rw [hU₁, hlen]; omega) (by simp [hρ₁, h26, hlen])
    (by show ρ.var (v + 28) = L; exact h28)
    (by simp [hρ₁, h6]) (by rw [hρ₁, alloc_arr_ne (by omega), h22])
    (by rw [hρ₁, alloc_arr_ne (by omega), h23])
    (by simp only [hρ₁, HState.alloc_arr, ↓reduceIte, List.length_replicate]; rfl)).mono
    fun c₁ ρ₂ ⟨hc₁, hO₂, K₂, hL₂, hU₂⟩ => ?_
  have v₂ : ∀ y, y < v + 60 ∨ v + 71 < y → ρ₂.var y = ρ.var y := fun y hy => by
    rw [K₂.var y (by omega)]; rfl
  have a₂ : ∀ B, B ≠ d + 24 → (B < d + 30 ∨ d + 37 < B) → ρ₂.arr B = ρ.arr B :=
    fun B h₁ h₂ => by rw [K₂.arr B (by omega)]; exact alloc_arr_ne h₁ _
  have hL₂' : ρ₂.live = (d + 24) :: ρ.live := by rw [hL₂]; rfl
  -- the shortlex ranks
  have hl25 : d + 25 ∉ ρ₂.live := by
    rw [hL₂']; simp [hl (d + 25) (by omega) (by omega)]
  rw [colRank, wp_scope, v₂ _ (by omega), h26]
  refine ⟨hl25, by rw [hU₂, hU₁]; omega, ?_⟩
  set ρ₃ := ρ₂.alloc (d + 25) K.length with hρ₃
  have hU₃ : ρ₃.used = ρ.used + L + K.length := by
    rw [hρ₃, HState.used_alloc _ hl25, hU₂, hU₁]
  rw [wp_seq]
  refine (listRankBody_wp (M := M) (ls := fam) hM' (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (fun B h₁ h₂ => by
      rw [hρ₃, HState.alloc_live, hL₂']
      simp [hl B (by omega) (by omega), show B ≠ d + 24 by omega, show B ≠ d + 25 by omega])
    (by rw [hU₃, hflen, hfL]; omega) (by simp [hρ₃, v₂, h26, hflen])
    (by rw [hfL]; show ρ₂.var (v + 28) = L; rw [v₂ _ (by omega), h28])
    (by simp [hρ₃, v₂, h6])
    (by rw [hρ₃, alloc_arr_ne (by omega), a₂ _ (by omega) (by omega), h22, hflen, hlen]
        exact tab_congr fun i _ => (offs_map_msetSort fam0 i).symm)
    (by rw [hρ₃, alloc_arr_ne (by omega), hO₂])
    (by simp [hρ₃, hflen])).mono fun c₂ ρ₄ ⟨hc₂, hR₄, K₄, hL₄, hU₄⟩ => ?_
  rw [hflen, hfL] at hc₂
  rw [hflen] at hR₄
  -- the ranks of the pairs
  have v₄ : ∀ y, y < v + 60 → ρ₄.var y = ρ.var y := fun y hy => by
    rw [K₄.var y (by omega)]; exact v₂ y (by omega)
  have a₄ : ∀ B, B < d + 24 → ρ₄.arr B = ρ.arr B := fun B hB => by
    rw [K₄.arr B (by omega), hρ₃, alloc_arr_ne (by omega), a₂ B (by omega) (by omega)]
  have hL₄' : ρ₄.live = (d + 25) :: (d + 24) :: ρ.live := by rw [hL₄, hρ₃]; simp [hL₂']
  refine (colTail_wp (K := K) (r := lsRank fam) (n := n) (by rw [v₄ _ (by omega), h26])
    (by rw [v₄ _ (by omega), h22v]) (by rw [v₄ _ (by omega), h1])
    (by rw [a₄ _ (by omega), h21]) hnd (by rw [a₄ _ (by omega)]; exact hKd)
    (by rw [a₄ _ (by omega)]; exact hcol) hR₄
    (fun i hi => by have := lsRank_lt (ls := fam) (i := i) (by omega); omega)
    (by rw [a₄ _ (by omega)]; exact h10)
    (fun B h₁ h₂ => by
      rw [hL₄']
      simp [hl B (by omega) h₂, show B ≠ d + 24 by omega, show B ≠ d + 25 by omega])
    (by rw [hU₄, hU₃]; omega)).mono fun c₃ τ ⟨hc₃, h10τ, K₅, hL₅, hU₅⟩ => ?_
  rw [a₄ _ (by omega), a₄ _ (by omega)] at h10τ
  have h25τ : (τ.arr (d + 25)).length = K.length := by
    rw [K₅.arr _ (by omega), hR₄, length_tab]
  have h24τ : ((τ.free (d + 25)).arr (d + 24)).length = L := by
    rw [free_arr_ne (by omega), K₅.arr _ (by omega), K₄.arr _ (by omega), hρ₃,
      alloc_arr_ne (by omega), hO₂, length_flatten_map_msetSort]
  have hLτ : τ.live = (d + 25) :: (d + 24) :: ρ.live := by rw [hL₅, hL₄']
  have hu₁ := HState.used_free τ hLτ (by simp [hl (d + 25) (by omega) (by omega)])
  have hu₂ := HState.used_free (τ.free (d + 25)) (L := ρ.live) (by simp [hLτ]) hl24
  refine ⟨by omega, by rw [free_arr_ne (by omega), free_arr_ne (by omega), h10τ], ?_, ?_, ?_⟩
  · exact (((((((Keeps.refl ρ).alloc (Or.inr ⟨le_rfl, by omega⟩) _).trans
      (K₂.mono (fun x h => by simp only [win]; omega) fun B h => Or.inr (by omega))).alloc
      (Or.inr ⟨by omega, by omega⟩) _).trans
      (K₄.mono (fun x h => by simp only [win]; omega) fun B h => Or.inr (by omega))).trans
      (K₅.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h.2⟩)).free (Or.inr ⟨by omega, by omega⟩)).free
      (Or.inr ⟨le_rfl, by omega⟩)
  · simp [hLτ]
  · rw [hU₅, hU₄, hU₃, h25τ] at hu₁
    rw [h24τ] at hu₂
    omega

set_option maxHeartbeats 400000 in
/-- **The global colours.** -/
theorem colStage_wp {t a v d : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {I : Residual.Input n} {σ : HState} (hes : IsEdgeList X es) (hnd : I.names.Nodup)
    (hcol : Residual.ColoursIn I) (hR : Pilot.HasRows t a n (Incidence.vals es) σ)
    (hsep : a + 4 ≤ d ∨ d + 100 ≤ a) (h0 : σ.var (v + 20) = 0) (h1 : σ.var (v + 21) = 1)
    (hn : σ.var (v + 22) = n) (hN : Named v d I σ) (hd : (σ.arr d).length = n)
    (h10 : (σ.arr (d + 10)).length = n)
    (hdead : ∀ i, 20 ≤ i → i < 100 → d + i ∉ σ.live ∧ σ.arr (d + i) = [])
    (hcap : σ.used + 200 * (n + es.length + 1) < 2 ^ w) :
    WP w (colStage a v d) (fun c τ => c ≤ 290 * n + 460 * es.length + 300 ∧
      (∀ x ∈ Residual.rest I, (τ.arr (d + 10))[x.val]? = some (Residual.sigRank X I x)) ∧
      (τ.arr (d + 10)).length = n ∧
      Keeps (win v 23 120) (fun B => B = d + 10 ∨ d + 20 ≤ B ∧ B < d + 100) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  -- the data
  set N := I.names.map Fin.val with hNdef
  set Kf := restList I with hKf
  set K := Kf.map Fin.val with hKdef
  have hNnd : N.Nodup := hnd.map Fin.val_injective
  have hNlt : ∀ y ∈ N, y < n := by
    intro y hy; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact x.2
  have hKnd : K.Nodup := nodup_restList.map Fin.val_injective
  have hKlt : ∀ x ∈ K, x < n := by
    intro y hy; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact x.2
  have hKN : K.length + N.length = n := by
    simpa [hKdef, hNdef] using length_restList_add_of_nodup hnd
  have hRows : RowsAt a n (rowsN es) σ := rowsAt_of_hasRows hes hR
  have hS : (K.map fun x => (rowsN es x).length).sum ≤ 2 * es.length := by
    rw [← ofsR_rowsN]; exact sum_length_le hKnd hKlt
  have h4len : (σ.arr (d + 4)).length = n := by rw [hN.marks]; simp
  have hmk : ∀ z, (σ.arr (d + 4))[z]?.getD 0 = markFn I z := fun z => by
    rw [hN.marks]; exact ofFn_marks_getD z
  have hmarked : marked (fun x => (σ.arr (d + 4))[x]?.getD 0) n = K := by
    rw [hKdef, hKf, map_val_restList]
    simp only [marked, hmk]
  have hlive : ∀ i, 20 ≤ i → i < 100 → d + i ∉ σ.live := fun i h₁ h₂ => (hdead i h₁ h₂).1
  have hNn : N.length ≤ n := by omega
  -- the positions of the names
  rw [colStage, wp_scope, hn]
  refine ⟨hlive 20 le_rfl (by omega), by omega, ?_⟩
  set σ₁ := σ.alloc (d + 20) n with hσ₁
  have hσ₁u : σ₁.used = σ.used + n := HState.used_alloc _ (hlive 20 le_rfl (by omega)) _
  have hσ₁a : ∀ B, B ≠ d + 20 → σ₁.arr B = σ.arr B := fun B hB => by simp [hσ₁, hB]
  rw [wp_seq]
  refine (posFill_wp (n := n) (N := N) hNnd hNlt (by simp [hσ₁, hN.nn, hNdef])
    (by simp [hσ₁, h1]) (by rw [hσ₁a _ (by omega)]; simpa [hNdef] using hN.names)
    (by simp [hσ₁, replicate_eq_tab]) (by omega)).mono
    fun c₁ σ₂ ⟨hc₁, hP₂, K₂, hL₂, hU₂⟩ => ?_
  have v₂ : ∀ y, y < v + 23 ∨ v + 26 ≤ y → σ₂.var y = σ.var y := fun y hy => by
    rw [K₂.var y (by simp only [win]; omega)]; rfl
  have ar₂ : ∀ B, B ≠ d + 20 → σ₂.arr B = σ.arr B := fun B hB => by
    rw [K₂.arr B hB, hσ₁a B hB]
  have hL₂' : σ₂.live = (d + 20) :: σ.live := by rw [hL₂]; rfl
  -- the remaining vertices
  rw [wp_scope, v₂ _ (by omega), h0]
  have hl21 : d + 21 ∉ σ₂.live := by
    rw [hL₂']; simp [hlive 21 (by omega) (by omega)]
  refine ⟨hl21, by omega, ?_⟩
  set σ₃ := σ₂.alloc (d + 21) 0 with hσ₃
  have hσ₃u : σ₃.used = σ.used + n := by
    rw [hσ₃, HState.used_alloc _ hl21, hU₂, hσ₁u]; rfl
  rw [wp_seq]
  refine (kBuild_wp (n := n) (L := σ₂.live) (by simp [hσ₃, v₂, hn]) (by simp [hσ₃, v₂, h1])
    (by simp [hσ₃, ar₂, h4len]) (by simp [hσ₃]) (by simp [hσ₃]) hl21
    (by rw [hσ₃u]; omega)).mono fun c₂ σ₄ ⟨hc₂, hK₄, hk₄, K₄, hL₄, hU₄⟩ => ?_
  have h34 : σ₃.arr (d + 4) = σ.arr (d + 4) := by simp [hσ₃, ar₂]
  rw [h34, hmarked] at hK₄ hk₄ hU₄
  -- the frame so far
  set Vw : ℕ → Prop := win v 23 120 with hVw
  set Aw : ℕ → Prop := fun B => B = d + 10 ∨ d + 20 ≤ B ∧ B < d + 100 with hAw
  have KK₄ : Keeps Vw Aw σ σ₄ :=
    ((((Keeps.refl σ).alloc (Or.inr ⟨by omega, by omega⟩) n).trans
      (K₂.mono (fun x h => by simp only [hVw, win] at h ⊢; omega)
        fun B (h : B = d + 20) => Or.inr ⟨by omega, by omega⟩)).alloc
      (Or.inr ⟨by omega, by omega⟩) 0).trans
      (K₄.mono (fun x h => by simp only [hVw, win] at h ⊢; omega)
        fun B (h : B = d + 21) => Or.inr ⟨by omega, by omega⟩)
  have hP₄ : σ₄.arr (d + 20) = tab n (posTab N N.length) := by
    rw [K₄.arr _ (by omega)]; simp [hσ₃, hP₂]
  have hL₄' : σ₄.live = (d + 21) :: (d + 20) :: σ.live := by rw [hL₄, hσ₃]; simp [hL₂']
  have hU₄' : σ₄.used = σ.used + n + K.length := by rw [hU₄, hσ₃u]
  -- the family of the positions of the named neighbours
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, hk₄, KK₄.var (v + 21) (by simp only [hVw, win]; omega), h1]
  refine ⟨by omega, ?_⟩
  set σ₅ := σ₄.setVar (v + 27) (K.length + 1) with hσ₅
  have KK₅ : Keeps Vw Aw σ σ₅ := KK₄.setVar (by simp only [hVw, win]; omega) _
  have hl22 : d + 22 ∉ σ₅.live := by simp [hσ₅, hL₄', hlive 22 (by omega) (by omega)]
  have e27 : σ₅.var (v + 27) = K.length + 1 := by simp [hσ₅]
  rw [colFam, wp_scope, e27]
  refine ⟨hl22, by simp only [hσ₅, HState.used_setVar, hU₄']; omega, ?_⟩
  set σ₆ := σ₅.alloc (d + 22) (K.length + 1) with hσ₆
  have hl23 : d + 23 ∉ σ₆.live := by simp [hσ₆, hσ₅, hL₄', hlive 23 (by omega) (by omega)]
  have e20 : σ₆.var (v + 20) = 0 := by
    simp only [hσ₆, HState.alloc_var]; rw [KK₅.var _ (by simp only [hVw, win]; omega), h0]
  rw [wp_scope, e20]
  have hU₆ : σ₆.used = σ.used + n + K.length + (K.length + 1) := by
    rw [hσ₆, HState.used_alloc _ hl22, hσ₅, HState.used_setVar, hU₄']
  refine ⟨hl23, by omega, ?_⟩
  set σ₇ := σ₆.alloc (d + 23) 0 with hσ₇
  have KK₇ : Keeps Vw Aw σ σ₇ :=
    (KK₅.alloc (Or.inr ⟨by omega, by omega⟩) _).alloc (Or.inr ⟨by omega, by omega⟩) _
  have hU₇ : σ₇.used = σ.used + n + K.length + (K.length + 1) := by
    rw [hσ₇, HState.used_alloc _ hl23, hU₆, Nat.add_zero]
  have hA : ∀ B, B < d + 10 ∨ d + 10 < B ∧ B < d + 20 ∨ d + 100 ≤ B → ¬ Aw B := by
    intro B hB h; simp only [hAw] at h; omega
  have e4 : σ₇.arr (d + 4) = σ.arr (d + 4) := KK₇.arr _ (hA _ (by omega))
  have e20' : σ₇.arr (d + 20) = tab n (posTab N N.length) := by
    simp [hσ₇, hσ₆, hσ₅, hP₄]
  set posF : ℕ → ℕ := fun z => (tab n (posTab N N.length))[z]?.getD 0 with hposF
  have hposF' : ∀ i (h : i < I.names.length), posF I.names[i].val = i := by
    intro i hi
    have hi' : i < N.length := by simpa [hNdef] using hi
    have e : I.names[i].val = N[i] := by simp [hNdef]
    rw [hposF, e]
    simp only
    rw [getD_tab _ (hNlt _ (List.getElem_mem hi')), posTab_length_getElem hNnd hi']
  set fam0 := rawFam (rowsN es) (markFn I) posF K with hfam0
  have hfam : fam0.map Lists.msetSort = Kf.map (Residual.namedPositions X I) :=
    map_msetSort_rawFam hes hposF' Kf
  have hmkf : (fun z => (σ₇.arr (d + 4))[z]?.getD 0) = markFn I := funext fun z => by
    rw [e4, hmk]
  have hposf : (fun z => (σ₇.arr (d + 20))[z]?.getD 0) = posF := funext fun z => by
    rw [e20']
  rw [wp_seq]
  refine (famFill_wp (R := rowsN es) (K := K) (L := (d + 22) :: σ₅.live)
    (hRows.of_eq (KK₇.arr _ (hA _ (by omega))) (KK₇.arr _ (hA _ (by omega)))) hKlt
    (by simp [hσ₇, hσ₆, hσ₅, hK₄]) (by simp [hσ₇, hσ₆, hσ₅, hk₄])
    (by rw [KK₇.var _ (by simp only [hVw, win]; omega), h1]) (by rw [e4, h4len])
    (by rw [e20', length_tab]) (by simp [hσ₇, hσ₆]) (by simp [hσ₇]) (by simp [hσ₇, hσ₆])
    (by simp [hσ₅, hL₄', hlive 23 (by omega) (by omega)]) (by rw [hU₇]; omega)
    (by rw [ofsR_rowsN]; omega) (by omega) hsep).mono
    fun c₃ σ₈ ⟨hc₃, hE₈, hp₈, hU₈, hO₈, hk₈, K₈, hL₈⟩ => ?_
  rw [hmkf, hposf, ← hfam0] at hE₈ hp₈ hU₈ hO₈
  -- sorting, list ranks and ranks of pairs
  have hflen0 : fam0.length = K.length := by simp [hfam0]
  have hM0 : ∀ l ∈ fam0, ∀ x ∈ l, x < N.length := by
    intro l hl x hx
    have h₁ : Lists.msetSort l ∈ Kf.map (Residual.namedPositions X I) :=
      hfam ▸ List.mem_map_of_mem hl
    obtain ⟨y, -, hy⟩ := List.mem_map.1 h₁
    have h₂ : x ∈ Residual.namedPositions X I y := by
      rw [hy]; exact (Lists.msetSort_perm l).mem_iff.2 hx
    obtain ⟨h₃, -⟩ := mem_namedPositions.1 h₂
    simpa [hNdef] using h₃
  have hLle : fam0.flatten.length ≤ 2 * es.length := (length_flatten_rawFam_le K).trans hS
  have KK₈ : Keeps Vw Aw σ σ₈ := KK₇.trans (K₈.mono (fun x h => by
    simp only [hVw, win] at h ⊢; omega) fun B h => by
      simp only [hAw]; rcases h with h | h <;> omega)
  have hL₈' : σ₈.live = (d + 23) :: (d + 22) :: (d + 21) :: (d + 20) :: σ.live := by
    rw [hL₈, hσ₇, hσ₆, hσ₅]; simp [hL₄']
  have h21₈ : σ₈.arr (d + 21) = K := by
    rw [K₈.arr _ (by omega)]; simp [hσ₇, hσ₆, hσ₅, hK₄]
  have hd₈ : σ₈.arr d = σ.arr d := KK₈.arr _ (hA _ (by omega))
  have h10₈ : σ₈.arr (d + 10) = σ.arr (d + 10) := by
    rw [K₈.arr _ (by omega), hσ₇, alloc_arr_ne (by omega), hσ₆, alloc_arr_ne (by omega), hσ₅,
      HState.setVar_arr, K₄.arr _ (by omega), hσ₃, alloc_arr_ne (by omega),
      K₂.arr _ (by omega), hσ₁a _ (by omega)]
  have hKget : ∀ i (hi : i < K.length), K.getD i 0 = (Kf[i]'(by simpa [hKdef] using hi)).val :=
    fun i hi => by simp [hKdef, List.getElem?_eq_getElem (by simpa [hKdef] using hi)]
  have hcolK : ∀ i (hi : i < Kf.length), (σ.arr d)[K.getD i 0]?.getD 0 = I.col Kf[i] := by
    intro i hi
    rw [hKget i (by simpa [hKdef] using hi), hN.cols _ (mem_restList.1 (List.getElem_mem hi))]
    rfl
  have hKfK : Kf.length = K.length := by simp [hKdef]
  refine (colSort_wp (n := n) (M := N.length) (K := K) (fam0 := fam0) hflen0 hM0
    (by rw [hO₈, hflen0]) hE₈ hp₈ hk₈
    (by rw [KK₈.var _ (by simp only [hVw, win]; omega), hN.nn, hNdef, List.length_map])
    (by rw [KK₈.var _ (by simp only [hVw, win]; omega), hn])
    (by rw [KK₈.var _ (by simp only [hVw, win]; omega), h1]) h21₈ hKnd
    (by rw [hd₈, hd]; exact hKlt)
    (fun i hi => by
      rw [hd₈, hcolK i (by omega)]
      exact hcol _ (mem_restList.1 (List.getElem_mem _)))
    (by rw [h10₈, h10]; exact hKlt)
    (fun B h₁ h₂ => by
      rw [hL₈']
      have := hlive (B - d) (by omega) (by omega)
      rw [show d + (B - d) = B by omega] at this
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, by omega, this⟩)
    (by rw [hU₈, hU₇]; omega)).mono fun c₄ τ ⟨hc₄, h10τ, K₉, hL₉, hU₉⟩ => ?_
  rw [hfam, h10₈, h10, hd₈] at h10τ
  have hLτ : τ.live = (d + 23) :: (d + 22) :: (d + 21) :: (d + 20) :: σ.live := by
    rw [hL₉, hL₈']
  have a23 : (τ.arr (d + 23)).length = fam0.flatten.length := by
    rw [K₉.arr _ (by omega), hE₈]
  have a22 : ((τ.free (d + 23)).arr (d + 22)).length = K.length + 1 := by
    rw [free_arr_ne (by omega), K₉.arr _ (by omega), hO₈, length_tab]
  have a21 : (((τ.free (d + 23)).free (d + 22)).arr (d + 21)).length = K.length := by
    rw [free_arr_ne (by omega), free_arr_ne (by omega), K₉.arr _ (by omega), h21₈]
  have a20 : ((((τ.free (d + 23)).free (d + 22)).free (d + 21)).arr (d + 20)).length = n := by
    rw [free_arr_ne (by omega), free_arr_ne (by omega), free_arr_ne (by omega),
      K₉.arr _ (by omega), K₈.arr _ (by omega), hσ₇, alloc_arr_ne (by omega), hσ₆,
      alloc_arr_ne (by omega), hσ₅, HState.setVar_arr, hP₄, length_tab]
  have hu₁ := HState.used_free τ hLτ (by simp [hlive 23 (by omega) (by omega)])
  have hu₂ := HState.used_free (τ.free (d + 23)) (A := d + 22)
    (L := (d + 21) :: (d + 20) :: σ.live)
    (by simp [hLτ]) (by simp [hlive 22 (by omega) (by omega)])
  have hu₃ := HState.used_free ((τ.free (d + 23)).free (d + 22)) (A := d + 21)
    (L := (d + 20) :: σ.live)
    (by simp [hLτ]) (by simp [hlive 21 (by omega) (by omega)])
  have hu₄ := HState.used_free (((τ.free (d + 23)).free (d + 22)).free (d + 21)) (A := d + 20)
    (L := σ.live)
    (by simp [hLτ]) (hlive 20 le_rfl (by omega))
  have hfin10 : ((((τ.free (d + 23)).free (d + 22)).free (d + 21)).free (d + 20)).arr (d + 10) =
      τ.arr (d + 10) := by
    rw [free_arr_ne (by omega), free_arr_ne (by omega), free_arr_ne (by omega),
      free_arr_ne (by omega)]
  refine ⟨by omega, fun x hx => ?_, by rw [hfin10, h10τ, length_tab], ?_, by simp [hLτ], ?_⟩
  · have hxK : x ∈ Kf := mem_restList.2 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxK
    have hiK : i < K.length := by omega
    have hmem : Kf[i].val ∈ K := List.mem_map_of_mem (List.getElem_mem hi)
    have hKi : K[i] = Kf[i].val := by simp [hKdef]
    have hidx : K.idxOf Kf[i].val = i := by rw [← hKi]; exact hKnd.idxOf_getElem i hiK
    rw [hfin10, h10τ, getElem?_tab _ Kf[i].2]
    simp only [hmem, ↓reduceIte, hidx, Option.some.injEq]
    rw [← hKfK]
    exact rankBy_eq_sigRank (fun j hj => hcolK j hj) hi
  · exact ((((KK₈.trans (K₉.mono (fun x h => by simp only [hVw, win] at h ⊢; omega)
      fun B h => by simp only [hAw]; rcases h with h | h <;> omega)).free
      (Or.inr ⟨by omega, by omega⟩)).free (Or.inr ⟨by omega, by omega⟩)).free
      (Or.inr ⟨by omega, by omega⟩)).free (Or.inr ⟨by omega, by omega⟩)
  · rw [hU₉, hU₈, hU₇, a23] at hu₁
    rw [a22] at hu₂
    rw [a21] at hu₃
    rw [a20] at hu₄
    omega

end GraphLinear.Dense.Comp
