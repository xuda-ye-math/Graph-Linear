import GraphLinear.Dense.PropStepCopy
import GraphLinear.Dense.PropStepScan
import GraphLinear.Routines.CountingSortRun

/-!
# One propagation step on the word RAM: the second stage

`stage2 t a v d k` computes the degree sum `D` of the batch (`degPass`), allocates the arrays
`d + 26`, `d + 27` of `D` cells and scans the rows of the batch into the pairs `P`
(`scanPass`), sorts the indices of the pairs by the first component with the alphabet `N`
(`Routines.sortIdxProg`, arrays `d + 28, d + 29, d + 30`), and builds the family
`fam P N` of the second components for the shortlex ranks: its concatenation in the array
`d + 31` (`ePass`) and its offsets in the array `d + 32` (`offPass`); then it runs the
continuation `k` inside these scopes. `stage2_wp`: the stage costs at most
`22 M + 43 D + 14 N + 38` operations, and the continuation starts in a state described by
`Stage2`.
-/

namespace GraphLinear.Dense.PropStep

open Machine Structured Structured.Incidence Routines

variable {w : ℕ}

/-- The second stage of a step, with the continuation `k` inside its scopes. -/
def stage2 (t a v d : ℕ) (k : Stmt) : Stmt :=
  .seq (degPass t a v d) <| .scope (d + 26) (v + 53) <| .scope (d + 27) (v + 53) <|
    .seq (scanPass t a v d) <|
    sortIdxProg (v + 20) (v + 68) (v + 44) (d + 26) (d + 28) (d + 29) (d + 30) <|
    .scope (d + 31) (v + 68) <| .seq (.alu .add (v + 73) (v + 44) (t + 4)) <|
    .scope (d + 32) (v + 73) <| .seq (ePass t v d) <| .seq (offPass t v d) k

/-- The arrays released after the continuation of the second stage. -/
def frees2 (d : ℕ) (τ : HState) : HState :=
  ((((((τ.free (d + 32)).free (d + 31)).free (d + 29)).free (d + 30)).free (d + 28)).free
    (d + 27)).free (d + 26)

/-- What the second stage leaves for its continuation, from the state `σ` before it: the number
of pairs, the concatenation and the offsets of the family, the frame. -/
structure Stage2 (v d D N : ℕ) (P : List (ℕ × ℕ)) (σ τ : HState) : Prop where
  nl : τ.var (v + 68) = P.length
  v43 : τ.var (v + 43) = σ.var (v + 43)
  v44 : τ.var (v + 44) = σ.var (v + 44)
  ents : τ.arr (d + 31) = (fam P N).flatten
  offs : τ.arr (d + 32) = tab (N + 1) (offs (fam P N))
  keeps : Keeps (win v 20 80) (fun B => d + 26 ≤ B ∧ B ≤ d + 32) σ τ
  live : τ.live =
    (d + 32) :: (d + 31) :: (d + 29) :: (d + 30) :: (d + 28) :: (d + 27) :: (d + 26) :: σ.live
  used : τ.used = σ.used + 2 * D + 3 * P.length + 2 * N + 1

/-- **The second stage** of a step: at most `22 M + 43 D + 14 N + 38` operations before its
continuation, for the batch `W` of `M` vertices with the degree sum `D` and the codes
`code ≤ N`. -/
theorem stage2_wp {t a v d n nn D N M : ℕ} {H : List (ℕ × ℕ)} {W : List ℕ} {code : ℕ → ℕ}
    {k : Stmt} {Q : ℕ → HState → Prop} {σ : HState} (hQ : ∀ c c' ρ, c ≤ c' → Q c' ρ → Q c ρ)
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hda : a + 4 ≤ d ∨ d + 100 ≤ a) (hWl : W.length = M)
    (hM : σ.var (v + 43) = M) (hN : σ.var (v + 44) = N) (h1 : σ.var (t + 4) = 1)
    (hnn : σ.var (v + 6) = nn) (hW : ∀ j < M, (σ.arr (d + 3))[nn + j]?.getD 0 = W.getD j 0)
    (hl3 : nn + M ≤ (σ.arr (d + 3)).length) (hMn : nn + M ≤ n) (hWn : ∀ x ∈ W, x < n)
    (hnd : W.Nodup) (hoff : σ.arr (a + 3) = tab (n + 1) (off H))
    (hrow : ∀ x < n, ∀ r < deg H x, (σ.arr (a + 2))[off H x + r]? = (row H x)[r]?)
    (hl2 : (σ.arr (a + 2)).length = H.length) (hH : ∀ p ∈ H, p.1 < n)
    (hRn : ∀ x < n, ∀ y ∈ row H x, y < n) (hcode : σ.arr (d + 4) = tab n code)
    (hcN : ∀ y, code y ≤ N) (hDs : (W.map (deg H)).sum = D)
    (hlive : ∀ i, 26 ≤ i → i ≤ 32 → d + i ∉ σ.live)
    (hcap : σ.used + 5 * H.length + 2 * N + 2 < 2 ^ w) (hw : nn + n + H.length + N + 2 < 2 ^ w)
    (hk : ∀ τ, Stage2 v d D N (pairsUpTo code (row H) W M) σ τ →
      WP w k (fun c τ' => Q (c + (22 * M + 43 * D + 14 * N + 38)) (frees2 d τ')) τ) :
    WP w (stage2 t a v d k) Q σ := by
  have hDH : D ≤ H.length := hDs ▸ sum_deg_le hH hnd hWn
  set P := pairsUpTo code (row H) W M with hP
  have hPD : P.length ≤ D := by
    have := length_pairsUpTo_row (code := code) (H := H) (W := W) (j := M) (by omega)
    rwa [List.take_of_length_le (by omega), hDs] at this
  have hPN : ∀ p ∈ P, p.1 < N := fun p hp => (mem_pairsUpTo hcN hp).1
  have hPM : ∀ p ∈ P, p.2 < M := fun p hp => (mem_pairsUpTo hcN hp).2
  -- the degree sum
  rw [stage2, wp_seq]
  refine (degPass_wp ht hda hM hnn h1 hWl hW hl3 hMn hWn hnd hoff hH (by omega)).mono
    fun c₁ σ₁ ⟨hc₁, hD₁, K₁, hL₁, hU₁⟩ => ?_
  rw [hDs] at hD₁
  have v₁ : ∀ x, ¬ win v 45 54 x → σ₁.var x = σ.var x := fun x hx => K₁.var x hx
  have a₁ : ∀ B, σ₁.arr B = σ.arr B := fun B => K₁.arr B not_false
  -- the pair arrays
  rw [wp_scope, hD₁]
  have hl26 : d + 26 ∉ σ₁.live := by rw [hL₁]; exact hlive 26 (by omega) (by omega)
  have hl27 : d + 27 ∉ σ₁.live := by rw [hL₁]; exact hlive 27 (by omega) (by omega)
  refine ⟨hl26, by omega, ?_⟩
  rw [wp_scope]
  simp only [HState.alloc_var, hD₁]
  refine ⟨by simp [hl27], by rw [HState.used_alloc _ hl26]; omega, ?_⟩
  set σ₂ := (σ₁.alloc (d + 26) D).alloc (d + 27) D with hσ₂
  have a₂ : ∀ B, B ≠ d + 26 → B ≠ d + 27 → σ₂.arr B = σ.arr B := fun B h26 h27 => by
    simp [hσ₂, h26, h27, a₁]
  have hU₂ : σ₂.used = σ.used + 2 * D := by
    rw [hσ₂, HState.used_alloc _ (by simp [hl27]), HState.used_alloc _ hl26, hU₁]; ring
  have hL₂ : σ₂.live = (d + 27) :: (d + 26) :: σ.live := by simp [hσ₂, hL₁]
  have v₂ : ∀ x, ¬ win v 45 54 x → σ₂.var x = σ.var x := fun x hx => v₁ x hx
  -- the scan
  rw [wp_seq]
  refine (scanPass_wp (n := n) (nn := nn) (D := D) (N := N) (M := M) (H := H) (W := W)
    (code := code) ht hda hWl (by rw [v₂ _ (by simp only [win]; omega), hM])
    (by rw [v₂ _ (by simp only [win]; omega), h1]) (by rw [v₂ _ (by simp only [win]; omega), hnn])
    (fun j hj => by rw [a₂ _ (by omega) (by omega)]; exact hW j hj)
    (by rw [a₂ _ (by omega) (by omega)]; exact hl3) hMn hWn
    (by rw [a₂ _ (by omega) (by omega)]; exact hoff)
    (fun x hx r hr => by rw [a₂ _ (by omega) (by omega)]; exact hrow x hx r hr)
    (by rw [a₂ _ (by omega) (by omega)]; exact hl2) hH hRn
    (by rw [a₂ _ (by omega) (by omega)]; exact hcode) hcN hDs hDH (by omega)
    (by simp [hσ₂, replicate_eq_tab]) (by simp [hσ₂, replicate_eq_tab])).mono
    fun c₂ σ₃ ⟨hc₂, hS, K₃, hL₃, hU₃⟩ => ?_
  have v₃ : ∀ x, ¬ win v 45 69 x → σ₃.var x = σ.var x := fun x hx => by
    rw [K₃.var x (by simp only [win] at hx ⊢; omega), v₂ x (by simp only [win] at hx ⊢; omega)]
  have a₃ : ∀ B, B ≠ d + 26 → B ≠ d + 27 → σ₃.arr B = σ.arr B := fun B h26 h27 => by
    rw [K₃.arr B (by omega), a₂ B h26 h27]
  -- the sort of the pairs by the first component
  have hkey : ∀ i < P.length, i < D ∧ (P.map Prod.fst).getD i 0 < N := fun i hi => by
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    exact hPN _ (List.getElem_mem hi)
  have hO2 := sortIdx_perm (key := fun i => (P.map Prod.fst).getD i 0) (K := N) (N := P.length)
    fun i hi => (hkey i hi).2
  refine sortIdxProg_wp (m := D) (N := P.length) (K := N)
    (key := fun i => (P.map Prod.fst).getD i 0) hkey (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [hU₃, hU₂]; omega)
    (by rw [hL₃, hL₂]; simp; exact hlive 28 (by omega) (by omega))
    (by rw [hL₃, hL₂]; simp; exact hlive 30 (by omega) (by omega))
    (by rw [hL₃, hL₂]; simp; exact hlive 29 (by omega) (by omega))
    (by rw [hS.len]) (by rw [v₃ _ (by simp only [win]; omega), hN]) hS.p1 fun τ hτ => ?_
  have v₄ : ∀ x, (x < v + 20 ∨ v + 25 < x ∧ x < v + 45 ∨ v + 69 ≤ x) → τ.var x = σ.var x :=
    fun x hx => by
      rw [hτ.keeps.var x (by unfold Scratch; omega), v₃ x (by simp only [win]; omega)]
  have hL₄ : τ.live =
      (d + 29) :: (d + 30) :: (d + 28) :: (d + 27) :: (d + 26) :: σ.live := by
    rw [hτ.live, hL₃, hL₂]
  have hU₄ : τ.used = σ.used + 2 * D + 2 * P.length + N := by
    rw [hτ.used, hU₃, hU₂]
  have h68 : τ.var (v + 68) = P.length := by
    rw [hτ.keeps.var _ (by unfold Scratch; omega), hS.len]
  have h44 : τ.var (v + 44) = N := by rw [v₄ _ (by omega), hN]
  have h1' : τ.var (t + 4) = 1 := by rw [v₄ _ (by omega), h1]
  have hP2 : τ.arr (d + 27) = tab D fun i => (P.map Prod.snd).getD i 0 := by
    rw [hτ.keeps.arr _ (by omega), hS.p2]
  -- the concatenation and the offsets
  rw [wp_scope, h68]
  have hl31 : d + 31 ∉ τ.live := by rw [hL₄]; simp; exact hlive 31 (by omega) (by omega)
  have hl32 : d + 32 ∉ τ.live := by rw [hL₄]; simp; exact hlive 32 (by omega) (by omega)
  refine ⟨hl31, by omega, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.alloc_var, h44, h1']
  refine ⟨by omega, ?_⟩
  rw [wp_scope]
  simp only [HState.setVar_apply, ↓reduceIte]
  refine ⟨by simp [hl32], by rw [HState.used_setVar, HState.used_alloc _ hl31]; omega, ?_⟩
  set σ₅ := ((τ.alloc (d + 31) P.length).setVar (v + 73) (N + 1)).alloc (d + 32) (N + 1)
    with hσ₅
  have a₅ : ∀ B, B ≠ d + 31 → B ≠ d + 32 → σ₅.arr B = τ.arr B := fun B h31 h32 => by
    simp [hσ₅, h31, h32]
  have v₅ : ∀ x, x ≠ v + 73 → σ₅.var x = τ.var x := fun x hx => by simp [hσ₅, hx]
  have hO2l : (sortIdx (fun i => (P.map Prod.fst).getD i 0) N P.length).length = P.length :=
    length_sortIdx fun i hi => (hkey i hi).2
  rw [wp_seq]
  refine (ePass_wp (L := P.length) ht (by rw [v₅ _ (by omega), h68])
    (by rw [v₅ _ (by omega), h1']) (by rw [a₅ _ (by omega) (by omega), hτ.out]) hO2l
    (fun i hi => by
      rw [a₅ _ (by omega) (by omega), hP2, length_tab]
      have := List.mem_range.1 (hO2.subset hi)
      omega)
    (by simp [hσ₅]) (by omega)).mono fun c₃ σ₆ ⟨hc₃, hE₆, K₆, hL₆, hU₆⟩ => ?_
  rw [wp_seq]
  refine (offPass_wp (N := N)
    (g := fun c => off (keyed (fun i => (P.map Prod.fst).getD i 0) (List.range P.length)) (c + 1))
    ht (by rw [K₆.var _ (by simp only [win]; omega), v₅ _ (by omega),
    h44]) (by rw [K₆.var _ (by simp only [win]; omega), v₅ _ (by omega), h1'])
    (by rw [K₆.arr _ (by omega), a₅ _ (by omega) (by omega), hτ.ends])
    (by rw [K₆.arr _ (by omega)]; simp [hσ₅, replicate_eq_tab]) (by omega)).mono
    fun c₄ σ₇ ⟨hc₄, hO₇, K₇, hL₇, hU₇⟩ => ?_
  -- what the continuation sees
  have hE : σ₇.arr (d + 31) = (fam P N).flatten := by
    rw [K₇.arr _ (by omega), hE₆, a₅ _ (by omega) (by omega), hP2]
    rw [← map_csort_pairs P N, sortIdx]
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 ((csort_perm fun i hi => (hkey i (List.mem_range.1 hi)).2).subset
      hi)
    rw [getD_tab _ (by omega)]
  have hOff : σ₇.arr (d + 32) = tab (N + 1) (offs (fam P N)) := by
    rw [hO₇]
    refine tab_congr fun q hq => ?_
    rcases q with _ | q
    · simp [offs]
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact off_keyed_pairs P (by omega)
  have Kall : Keeps (win v 20 80) (fun B => d + 26 ≤ B ∧ B ≤ d + 32) σ σ₇ := by
    have k₁ : Keeps (win v 20 80) (fun B => d + 26 ≤ B ∧ B ≤ d + 32) σ σ₂ :=
      ((K₁.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => h.elim).alloc
        ⟨le_rfl, by omega⟩ D).alloc ⟨by omega, by omega⟩ D
    have k₂ : Keeps (win v 20 80) (fun B => d + 26 ≤ B ∧ B ≤ d + 32) σ τ :=
      (k₁.trans (K₃.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by omega)).trans
        (hτ.keeps.mono (fun x h => by unfold Scratch at h; simp only [win]; omega)
          fun B h => by omega)
    have k₃ : Keeps (win v 20 80) (fun B => d + 26 ≤ B ∧ B ≤ d + 32) σ σ₅ :=
      ((k₂.alloc ⟨by omega, by omega⟩ _).setVar (by simp only [win]; omega) _).alloc
        ⟨by omega, le_rfl⟩ _
    exact (k₃.trans (K₆.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by
      omega)).trans (K₇.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by omega)
  have h68' : σ₇.var (v + 68) = P.length := by
    rw [K₇.var _ (by simp only [win]; omega), K₆.var _ (by simp only [win]; omega),
      v₅ _ (by omega), h68]
  have h43' : σ₇.var (v + 43) = σ.var (v + 43) := by
    rw [K₇.var _ (by simp only [win]; omega), K₆.var _ (by simp only [win]; omega),
      v₅ _ (by omega), v₄ _ (by omega)]
  have h44' : σ₇.var (v + 44) = σ.var (v + 44) := by
    rw [K₇.var _ (by simp only [win]; omega), K₆.var _ (by simp only [win]; omega),
      v₅ _ (by omega), v₄ _ (by omega)]
  refine (hk σ₇ ⟨h68', h43', h44', hE, hOff, Kall, by rw [hL₇, hL₆]; simp [hσ₅, hL₄],
    by rw [hU₇, hU₆, hσ₅, HState.used_alloc _ (by simp [hl32]), HState.used_setVar,
      HState.used_alloc _ hl31, hU₄]; ring⟩).mono fun c τ' hq => ?_
  exact hQ _ _ _ (by omega) hq

end GraphLinear.Dense.PropStep
