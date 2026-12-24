import GraphLinear.Pilot.Colours
import GraphLinear.Refine.RankBridge
import GraphLinear.Routines.ListRank

/-!
# The ranks of the signatures on the word RAM

`rankSigs t a s F d` is the second stage of a round of refinement (`Procs.refineRound`). With a
colouring `c` below `n` in the array `s` and, in the array `F`, the concatenation of the sorted
lists of neighbour colours `sigLists X c`, whose offsets are those of the incidence lists
(`offs_sigLists`), it

1. ranks the lists by length first and then lexicographically (`Routines.listRankBody`, into the
   scoped array `a + 35`);
2. ranks the pairs (old colour, list rank) lexicographically (`Routines.denseRank2Prog`, into
   the scoped array `a + 60`);
3. copies the ranks into `d` (`copyRanks`).

These ranks are the colours `refineBy X c univ` (`refineBy_eq_rankBy`, from
`Refine.refineBy_eq_denseRank_listRank`). `rankSigs_wp` proves the contract `RankSigsSpec`
(`rankSigs_spec`): at most `600 (n + m + 1)` operations, only the variables
`t + 90, …, t + 109`, the array `d` and the arrays `a + 35, …, a + 65` change, and every scratch
array is released.
-/

namespace GraphLinear.Pilot

open Machine Input Structured Structured.Incidence Refine Routines

variable {w n : ℕ}

/-! ### The family of sorted lists of neighbour colours -/

/-- The sorted lists of neighbour colours of the vertices `0, …, n - 1`. -/
noncomputable def sigLists (X : Graph n) (c : Fin n → ℕ) : List (List ℕ) :=
  List.ofFn fun v => (nbrColours X c v).sort (· ≤ ·)

variable {X : Graph n} {c : Fin n → ℕ}

@[simp] theorem length_sigLists : (sigLists X c).length = n := List.length_ofFn

/-- The list of the vertex `v` is its sorted list of neighbour colours. -/
theorem getD_sigLists {v : ℕ} (hv : v < n) :
    (sigLists X c).getD v [] = (nbrColours X c ⟨v, hv⟩).sort (· ≤ ·) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hv)]
  simp [sigLists]

/-- The entries of an array of colours. -/
theorem getD_ofFn {v : ℕ} (hv : v < n) : (List.ofFn c)[v]?.getD 0 = c ⟨v, hv⟩ := by
  simp [hv]

/-- The list of `v` has one entry per neighbour: its length is the degree of `v` in the incidence
lists of an edge list. -/
theorem len_sigLists {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) {v : ℕ} (hv : v < n) :
    len (sigLists X c) v = Incidence.deg (half (vals es)) v := by
  have h := isNeighbourRows_rowsOf hes ⟨v, hv⟩
  rw [len, getD_sigLists hv, Multiset.length_sort, nbrColours, Multiset.card_map, Incidence.deg,
    ← map_val_rowsOf es ⟨v, hv⟩, List.length_map, ← List.toFinset_card_of_nodup h.1,
    show (rowsOf es ⟨v, hv⟩).toFinset = nbrs X ⟨v, hv⟩ from Finset.ext fun u => by simp [h.2]]
  rfl

/-- The offsets of the lists are the offsets of the incidence lists. -/
theorem offs_sigLists {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) {v : ℕ} (hv : v ≤ n) :
    offs (sigLists X c) v = off (half (vals es)) v := by
  induction v with
  | zero => simp [offs]
  | succ v ih =>
    rw [offs_succ (by simp; omega), off_succ, ih (by omega), len_sigLists hes (by omega)]

/-- The lists have `2 m` entries in all. -/
theorem length_flatten_sigLists {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) :
    (sigLists X c).flatten.length = 2 * es.length := by
  have hv : ∀ e ∈ vals es, e.1 < n ∧ e.2 < n := by
    intro e he
    simp only [vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  rw [← offs_length, length_sigLists, offs_sigLists hes le_rfl, off_eq_length (fst_mem_half hv),
    length_half, length_vals]

/-- The entries of the lists are colours, below `n`. -/
theorem lt_of_mem_sigLists (hc : ∀ v, c v < n) : ∀ l ∈ sigLists X c, ∀ x ∈ l, x < n := by
  intro l hl x hx
  simp only [sigLists, List.mem_ofFn] at hl
  obtain ⟨v, rfl⟩ := hl
  rw [Multiset.mem_sort, nbrColours, Multiset.mem_map] at hx
  obtain ⟨u, -, rfl⟩ := hx
  exact hc u

/-- The shortlex ranks of the lists are below `n`. -/
theorem lsRank_sigLists_lt {i : ℕ} (hi : i < n) : lsRank (sigLists X c) i < n := by
  have h := rankBy_lt_length (key := fun j => Lists.shortlexKey ((sigLists X c).getD j []))
    (List.mem_range.2 (show i < (sigLists X c).length by simpa using hi))
  simpa [lsRank] using h

/-- **The new colours as ranks of pairs.** The colour of `i` after a round of refinement by the
whole vertex set is the dense rank, among the vertices, of the pair (old colour, shortlex rank of
the sorted list of neighbour colours). -/
theorem refineBy_eq_rankBy (X : Graph n) (c : Fin n → ℕ) {i : ℕ} (hi : i < n) :
    refineBy X c Finset.univ ⟨i, hi⟩ = rankBy (fun x => toLex ((List.ofFn c)[x]?.getD 0,
      lsRank (sigLists X c) x)) (List.range n) i := by
  rw [rankBy_range _ hi, refineBy_eq_denseRank_listRank]
  congr 1
  funext j
  have hl : lsRank (sigLists X c) j = Rank.denseRank (fun u => toLex
      (((nbrColoursIn X c Finset.univ u).sort (· ≤ ·)).length,
        (nbrColoursIn X c Finset.univ u).sort (· ≤ ·))) j := by
    rw [lsRank, length_sigLists, rankBy_range _ j.2]
    congr 1
    funext u
    rw [getD_sigLists u.2, Pilot.nbrColoursIn_univ]
    rfl
  rw [hl, getD_ofFn j.2]

/-- The new colours as a table of ranks of pairs. -/
theorem ofFn_refineBy_eq_tab (X : Graph n) (c : Fin n → ℕ) :
    List.ofFn (refineBy X c Finset.univ) = tab n (fun i => rankBy (fun x =>
      toLex ((List.ofFn c)[x]?.getD 0, lsRank (sigLists X c) x)) (List.range n) i) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_ofFn, tab, List.getElem_map, List.getElem_range]
  exact refineBy_eq_rankBy X c _

/-! ### The copy of the ranks -/

/-- Copy the ranks of the `n` vertices (`n` in the variable `t`) from the array `a + 60` into
`d` (variables `t + 102, t + 103, t + 104`). -/
def copyRanks (t a d : ℕ) : Stmt :=
  forLoop (t + 102) t (t + 103) (t + 4)
    (.seq (.load (t + 104) (a + 60) (t + 102)) (.store d (t + 102) (t + 104)))

/-- Copying `N` ranks costs at most `5 N + 3` operations and changes only the variables
`t + 102, t + 103, t + 104` and the array `d`, whose length is kept. -/
theorem copyRanks_wp {t a d N : ℕ} {r : ℕ → ℕ} {σ : HState} (hn : σ.var t = N)
    (h1 : σ.var (t + 4) = 1) (hr : σ.arr (a + 60) = tab N r) (hd : (σ.arr d).length = N)
    (hda : d ≠ a + 60) (hw : N + 1 < 2 ^ w) :
    WP w (copyRanks t a d) (fun c τ => c ≤ 5 * N + 3 ∧ τ.arr d = tab N r ∧
      Keeps (win t 102 105) (· = d) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine (((?_ : WP w (copyRanks t a d) (fun c τ => c ≤ 5 * N + 3 ∧ τ.arr d = tab N r)
    σ).frame').used_frame fun B _ => by simp [copyRanks, forLoop, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hτ⟩, hf⟩, hu⟩ => ⟨hc, hτ, hf.keeps (fun x h => by
        simp only [copyRanks, forLoop, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by simpa [copyRanks, forLoop, Stmt.Writes] using h)
      (by simp [copyRanks, forLoop, Stmt.Reads]) (by simp [copyRanks, forLoop, Stmt.Prints])
      (by simp [copyRanks, forLoop, Stmt.Moves]), hf.live, hu⟩
  refine forLoop_wp_const N (fun k ρ => ρ.arr (a + 60) = tab N r ∧
      ρ.arr d = tab N (fun i => if i < k then r i else (σ.arr d)[i]?.getD 0)) 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) hn h1 hw
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h) ⟨hr, ?_⟩
    (fun k ρ hk ⟨hL, hP⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨hL, hP⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab hd
  · wp_simp [hi, hL, hP, hda, Ne.symm hda, getD_tab _ hk]
    refine ⟨by simpa using hk, by simpa using hk, by omega, ?_⟩
    rw [set_tab]
    refine tab_congr fun i hi' => ?_
    rw [Function.update_apply]
    by_cases h₁ : i = k
    · subst h₁; simp
    · simp only [h₁, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · rw [hP]
    exact tab_congr fun i hi => by simp [hi]

/-! ### The routine -/

/-- **The ranks of the signatures.** Allocate the list ranks `a + 35` (`n` cells) and fill them
with the shortlex ranks of the lists of `F` with the offsets `a + 3` (variables
`t + 90, …, t + 109`, arrays `a + 40, …, a + 59`); rank the pairs (`s[v]`, list rank of `v`)
into `a + 60` (arrays `a + 61, …, a + 65`); copy the ranks into `d`. -/
def rankSigs (t a s F d : ℕ) : Stmt :=
  .scope (a + 35) t <|
    .seq (listRankBody (t + 90) t (t + 1) t (a + 3) F (a + 40) (a + 35)) <|
    denseRank2Prog (t + 90) t t t s (a + 35) (a + 60) (a + 61) (a + 62) (a + 63) (a + 64)
      (a + 65) (copyRanks t a d)

/-- **The ranks of the signatures** satisfy their contract: at most `600 (n + m + 1)`
operations. -/
theorem rankSigs_wp (w t a s F d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n))
    (c : Fin n → ℕ) (σ : HState) :
    IsEdgeList X es → (∀ v, c v < n) → HasRows t a n (vals es) σ → σ.arr s = List.ofFn c →
    σ.arr F = (List.ofFn fun v => (nbrColours X c v).sort (· ≤ ·)).flatten →
    (σ.arr d).length = n → d ≠ s → d ≠ F → (∀ i, 1 ≤ i → i ≤ 3 → d ≠ a + i) →
    (∀ i, 35 ≤ i → i < 80 → d ≠ a + i ∧ s ≠ a + i ∧ F ≠ a + i ∧ a + i ∉ σ.live) →
    σ.used + 128 * (n + es.length + 1) < 2 ^ w → 4096 * (n + es.length + 1) < 2 ^ w →
    WP w (rankSigs t a s F d) (fun k τ => k ≤ 600 * (n + es.length + 1) ∧
      τ.arr d = List.ofFn (refineBy X c Finset.univ) ∧ τ.inp = σ.inp ∧
      Ext (win t 90 120) (fun B => B = d ∨ a + 35 ≤ B ∧ B < a + 80) [] 0 σ τ) σ := by
  intro hes hc hR hs hF hd hds hdF hd123 hsc hcap hw
  have hF' : σ.arr F = (sigLists X c).flatten := hF
  have hn := hR.var_n
  have h1 := hR.var_one
  have hlen : (sigLists X c).length = n := length_sigLists
  have hflat := length_flatten_sigLists (c := c) hes
  have hm : σ.var (t + 1) = (sigLists X c).flatten.length := by
    rw [hR.var_m2, length_vals, hflat]
  have hOFF : σ.arr (a + 3) = tab ((sigLists X c).length + 1) (offs (sigLists X c)) := by
    rw [hR.offs, hlen]
    exact tab_congr fun i hi => (offs_sigLists hes (by omega)).symm
  have hlive : ∀ B, a + 35 ≤ B → B < a + 80 → B ∉ σ.live := fun B h₁ h₂ => by
    have := (hsc (B - a) (by omega) (by omega)).2.2.2
    rwa [show a + (B - a) = B by omega] at this
  have hd_out : d < a + 35 ∨ a + 80 ≤ d := by
    by_contra h
    push Not at h
    exact (hsc (d - a) (by omega) (by omega)).1 (by omega)
  have hs_out : s < a + 35 ∨ a + 80 ≤ s := by
    by_contra h
    push Not at h
    exact (hsc (s - a) (by omega) (by omega)).2.1 (by omega)
  have hF_out : F < a + 35 ∨ a + 80 ≤ F := by
    by_contra h
    push Not at h
    exact (hsc (F - a) (by omega) (by omega)).2.2.1 (by omega)
  -- the array of the list ranks
  rw [rankSigs, wp_scope, hn]
  refine ⟨hlive _ le_rfl (by omega), by omega, ?_⟩
  set σ₁ := σ.alloc (a + 35) n with hσ₁
  have u₁ : σ₁.used = σ.used + n := HState.used_alloc _ (hlive _ le_rfl (by omega)) _
  have a₁ : ∀ B, B ≠ a + 35 → σ₁.arr B = σ.arr B := fun B hB => by simp [hσ₁, hB]
  rw [wp_seq]
  refine (listRankBody_wp (M := n) (ls := sigLists X c) (lt_of_mem_sigLists hc) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun B h₁ h₂ => by
      simp only [hσ₁, HState.alloc_live, List.mem_cons, not_or]
      exact ⟨by omega, hlive B (by omega) (by omega)⟩)
    (by rw [u₁, hlen, hflat]; omega) (by simp [hσ₁, hn, hlen]) (by simp [hσ₁, hm])
    (by simp [hσ₁, hn]) (by rw [a₁ _ (by omega)]; exact hOFF)
    (by rw [a₁ _ (by omega)]; exact hF') (by simp [hσ₁, hlen])).mono
    fun c₁ σ₂ ⟨hc₁, hRES, K₂, hL₂, hU₂⟩ => ?_
  rw [hlen, hflat] at hc₁
  have v₂ : ∀ x, x < t + 90 → σ₂.var x = σ.var x := fun x hx => by
    rw [K₂.var x (by omega)]; rfl
  have ar₂ : ∀ B, B ≠ a + 35 → B < a + 40 ∨ a + 59 < B → σ₂.arr B = σ.arr B :=
    fun B h₁ h₂ => by rw [K₂.arr B (by omega), a₁ B h₁]
  have hL₂' : σ₂.live = (a + 35) :: σ.live := by rw [hL₂]; rfl
  have hU₂' : σ₂.used = σ.used + n := hU₂.trans u₁
  -- the ranks of the pairs
  refine denseRank2Prog_wp (m := n) (N := n) (K₁ := n) (K₂ := n)
    (k₁ := fun i => (List.ofFn c)[i]?.getD 0) (k₂ := lsRank (sigLists X c))
    (fun i hi => ⟨hi, by rw [getD_ofFn hi]; exact hc _, lsRank_sigLists_lt hi⟩) (by omega)
    (by omega) (by omega) (by omega) (by simp)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp)
    (by rw [hU₂']; omega)
    (fun A hA => by
      rw [hL₂']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      simp only [List.mem_cons, not_or]
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by omega, hlive _ (by omega) (by omega)⟩)
    (by rw [v₂ _ (by omega), hn]) (by rw [v₂ _ (by omega), hn]) (by rw [v₂ _ (by omega), hn])
    (by rw [ar₂ s (by omega) (by omega), hs]; exact eq_tab (by simp))
    (by rw [hRES, hlen]) fun τ hτ => ?_
  have v₃ : ∀ x, x < t + 90 → τ.var x = σ.var x := fun x hx => by
    rw [hτ.keeps.var x (by unfold ScanVars; omega), v₂ x hx]
  have ar₃ : ∀ B, B < a + 35 ∨ a + 80 ≤ B → τ.arr B = σ.arr B := fun B hB => by
    rw [hτ.keeps.arr B (by omega), ar₂ B (by omega) (by omega)]
  -- the copy into `d`
  refine (copyRanks_wp (N := n) (by rw [v₃ _ (by omega), hn]) (by rw [v₃ _ (by omega), h1])
    hτ.rk (by rw [ar₃ d hd_out, hd]) (by omega) (by omega)).mono
    fun c₃ ρ ⟨hc₃, hdρ, K₃, hL₃, hU₃⟩ => ?_
  set ρ' := (ρ.free (a + 60)).free (a + 35) with hρ'
  have Kall : Keeps (fun x => t + 90 ≤ x ∧ x ≤ t + 109)
      (fun B => B = d ∨ a + 35 ≤ B ∧ B < a + 80) σ ρ' :=
    ((((((Keeps.refl σ).alloc (Or.inr ⟨le_rfl, by omega⟩) n).trans
      (K₂.mono (fun x h => by omega) fun B h => Or.inr (by omega))).trans
      (hτ.keeps.mono (fun x h => by unfold ScanVars at h; omega)
        fun B h => Or.inr (by omega))).trans
      (K₃.mono (fun x h => by simp only [win] at h; omega) fun B h => Or.inl h)).free
      (Or.inr ⟨by omega, by omega⟩)).free (Or.inr ⟨le_rfl, by omega⟩)
  have hLρ' : ρ'.live = σ.live := by simp [hρ', hL₃, hτ.live, hL₂']
  have hdρ' : ρ'.arr d = tab n (fun i => rankBy (fun x =>
      toLex ((List.ofFn c)[x]?.getD 0, lsRank (sigLists X c) x)) (List.range n) i) := by
    simp only [hρ', HState.free_arr, show d ≠ a + 35 by omega, show d ≠ a + 60 by omega,
      ↓reduceIte, hdρ]
  refine ⟨by omega, hdρ'.trans (ofFn_refineBy_eq_tab X c).symm, Kall.inp, ?_⟩
  refine ⟨fun x hx => Kall.var x (by simp only [win] at hx; omega), Kall.arr,
    by simpa using hLρ', ?_, Kall.out, Kall.tape, Kall.head⟩
  simp only [HState.used, hLρ', Nat.add_zero]
  refine usedOf_congr fun B hB => ?_
  by_cases hBd : B = d
  · subst hBd
    rw [hdρ', length_tab, hd]
  · have hB' : B < a + 35 ∨ a + 80 ≤ B := by
      by_contra h
      push Not at h
      exact hlive B h.1 h.2 hB
    rw [Kall.arr B (by omega)]

/-- The contract of the ranks of the signatures. -/
theorem rankSigs_spec : RankSigsSpec rankSigs := rankSigs_wp

end GraphLinear.Pilot
