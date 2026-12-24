import GraphLinear.Pilot.Contracts
import GraphLinear.Pilot.SortKeys
import GraphLinear.Routines.Radix

/-!
# The canonical edge list on the word RAM

`sortEdges t a k` allocates the array `L` (`a + 11`, `2 m` cells), fills it with the words of
`canonPairs Π es`, the stored edges `es` (array `a`) renamed by the numbering `Π` (array `a + 4`),
oriented as `(min, max)` and sorted lexicographically, and runs `k`. Inside the scope of `L`,
`sortEdgesBody`:

* computes `m := (2 m) / 2` into `t + 120`;
* allocates the key arrays `K₁ = a + 80` and `K₂ = a + 81` of `m` cells and fills them with
  `K₁[j] = min (Π[u_j], Π[v_j])` and `K₂[j] = max (Π[u_j], Π[v_j])` (`edgeKeyPass`);
* sorts the indices `0, …, m - 1` by `(K₁, K₂)`, keys below `n`, by two stable counting sorts
  (`Routines.radix2Prog` with the scratch variables `t + 140, …, t + 145` and the arrays
  `a + 82, …, a + 86`);
* writes `L[2 i] = K₁[s_i]` and `L[2 i + 1] = K₂[s_i]` for the sorted indices `s_i`
  (`pairOutPass`), and releases its arrays.

`sortEdges_runs` is the contract `SortEdgesSpec`: the routine spends at most
`68 m + 14 n + 42 ≤ 300 (n + m + 1)` operations, and only the variables `t + 120, …, t + 179`,
the array `L` and the scratch arrays `a + 80, …, a + 99` change.
-/

namespace GraphLinear.Pilot

open Machine Structured Routines

variable {w : ℕ}

/-- The work of `sortEdges` inside the scope of `L`: `m := (2 m) / 2` (in `t + 120`, with the
constant `2` in `t + 121`), the key arrays `K₁ = a + 80` and `K₂ = a + 81` of `m` cells, the
key pass, the radix sort of the indices and the output pass. -/
def sortEdgesBody (t a : ℕ) : Stmt :=
  .seq (.const (t + 121) 2) <| .seq (.alu .div (t + 120) (t + 1) (t + 121)) <|
  .scope (a + 80) (t + 120) <| .scope (a + 81) (t + 120) <| .seq (edgeKeyPass t a) <|
  radix2Prog (t + 140) (t + 120) t t (a + 80) (a + 81) (a + 82) (a + 83) (a + 84) (a + 85)
    (a + 86) (pairOutPass t a)

/-- **The canonical edge list**: allocate `L` (`a + 11`, `2 m` cells, `2 m` in `t + 1`), fill
it with the words of the sorted renamed oriented edges and run `k`. -/
def sortEdges (t a : ℕ) (k : Stmt) : Stmt :=
  .scope (a + 11) (t + 1) (.seq (sortEdgesBody t a) k)

/-! ### What the body may touch -/

theorem sortEdgesBody_assigns {t a x : ℕ} (h : (sortEdgesBody t a).Assigns x) :
    win t 120 180 x := by
  simp only [sortEdgesBody, edgeKeyPass, edgeKeyRound, pairOutPass, pairOutRound, forLoop,
    radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass, iotaRound, countPass, countRound,
    prefixPass, prefixRound, placePass, placeRound, Stmt.Assigns, or_false, false_or] at h
  simp only [win]
  omega

theorem sortEdgesBody_writes {t a B : ℕ} (h : (sortEdgesBody t a).Writes B) :
    B = a + 11 ∨ a + 80 ≤ B ∧ B < a + 100 := by
  simp only [sortEdgesBody, edgeKeyPass, edgeKeyRound, pairOutPass, pairOutRound, forLoop,
    radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass, iotaRound, countPass, countRound,
    prefixPass, prefixRound, placePass, placeRound, Stmt.Writes, or_false, false_or] at h
  omega

theorem sortEdgesBody_pushes {t a B : ℕ} : ¬ (sortEdgesBody t a).Pushes B := by
  simp [sortEdgesBody, edgeKeyPass, edgeKeyRound, pairOutPass, pairOutRound, forLoop,
    radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass, iotaRound, countPass, countRound,
    prefixPass, prefixRound, placePass, placeRound, Stmt.Pushes]

theorem sortEdgesBody_quiet {t a : ℕ} : ¬ (sortEdgesBody t a).Reads ∧
    ¬ (sortEdgesBody t a).Prints ∧ ¬ (sortEdgesBody t a).Moves := by
  simp [sortEdgesBody, edgeKeyPass, edgeKeyRound, pairOutPass, pairOutRound, forLoop,
    radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass, iotaRound, countPass, countRound,
    prefixPass, prefixRound, placePass, placeRound, Stmt.Reads, Stmt.Prints, Stmt.Moves]

/-! ### The body -/

/-- **The body of the canonical edge list**: `L` receives the words of `canonPairs Π es`, in at
most `66 m + 14 n + 41` operations. -/
theorem sortEdgesBody_wp {t a n : ℕ} {es : List (ℕ × ℕ)} {σ : HState}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (h0 : σ.var t = n)
    (h1 : σ.var (t + 1) = 2 * es.length) (h4 : σ.var (t + 4) = 1) (hE : σ.arr a = flat es)
    (hP4 : (σ.arr (a + 4)).length = n) (hP : ∀ x ∈ σ.arr (a + 4), x < n)
    (hL : (σ.arr (a + 11)).length = 2 * es.length)
    (hlive : ∀ i, 80 ≤ i → i < 100 → a + i ∉ σ.live)
    (hcap : σ.used + 8 * (n + es.length + 1) < 2 ^ w) (hw : 64 * (n + es.length + 1) < 2 ^ w) :
    WP w (sortEdgesBody t a) (fun c τ => c ≤ 66 * es.length + 14 * n + 41 ∧
      τ.arr (a + 11) = flat (canonPairs (arrFun (σ.arr (a + 4))) es)) σ := by
  set m := es.length with hm
  set π := arrFun (σ.arr (a + 4)) with hπ
  have hπK : ∀ e ∈ es, π e.1 < n ∧ π e.2 < n := fun e he => by
    have hmem : ∀ v < n, π v < n := fun v hv => by
      rw [hπ, arrFun_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hP _ (List.getElem_mem _)
    exact ⟨hmem _ (hes e he).1, hmem _ (hes e he).2⟩
  have hdiv : 2 * m / 2 = m := by omega
  have l80 := hlive 80 (by norm_num) (by norm_num)
  have l81 := hlive 81 (by norm_num) (by norm_num)
  wp_simp [sortEdgesBody, h1, hdiv, l80, l81, HState.used_alloc]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  set σ₂ := (((σ.setVar (t + 121) 2).setVar (t + 120) m).alloc (a + 80) m).alloc (a + 81) m
    with hσ₂
  have e4 : σ₂.arr (a + 4) = σ.arr (a + 4) := by simp [hσ₂]
  have u₂ : σ₂.used = σ.used + m + m := by
    rw [hσ₂, HState.used_alloc _ (by simp [l81]), HState.used_alloc _ (by simpa using l80)]
    simp
  refine (((edgeKeyPass_wp (n := n) (es := es) (σ := σ₂) hes (by simp [hσ₂, hm]) (by simp [hσ₂, h4])
    (by simp [hσ₂, hE]) (by simp [hσ₂, hP4]) (by simp [hσ₂, hm]) (by simp [hσ₂, hm])
    (by omega)).frame').used_frame
    (fun B _ => by simp [edgeKeyPass, edgeKeyRound, forLoop, Stmt.Pushes])).mono
    fun c₁ σ₃ ⟨⟨⟨hc₁, hK₁, hK₂⟩, hf₁⟩, hu₁⟩ => ?_
  rw [e4, ← hπ] at hK₁ hK₂
  have v₃ : ∀ x, x < t + 122 ∨ t + 130 < x → σ₃.var x = σ₂.var x := fun x hx =>
    hf₁.var x (by simp [edgeKeyPass, edgeKeyRound, forLoop, Stmt.Assigns]; omega)
  have a₃ : σ₃.arr (a + 11) = σ.arr (a + 11) := by
    rw [hf₁.arr _ (by simp [edgeKeyPass, edgeKeyRound, forLoop, Stmt.Writes])]
    simp [hσ₂]
  have hkey : ∀ i < m, i < m ∧ (canonKey π es i).1 < n ∧ (canonKey π es i).2 < n :=
    fun i hi => ⟨hi, canonKey_lt hπK hi⟩
  have l82 := hlive 82 (by norm_num) (by norm_num)
  have l83 := hlive 83 (by norm_num) (by norm_num)
  have l84 := hlive 84 (by norm_num) (by norm_num)
  have l85 := hlive 85 (by norm_num) (by norm_num)
  have l86 := hlive 86 (by norm_num) (by norm_num)
  refine radix2Prog_wp (m := m) (N := m) (K₁ := n) (K₂ := n)
    (k₁ := fun i => (canonKey π es i).1) (k₂ := fun i => (canonKey π es i).2) hkey (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (by simp) (by simp)
    (by simp) (by rw [hu₁, u₂]; omega)
    (by rw [hf₁.live, hσ₂]; simp [l82, l83, l84, l85, l86])
    (by rw [v₃ _ (by omega)]; simp [hσ₂]) (by rw [v₃ _ (by omega)]; simp [hσ₂, h0])
    (by rw [v₃ _ (by omega)]; simp [hσ₂, h0]) hK₁ hK₂ fun τ hτ => ?_
  have hb := fun i (hi : i < m) => canonKey_combine_lt hπK hi
  set S := sortIdx (fun i => (canonKey π es i).1 * n + (canonKey π es i).2) (n * n) m with hSdef
  have hSl : S.length = m := length_sortIdx hb
  have hSm : ∀ s ∈ S, s < m := fun s hs => List.mem_range.1 ((sortIdx_perm hb).mem_iff.1 hs)
  refine (pairOutPass_wp (m := m) (S := S) (k₁ := fun i => (canonKey π es i).1)
    (k₂ := fun i => (canonKey π es i).2) (σ := τ)
    (by rw [hτ.keeps.var _ (by unfold Scratch; omega), v₃ _ (by omega)]; simp [hσ₂])
    (by rw [hτ.keeps.var _ (by unfold Scratch; omega), v₃ _ (by omega)]; simp [hσ₂, h4])
    hτ.out hSl hSm (by rw [hτ.keeps.arr _ (by simp)]; exact hK₁)
    (by rw [hτ.keeps.arr _ (by simp)]; exact hK₂) (by rw [hτ.keeps.arr _ (by simp), a₃, hL])
    (by omega)).mono fun c₂ τ' ⟨hc₂, hL'⟩ => ?_
  refine ⟨by omega, ?_⟩
  simp only [HState.free_arr, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte]
  rw [hL', ← map_sortIdx_canonKey hπK]

/-! ### The contract -/

/-- **The canonical edge list** (`SortEdgesSpec`): with `n`, `2 m` and the constant `1` in the
variables `t`, `t + 1`, `t + 4`, the stored edges `es` in the array `a` and a numbering below
`n` in the array `a + 4`, `sortEdges t a` runs its continuation with the words of
`canonPairs Π es` in the new array `a + 11`, after at most `300 (n + m + 1)` operations of its
own (`68 m + 14 n + 42` in fact), having changed only the variables `t + 120, …, t + 179` and the
arrays `a + 11` and `a + 80, …, a + 99`. -/
theorem sortEdges_runs (w t a n : ℕ) (es : List (ℕ × ℕ)) :
    (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
    Runs w (sortEdges t a)
      (fun σ => σ.var t = n ∧ σ.var (t + 1) = 2 * es.length ∧ σ.var (t + 4) = 1 ∧
        σ.arr a = flat es ∧ (σ.arr (a + 4)).length = n ∧ (∀ x ∈ σ.arr (a + 4), x < n) ∧
        a + 11 ∉ σ.live ∧ (∀ i, 80 ≤ i → i < 100 → a + i ∉ σ.live) ∧
        σ.used + 128 * (n + es.length + 1) < 2 ^ w ∧ 4096 * (n + es.length + 1) < 2 ^ w)
      (fun _ => False)
      (fun σ τ => τ.arr (a + 11) = flat (canonPairs (arrFun (σ.arr (a + 4))) es) ∧
        τ.inp = σ.inp ∧
        Ext (win t 120 180) (fun B => B = a + 11 ∨ a + 80 ≤ B ∧ B < a + 100) [a + 11]
          (2 * es.length) σ τ)
      (fun _ => 300 * (n + es.length + 1)) := by
  intro hes k Q σ hQ ⟨h0, h1, h4, hE, hP4, hP, hlL, hls, hcap, hw⟩ _ hk
  have hk' := hk not_false
  rw [sortEdges, wp_scope]
  refine ⟨hlL, by omega, ?_⟩
  rw [wp_seq]
  set σ₁ := σ.alloc (a + 11) (σ.var (t + 1)) with hσ₁
  have u₁ : σ₁.used = σ.used + 2 * es.length := by rw [hσ₁, HState.used_alloc _ hlL, h1]
  refine (((sortEdgesBody_wp (n := n) (es := es) (σ := σ₁) hes (by simp [hσ₁, h0])
    (by simp [hσ₁, h1]) (by simp [hσ₁, h4]) (by simp [hσ₁, hE]) (by simp [hσ₁, hP4])
    (by simpa [hσ₁] using hP) (by simp [hσ₁, h1])
    (fun i hi₁ hi₂ => by simp only [hσ₁, HState.alloc_live, List.mem_cons, not_or];
                         exact ⟨by omega, hls i hi₁ hi₂⟩)
    (by rw [u₁]; omega) (by omega)).frame').used_frame
    fun _ _ => sortEdgesBody_pushes).mono fun c τ ⟨⟨⟨hc, hLτ⟩, hf⟩, hu⟩ => ?_
  have e : Ext (win t 120 180) (fun B => B = a + 11 ∨ a + 80 ≤ B ∧ B < a + 100) [a + 11]
      (2 * es.length) σ τ :=
    { var := fun x hx => by
        rw [hf.var x fun h => hx (sortEdgesBody_assigns h)]
        simp [hσ₁]
      arr := fun B hB => by
        rw [hf.arr B fun h => hB (sortEdgesBody_writes h)]
        simp [hσ₁, show B ≠ a + 11 from fun h => hB (Or.inl h)]
      live := by rw [hf.live]; simp [hσ₁]
      used := by rw [hu, u₁]
      out := by rw [hf.out sortEdgesBody_quiet.2.1]; simp [hσ₁]
      tape := by rw [(hf.tape sortEdgesBody_quiet.2.2).1]; simp [hσ₁]
      head := by rw [(hf.tape sortEdgesBody_quiet.2.2).2]; simp [hσ₁] }
  refine (hk' τ ⟨by simpa [hσ₁] using hLτ, by rw [hf.inp sortEdgesBody_quiet.1]; simp [hσ₁],
    e⟩).mono fun c' τ' h => ?_
  simp only [HState.free_out]
  exact hQ _ _ _ (by beta_reduce; omega) h

/-- The contract `SortEdgesSpec` of the canonical edge list. -/
theorem sortEdges_spec : SortEdgesSpec sortEdges := sortEdges_runs

end GraphLinear.Pilot
