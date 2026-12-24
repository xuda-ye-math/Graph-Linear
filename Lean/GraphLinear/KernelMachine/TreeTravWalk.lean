import GraphLinear.KernelMachine.TreeTravDfs
import GraphLinear.Routines.ListFamily

/-!
# The traversals of all trees on the word RAM

Two loops of the stage `treeTrav` over the vertices `v < N` (`N` in the variable `t`):

* `coreCountPass`: the number of vertices with `f v ≠ 0` or `g v ≠ 0` for the tables
  `f = a + 1000` (the core degrees) and `g = a + 1002` (the parent numbers), into `t + 2720`
  (`coreCountPass_wp`, `8 N + 4` operations);
* `walk`: for every `v`, the offset `OFF[v] := pos` (`OFF = a + 1032`) and, when `cf v ≠ 0`
  (`cf = a + 1000`), the walk `dfs` of the tree at `v`; finally `OFF[N] := pos`. The array
  `TR = a + 1033` receives the concatenation of the family `fam cf Tr N` and `OFF` its offsets
  (`walk_wp`, `6 N + 24 T + 5` operations for the total length `T`).
-/

namespace GraphLinear.KernelMachine.TreeTrav

open Structured Routines

variable {w : ℕ}

/-! ### Counting -/

/-- One round of the count for the vertex in `t + 2721`. -/
def coreCountRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 2723) (a + 1000) (t + 2721)) <| .seq (.load (t + 2724) (a + 1002) (t + 2721)) <|
  .ite (t + 2723) (.alu .add (t + 2720) (t + 2720) (t + 4))
    (.ite (t + 2724) (.alu .add (t + 2720) (t + 2720) (t + 4)) .skip)

/-- The count of the vertices with `f v ≠ 0` or `g v ≠ 0`, into `t + 2720`. -/
def coreCountPass (t a : ℕ) : Stmt :=
  .seq (.const (t + 2720) 0) (forLoop (t + 2721) t (t + 2722) (t + 4) (coreCountRound t a))

/-- The number of `i < k` with `f i ≠ 0` or `g i ≠ 0`. -/
def countOf (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if f i ≠ 0 ∨ g i ≠ 0 then 1 else 0

theorem countOf_le (f g : ℕ → ℕ) (k : ℕ) : countOf f g k ≤ k := by
  unfold countOf
  calc _ ≤ ∑ _i ∈ Finset.range k, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = k := by simp

/-- **The count**: in `8 N + 4` operations. -/
theorem coreCountPass_wp {t a N : ℕ} {f g : ℕ → ℕ} {σ : HState} (hN : σ.var t = N)
    (h1 : σ.var (t + 4) = 1) (hf : σ.arr (a + 1000) = tab N f) (hg : σ.arr (a + 1002) = tab N g)
    (hw : N + 1 < 2 ^ w) :
    WP w (coreCountPass t a) (fun c τ => c ≤ 8 * N + 4 ∧ τ.var (t + 2720) = countOf f g N) σ := by
  rw [coreCountPass, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp_const N (fun k ρ => ρ.var (t + 2720) = countOf f g k ∧
      ρ.arr (a + 1000) = tab N f ∧ ρ.arr (a + 1002) = tab N g) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [coreCountRound, Stmt.Assigns]) (by simp [coreCountRound, Stmt.Assigns])
    (by simp [coreCountRound, Stmt.Assigns]) (by simp [hN]) (by simp [h1]) hw
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨by simp [countOf], by simp [hf], by simp [hg]⟩
    (fun k ρ hk ⟨hT, hF, hG⟩ hc _ hone => ?_) (fun c ρ hc ⟨hT, _, _⟩ _ _ _ _ => ⟨by omega, hT⟩)
  have hk' : countOf f g k ≤ k := countOf_le f g k
  have hs : countOf f g (k + 1) = countOf f g k + if f k ≠ 0 ∨ g k ≠ 0 then 1 else 0 :=
    Finset.sum_range_succ _ _
  wp_simp [coreCountRound, hc, hF, hG, getD_tab _ hk, hone, hT, length_tab]
  refine ⟨by omega, by omega, ?_⟩
  by_cases hfk : f k = 0
  · by_cases hgk : g k = 0
    · simp [hfk, hgk, hs]
    · simp [hfk, hgk, hs]
      omega
  · simp [hfk, hs]
    omega

/-! ### The walk over all vertices -/

/-- The family of the traversals: `Tr v` at the vertices with `cf v ≠ 0`, empty elsewhere. -/
def fam (cf : ℕ → ℕ) (Tr : ℕ → List ℕ) (N : ℕ) : List (List ℕ) :=
  (List.range N).map fun v => if cf v ≠ 0 then Tr v else []

/-- One round of the walk for the vertex `v` in `t + 2741`: `OFF[v] := pos`, and the walk of
the tree at `v` when `cf v ≠ 0`. -/
def mainRound (t a : ℕ) : Stmt :=
  .seq (.store (a + 1032) (t + 2741) (t + 2740)) <|
  .seq (.load (t + 2743) (a + 1000) (t + 2741)) <| .ite (t + 2743) (dfs t a) .skip

/-- **The walk**: the traversals of the trees at the vertices with `cf v ≠ 0`, written one after
the other into `TR`, with their offsets in `OFF`. -/
def walk (t a : ℕ) : Stmt :=
  .seq (.const (t + 2740) 0) <| .seq (forLoop (t + 2741) t (t + 2742) (t + 4) (mainRound t a)) <|
  .store (a + 1032) t (t + 2740)

theorem take_succ_flatten {L : List (List ℕ)} {k : ℕ} (hk : k < L.length) :
    (L.take (k + 1)).flatten = (L.take k).flatten ++ L[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatten_append,
    List.flatten_singleton]

theorem offs_eq (L : List (List ℕ)) (k : ℕ) : offs L k = (L.take k).flatten.length := by
  rw [offs, List.length_flatten, List.map_take]

theorem length_flatten_fam (cf : ℕ → ℕ) (Tr : ℕ → List ℕ) :
    ∀ N, (fam cf Tr N).flatten.length =
      ∑ v ∈ Finset.range N, (if cf v ≠ 0 then Tr v else []).length
  | 0 => by simp [fam]
  | N + 1 => by
    rw [fam, List.range_succ, List.map_append, List.flatten_append, List.length_append,
      ← fam, length_flatten_fam cf Tr N, Finset.sum_range_succ]
    simp

theorem walk_assigns {t a x : ℕ} (h : (walk t a).Assigns x) : t + 2740 ≤ x ∧ x < t + 2760 := by
  simp only [walk, mainRound, dfs, popRound, pushLoop, pushRound, forLoop, Stmt.Assigns,
    false_or, or_false] at h
  omega

theorem walk_writes {t a B : ℕ} (h : (walk t a).Writes B) :
    B = a + 1032 ∨ B = a + 1033 ∨ B = a + 1105 := by
  simp only [walk, mainRound, dfs, popRound, pushLoop, pushRound, forLoop, Stmt.Writes,
    false_or, or_false] at h
  omega

theorem length_fam (cf : ℕ → ℕ) (Tr : ℕ → List ℕ) (N : ℕ) : (fam cf Tr N).length = N := by
  simp [fam]

theorem getElem_fam {cf : ℕ → ℕ} {Tr : ℕ → List ℕ} {N k : ℕ} (hk : k < (fam cf Tr N).length) :
    (fam cf Tr N)[k] = if cf k ≠ 0 then Tr k else [] := by
  simp [fam]

theorem offs_le_length (L : List (List ℕ)) (k : ℕ) : offs L k ≤ L.flatten.length := by
  rw [offs_eq]
  conv_rhs => rw [← List.take_append_drop k L, List.flatten_append, List.length_append]
  omega

/-- **The walk of all trees**: `TR` receives the concatenation of the traversals `Tr v` at the
vertices with `cf v ≠ 0` and `OFF` their offsets, in `6 N + 24 T + 5` operations for the total
length `T`. -/
theorem walk_wp {t a N T : ℕ} {Tr ks : ℕ → List ℕ} {cf : ℕ → ℕ} {σ : HState}
    (hTr : ∀ u < N, Tr u = u :: (ks u).flatMap Tr) (hks : ∀ u < N, ∀ x ∈ ks u, x < N)
    (hlen : ∀ v < N, (Tr v).length ≤ N)
    (hB : Blocks (σ.arr (a + 1103)) (σ.arr (a + 1104)) ks N)
    (hOl : (σ.arr (a + 1104)).length ≤ N)
    (hN : σ.var t = N) (h1 : σ.var (t + 4) = 1) (hcf : σ.arr (a + 1000) = tab N cf)
    (hT : (fam cf Tr N).flatten.length = T) (hTR : σ.arr (a + 1033) = List.replicate T 0)
    (hOFF : (σ.arr (a + 1032)).length = N + 1) (hS : (σ.arr (a + 1105)).length = N)
    (hw : 2 * N + T + 2 < 2 ^ w) :
    WP w (walk t a) (fun c τ => c ≤ 6 * N + 24 * T + 5 ∧
      τ.arr (a + 1033) = (fam cf Tr N).flatten ∧
      τ.arr (a + 1032) = tab (N + 1) (offs (fam cf Tr N))) σ := by
  set L := fam cf Tr N with hL
  have hLl : L.length = N := length_fam cf Tr N
  set C₀ := σ.arr (a + 1103) with hC₀
  set O₀ := σ.arr (a + 1104) with hO₀
  set F₀ := σ.arr (a + 1032) with hF₀
  have hoffT : ∀ k, offs L k ≤ T := fun k => hT ▸ offs_le_length L k
  rw [walk, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  refine forLoop_wp N (fun k ρ => ρ.var (t + 2740) = offs L k ∧
      ρ.arr (a + 1033) = (L.take k).flatten ++ List.replicate (T - offs L k) 0 ∧
      ρ.arr (a + 1032) = tab (N + 1) (fun i => if i < k then offs L i else F₀[i]?.getD 0) ∧
      (ρ.arr (a + 1105)).length = N ∧ ρ.arr (a + 1000) = tab N cf ∧ ρ.arr (a + 1103) = C₀ ∧
      ρ.arr (a + 1104) = O₀) (fun k => 3 + 24 * (if cf k ≠ 0 then Tr k else []).length)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [mainRound, dfs, popRound, pushLoop, pushRound, forLoop, Stmt.Assigns])
    (by simp [mainRound, dfs, popRound, pushLoop, pushRound, forLoop, Stmt.Assigns])
    (by simp [mainRound, dfs, popRound, pushLoop, pushRound, forLoop, Stmt.Assigns])
    (by simp [hN]) (by simp [h1]) (by omega)
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨by simp [offs], by simp [hTR, offs], (eq_tab hOFF).trans (tab_congr fun i _ => by simp),
      by simp [hS], by simp [hcf], rfl, rfl⟩
    (fun k ρ hk ⟨hpos, hTRk, hOFk, hSk, hCF, hC, hO⟩ hc _ hone => ?_)
    (fun c ρ hc ⟨hpos, hTRk, hOFk, _, _, _, _⟩ hi _ hlim hone => ?_)
  · have hkL : k < L.length := by omega
    have hLk : L[k] = if cf k ≠ 0 then Tr k else [] := getElem_fam hkL
    have hoff1 : offs L (k + 1) = offs L k + L[k].length := by
      rw [offs_eq, offs_eq, take_succ_flatten hkL, List.length_append]
    have hO1 := hoffT (k + 1)
    have hset : (ρ.arr (a + 1032)).set k (offs L k) =
        tab (N + 1) (fun i => if i < k + 1 then offs L i else F₀[i]?.getD 0) := by
      rw [hOFk, set_tab]
      refine tab_congr fun i _ => ?_
      rw [Function.update_apply]
      split_ifs <;> first | rfl | omega | (subst_vars; rfl)
    wp_simp [mainRound, hc, hpos, hCF, getD_tab _ hk, length_tab, hset]
    refine ⟨by rw [hOFk]; simp; omega, hk, ?_⟩
    by_cases hck : cf k = 0
    · have hLk0 : L[k] = [] := by rw [hLk]; simp [hck]
      rw [hLk0, List.length_nil, Nat.add_zero] at hoff1
      simp only [hck, ↓reduceIte]
      refine ⟨by omega, hoff1.symm, ?_, hSk, hC, hO⟩
      rw [hTRk, take_succ_flatten hkL, hLk0, List.append_nil, hoff1]
      simp
    · have hLk1 : L[k] = Tr k := by rw [hLk]; simp [hck]
      rw [hLk1] at hoff1
      simp only [hck, ↓reduceIte]
      have nW : ∀ B, B ≠ a + 1033 → B ≠ a + 1105 → ¬ (dfs t a).Writes B := fun B h₁ h₂ h => by
        simp only [dfs, popRound, pushLoop, pushRound, forLoop, Stmt.Writes, false_or,
          or_false] at h
        omega
      refine ((dfs_wp (N := N) (v := k) (P := (L.take k).flatten) (m := T - offs L k) hTr hks
        (hlen k hk) hk (by simpa [hC, hO] using hB) (by simpa [hO] using hOl) (by simp [hc])
        (by simp [hone]) (by simp [hpos, offs_eq]) (by simp [hTRk, offs_eq]) (by omega)
        (by simpa using hSk) (by rw [← offs_eq]; omega)).frame').mono
        fun c τ ⟨⟨hc', hp', hTR', hS'⟩, hf⟩ => ?_
      refine ⟨by simp only [not_false_eq_true, ↓reduceIte]; omega,
        by rw [hp', ← offs_eq, hoff1], ?_, ?_, hS', ?_, ?_, ?_⟩
      · rw [hTR', take_succ_flatten hkL, hLk1, hoff1, Nat.sub_sub]
      · rw [hf.arr _ (nW _ (by omega) (by omega))]
        simp
      · rw [hf.arr _ (nW _ (by omega) (by omega))]
        simp [hCF]
      · rw [hf.arr _ (nW _ (by omega) (by omega))]
        simp [hC]
      · rw [hf.arr _ (nW _ (by omega) (by omega))]
        simp [hO]
  · have hoffN : offs L N = T := by
      rw [offs_eq, List.take_of_length_le (by omega), hT]
    have hsum : ∑ k ∈ Finset.range N, (3 + 24 * (if cf k ≠ 0 then Tr k else []).length + 3) =
        6 * N + 24 * T := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← length_flatten_fam, hT]
      simp
      ring
    have hset : (ρ.arr (a + 1032)).set N (offs L N) = tab (N + 1) (offs L) := by
      rw [hOFk, set_tab]
      refine tab_congr fun i hi => ?_
      rw [Function.update_apply]
      split_ifs <;> first | rfl | omega | (subst_vars; rfl)
    wp_simp [hlim, hpos, hset]
    refine ⟨by rw [hOFk]; simp, by omega, ?_⟩
    rw [hTRk, List.take_of_length_le (by omega), hoffN, Nat.sub_self, List.replicate_zero,
      List.append_nil]

end GraphLinear.KernelMachine.TreeTrav
