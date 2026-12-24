import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.Functional
import GraphLinear.Routines.Keeps
import GraphLinear.Structured.ForLoop

/-!
# The kernel procedure on the machine: the first test

The stage `firstTest` of the kernel branch. Two passes over the vertices read the branch flags,
the leaf counts and the core degrees: the first counts the candidates (branch vertices with at
least `s = ℓ⁵` leaves) and takes the maximum `Δ` of the core degrees of the branch vertices,
which is the maximum degree of the kernel; the second writes the candidates in increasing order
into the array `1011` of `N*` cells. The bit of the first test is the comparison of the capped
product `capProd (n + 1) N* (1 + Δ) (3 r + 2)` with `n` (`firstTest_iff_capProd`); a factor is
multiplied in only when a division shows that the product stays at most `n`.

This module has the functional layer of the two passes: `isCand`, `dmax`, and their values on
a graph (`filter_isCand_eq_klist`, `dmax_eq_kernelMaxDegree`).
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input Structured Decomp HEGraph Kernel Routines

namespace FirstTest

/-- The candidate test on numbers, for the branch flags `fl`, the leaf counts `lc` and the
threshold `s`. -/
def isCand (fl lc : ℕ → ℕ) (s v : ℕ) : Bool := decide (fl v ≠ 0 ∧ s ≤ lc v)

/-- The maximum of `cd v` over the numbers `v < k` with `fl v ≠ 0` (zero if there is none). -/
def dmax (fl cd : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if fl k = 0 then dmax fl cd k else max (dmax fl cd k) (cd k)

theorem le_dmax (fl cd : ℕ → ℕ) : ∀ k, ∀ v < k, fl v ≠ 0 → cd v ≤ dmax fl cd k
  | 0, v, hv, _ => absurd hv (Nat.not_lt_zero v)
  | k + 1, v, hv, hf => by
    have ih := le_dmax fl cd k
    unfold dmax
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · split_ifs
      · exact ih v hv hf
      · exact (ih v hv hf).trans (le_max_left _ _)
    · simp only [hf, ↓reduceIte]
      exact le_max_right _ _

theorem dmax_cases (fl cd : ℕ → ℕ) :
    ∀ k, dmax fl cd k = 0 ∨ ∃ v < k, fl v ≠ 0 ∧ dmax fl cd k = cd v
  | 0 => Or.inl rfl
  | k + 1 => by
    unfold dmax
    split_ifs with hf
    · rcases dmax_cases fl cd k with h | ⟨v, hv, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨v, by omega, h1, h2⟩
    · rcases le_total (dmax fl cd k) (cd k) with h | h
      · exact Or.inr ⟨k, by omega, hf, max_eq_right h⟩
      · rw [max_eq_left h]
        rcases dmax_cases fl cd k with h' | ⟨v, hv, h1, h2⟩
        · exact Or.inl h'
        · exact Or.inr ⟨v, by omega, h1, h2⟩

theorem length_filter_range_succ (p : ℕ → Bool) (k : ℕ) :
    ((List.range (k + 1)).filter p).length =
      ((List.range k).filter p).length + if p k then 1 else 0 := by
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : p k <;> simp [h]

theorem filter_range_succ (p : ℕ → Bool) (k : ℕ) :
    (List.range (k + 1)).filter p = (List.range k).filter p ++ if p k then [k] else [] := by
  rw [List.range_succ, List.filter_append]
  by_cases h : p k <;> simp [h]

theorem length_filter_range_mono (p : ℕ → Bool) {k m : ℕ} (h : k ≤ m) :
    ((List.range k).filter p).length ≤ ((List.range m).filter p).length :=
  ((List.range_sublist.2 h).filter p).length_le

theorem length_filter_range_le (p : ℕ → Bool) (k : ℕ) :
    ((List.range k).filter p).length ≤ k :=
  (List.length_filter_le _ _).trans (List.length_range).le

/-! ### The values on a graph -/

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The entries of a table of the values of a function on the vertices. -/
theorem getD_ofFn (f : Fin n → ℕ) (v : ℕ) : (List.ofFn f)[v]?.getD 0 = ext0 f v := by
  unfold ext0
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The branch flags as a function on the numbers. -/
noncomputable def flOf : ℕ → ℕ := ext0 fun v => bit (v ∈ branchSet G)

theorem flOf_ne_zero_iff {v : ℕ} (hv : v < n) : flOf G v ≠ 0 ↔ (⟨v, hv⟩ : Fin n) ∈ branchSet G := by
  simp only [flOf, ext0, hv, ↓reduceDIte, ne_eq, bit_eq_zero_iff, not_not]

/-- **The maximum of the core degrees of the branch vertices is the maximum degree of the
kernel.** -/
theorem dmax_eq_kernelMaxDegree : dmax (flOf G) (ext0 (coreDeg G)) n = kernelMaxDegree G := by
  apply le_antisymm
  · rcases dmax_cases (flOf G) (ext0 (coreDeg G)) n with h | ⟨v, hv, hf, he⟩
    · rw [h]
      exact Nat.zero_le _
    · have hb := (flOf_ne_zero_iff G hv).1 hf
      let x : KVert G := ⟨⟨v, hv⟩, (kept_iff_mem_branchSet G _).2 hb⟩
      rw [he, show ext0 (coreDeg G) v = coreDeg G x.1 by simp [ext0, hv, x],
        ← kernel_degree G x]
      exact degree_le_maxDegree _ x
  · refine maxDegree_le _ fun x => ?_
    rw [kernel_degree]
    have hf : flOf G x.1.val ≠ 0 :=
      (flOf_ne_zero_iff G x.1.2).2 ((kept_iff_mem_branchSet G _).1 x.2)
    simpa [ext0] using le_dmax (flOf G) (ext0 (coreDeg G)) n x.1.val x.1.2 hf

/-- **The candidates in increasing order** are the numbers below `n` that pass the candidate
test. -/
theorem filter_isCand_eq_klist (ℓ : ℕ) :
    (List.range n).filter (isCand (flOf G) (ext0 (leafCount G)) (ℓ ^ 5)) =
      klist G (candidates G ℓ) := by
  have hinj : Function.Injective (vnum G) := fun x y h => Subtype.ext (Fin.ext h)
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 => le_antisymm h1 h2)
    (((List.pairwise_lt_range (n := n)).imp le_of_lt).filter _) ?_ ?_
  · unfold klist
    rw [List.pairwise_map]
    exact (Finset.pairwise_sort (candidates G ℓ) (· ≤ ·)).imp fun h => h
  · refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
      ((Finset.sort_nodup _ _).map hinj)).2 fun v => ?_
    simp only [List.mem_filter, List.mem_range, isCand, decide_eq_true_eq, List.mem_map,
      Finset.mem_sort, mem_candidates, leafThreshold]
    constructor
    · rintro ⟨hv, hf, hl⟩
      refine ⟨⟨⟨v, hv⟩, (kept_iff_mem_branchSet G _).2 ((flOf_ne_zero_iff G hv).1 hf)⟩, ?_, rfl⟩
      simpa [ext0, hv] using hl
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.1.2, (flOf_ne_zero_iff G x.1.2).2 ((kept_iff_mem_branchSet G _).1 x.2), ?_⟩
      simpa [ext0, vnum] using hx

theorem numCandidates_eq_length (ℓ : ℕ) :
    numCandidates G ℓ =
      ((List.range n).filter (isCand (flOf G) (ext0 (leafCount G)) (ℓ ^ 5))).length := by
  rw [filter_isCand_eq_klist, klist, List.length_map, Finset.length_sort]
  rfl

theorem numCandidates_le (ℓ : ℕ) : numCandidates G ℓ ≤ n := by
  rw [numCandidates_eq_length]
  exact length_filter_range_le _ _

theorem coreDeg_lt (v : Fin n) : coreDeg G v < n := by
  have h1 := coreDeg_le_degree G v
  have h2 := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at h2
  omega

/-! ### The first pass: the number of candidates and the maximum degree -/

variable {w : ℕ}

/-- One round of the first pass, at the vertex in the variable `t + 1223`: for a branch vertex,
count it when its leaf count (`a + 1010`) reaches the threshold in `t + 1228`, and raise the
maximum `t + 1221` to its core degree (`a + 1000`). -/
def round1 (t a : ℕ) : Stmt :=
  .seq (.load (t + 1225) (a + 1001) (t + 1223)) <|
    .ite (t + 1225)
      (.seq (.load (t + 1226) (a + 1010) (t + 1223)) <|
        .seq (.alu .lt (t + 1227) (t + 1226) (t + 1228)) <|
        .seq (.ite (t + 1227) .skip (.alu .add (t + 1220) (t + 1220) (t + 4))) <|
        .seq (.load (t + 1226) (a + 1000) (t + 1223)) <|
        .seq (.alu .lt (t + 1227) (t + 1221) (t + 1226)) <|
        .ite (t + 1227) (.alu .mul (t + 1221) (t + 1226) (t + 4)) .skip)
      .skip

/-- The first pass over the vertices `0, …, n - 1` (`n` in the variable `t`). -/
def pass1 (t a : ℕ) : Stmt := forLoop (t + 1223) t (t + 1224) (t + 4) (round1 t a)

theorem dmax_lt {fl cd : ℕ → ℕ} {n k B : ℕ} (hk : k ≤ n) (hB : 0 < B)
    (h : ∀ v < n, cd v < B) : dmax fl cd k < B := by
  rcases dmax_cases fl cd k with h' | ⟨v, hv, -, h'⟩
  · rw [h']
    exact hB
  · rw [h']
    exact h v (by omega)

theorem pass1_wp {t a n s : ℕ} {fl lc cd : ℕ → ℕ} {σ : HState}
    (hA : ∀ v < n, v < (σ.arr (a + 1001)).length ∧ v < (σ.arr (a + 1010)).length ∧
      v < (σ.arr (a + 1000)).length)
    (hfl : ∀ v < n, (σ.arr (a + 1001))[v]?.getD 0 = fl v)
    (hlc : ∀ v < n, (σ.arr (a + 1010))[v]?.getD 0 = lc v)
    (hcd : ∀ v < n, (σ.arr (a + 1000))[v]?.getD 0 = cd v) (hcdw : ∀ v < n, cd v < 2 ^ w)
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (hs : σ.var (t + 1228) = s)
    (h0 : σ.var (t + 1220) = 0) (h0' : σ.var (t + 1221) = 0) (hw : n + 1 < 2 ^ w) :
    WP w (pass1 t a) (fun c τ => c ≤ 13 * n + 3 ∧
      τ.var (t + 1220) = ((List.range n).filter (isCand fl lc s)).length ∧
      τ.var (t + 1221) = dmax fl cd n) σ := by
  refine forLoop_wp_const n (fun k ρ => (∀ X, ρ.arr X = σ.arr X) ∧ ρ.var (t + 1228) = s ∧
      ρ.var (t + 1220) = ((List.range k).filter (isCand fl lc s)).length ∧
      ρ.var (t + 1221) = dmax fl cd k) 10
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [round1, Stmt.Assigns]) (by simp [round1, Stmt.Assigns])
    (by simp [round1, Stmt.Assigns]) hn h1 hw (fun k ρ v h => by simpa using h)
    (fun k ρ v h => by simpa using h)
    ⟨fun _ => rfl, hs, by simpa using h0, by simpa [dmax] using h0'⟩
    (fun k ρ hk ⟨hA', hs', hc', hd'⟩ hi _ h1' => ?_)
    (fun c ρ hc ⟨_, _, hc', hd'⟩ _ _ _ _ => ⟨by omega, hc', hd'⟩)
  have hck := length_filter_range_le (isCand fl lc s) k
  have hdk : dmax fl cd k < 2 ^ w := dmax_lt (n := n) (by omega) (by omega) hcdw
  obtain ⟨hk1, hk2, hk3⟩ := hA k hk
  by_cases hf : fl k = 0
  · wp_simp [round1, hi, hA', hk1, hfl k hk, hf]
    refine ⟨by omega, fun _ => trivial, hs', ?_, ?_⟩
    · simp [hc', length_filter_range_succ, isCand, hf]
    · simp [hd', dmax, hf]
  · have hcw := hcdw k hk
    have hc1 : ((List.range (k + 1)).filter (isCand fl lc s)).length =
        ((List.range k).filter (isCand fl lc s)).length + if lc k < s then 0 else 1 := by
      rw [length_filter_range_succ]
      by_cases hl : lc k < s <;> simp [isCand, hf, hl]
    have hd1 : dmax fl cd (k + 1) = if dmax fl cd k < cd k then cd k else dmax fl cd k := by
      simp only [dmax, hf, ↓reduceIte]
      split_ifs with h <;> omega
    rw [hc1, hd1] at *
    by_cases hl : lc k < s <;> by_cases hm : dmax fl cd k < cd k <;>
      wp_simp [round1, hi, hA', hk1, hk2, hk3, hfl k hk, hlc k hk, hcd k hk, hf, hl, hm, hs',
        hc', hd', h1', implies_true] <;> omega

/-! ### The second pass: the list of the candidates -/

/-- One round of the second pass, at the vertex in the variable `t + 1223`: a branch vertex
whose leaf count reaches the threshold is written at the write pointer `t + 1229` of the array
`a + 1011`. -/
def round2 (t a : ℕ) : Stmt :=
  .seq (.load (t + 1225) (a + 1001) (t + 1223)) <|
    .ite (t + 1225)
      (.seq (.load (t + 1226) (a + 1010) (t + 1223)) <|
        .seq (.alu .lt (t + 1227) (t + 1226) (t + 1228)) <|
        .ite (t + 1227) .skip
          (.seq (.store (a + 1011) (t + 1229) (t + 1223))
            (.alu .add (t + 1229) (t + 1229) (t + 4))))
      .skip

/-- The second pass over the vertices `0, …, n - 1`. -/
def pass2 (t a : ℕ) : Stmt := forLoop (t + 1223) t (t + 1224) (t + 4) (round2 t a)

theorem getD_append_singleton (L : List ℕ) (v j : ℕ) :
    (L ++ [v])[j]?.getD 0 = Function.update (fun j => L[j]?.getD 0) L.length v j := by
  rw [Function.update_apply]
  split_ifs with h
  · subst h
    simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_append_right h.le, List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (by omega)]

theorem pass2_wp {t a n s : ℕ} {fl lc : ℕ → ℕ} {σ : HState}
    (hA : ∀ v < n, v < (σ.arr (a + 1001)).length ∧ v < (σ.arr (a + 1010)).length)
    (hfl : ∀ v < n, (σ.arr (a + 1001))[v]?.getD 0 = fl v)
    (hlc : ∀ v < n, (σ.arr (a + 1010))[v]?.getD 0 = lc v)
    (hZ : σ.arr (a + 1011) = List.replicate ((List.range n).filter (isCand fl lc s)).length 0)
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (hs : σ.var (t + 1228) = s)
    (h0 : σ.var (t + 1229) = 0) (hw : n + 1 < 2 ^ w) :
    WP w (pass2 t a) (fun c τ => c ≤ 10 * n + 3 ∧
      τ.arr (a + 1011) = (List.range n).filter (isCand fl lc s)) σ := by
  obtain ⟨N, hN⟩ : ∃ N, N = ((List.range n).filter (isCand fl lc s)).length := ⟨_, rfl⟩
  rw [← hN] at hZ
  refine forLoop_wp_const n (fun k ρ => (∀ X, X ≠ a + 1011 → ρ.arr X = σ.arr X) ∧
      ρ.var (t + 1228) = s ∧ ρ.var (t + 1229) = ((List.range k).filter (isCand fl lc s)).length ∧
      ρ.arr (a + 1011) = tab N fun j => ((List.range k).filter (isCand fl lc s))[j]?.getD 0) 7
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [round2, Stmt.Assigns]) (by simp [round2, Stmt.Assigns])
    (by simp [round2, Stmt.Assigns]) hn h1 hw (fun k ρ v h => by simpa using h)
    (fun k ρ v h => by simpa using h)
    ⟨fun _ _ => rfl, hs, by simpa using h0, by simpa [hZ] using replicate_eq_tab N⟩
    (fun k ρ hk ⟨hA', hs', hc', hT'⟩ hi _ h1' => ?_)
    (fun c ρ hc ⟨_, _, _, hT'⟩ _ _ _ _ => ⟨by omega, by rw [hT', hN]; exact (eq_tab rfl).symm⟩)
  obtain ⟨hk1, hk2⟩ := hA k hk
  have hle := length_filter_range_mono (isCand fl lc s) (show k + 1 ≤ n by omega)
  have hck := length_filter_range_le (isCand fl lc s) k
  rw [filter_range_succ] at hle
  have hA1 := hA' (a + 1001) (by omega)
  have hA2 := hA' (a + 1010) (by omega)
  by_cases hf : fl k = 0
  · wp_simp [round2, hi, hA1, hk1, hfl k hk, hf, hs']
    and_intros <;>
      first
      | omega
      | simp [hc', hT', filter_range_succ, isCand, hf]
  · by_cases hl : lc k < s
    · wp_simp [round2, hi, hA1, hA2, hk1, hk2, hfl k hk, hlc k hk, hf, hl, hs']
      and_intros <;>
        first
        | omega
          | simp [hc', hT', filter_range_succ, isCand, hf, not_le.2 hl]
    · have hcand : isCand fl lc s k = true := by simp [isCand, hf]; omega
      simp only [hcand, ↓reduceIte, List.length_append, List.length_singleton] at hle
      have hlt : ((List.range k).filter (isCand fl lc s)).length < N := by omega
      wp_simp [round2, hi, hA1, hA2, hk1, hk2, hfl k hk, hlc k hk, hf, hl, hc', hT', h1', hs',
        length_tab]
      and_intros <;>
        first
        | omega
        | (intro X hX; simp [hX, hA' X hX])
        | simp [filter_range_succ, hcand]
      rw [set_tab]
      exact tab_congr fun j _ => (getD_append_singleton _ k j).symm

/-! ### The third pass: the capped product -/

/-- One round of the capped product: the product in `t + 1230` is multiplied by the factor in
`t + 1231` when the quotient of `n` by the factor shows that the result stays at most `n`, and
set to `n + 1` otherwise. -/
def round3 (t : ℕ) : Stmt :=
  .seq (.alu .div (t + 1233) t (t + 1231)) <|
    .seq (.alu .lt (t + 1227) (t + 1233) (t + 1230)) <|
      .ite (t + 1227) (.alu .add (t + 1230) t (t + 4)) (.alu .mul (t + 1230) (t + 1230) (t + 1231))

/-- The capped product, with the number of factors in `t + 1232`. -/
def pass3 (t : ℕ) : Stmt := forLoop (t + 1223) (t + 1232) (t + 1224) (t + 4) (round3 t)

theorem pass3_wp {t n N b e : ℕ} {σ : HState} (hb : 1 ≤ b) (hNn : N ≤ n)
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (hB : σ.var (t + 1231) = b)
    (hP : σ.var (t + 1230) = N) (he : σ.var (t + 1232) = e) (hw : n + 1 < 2 ^ w)
    (hwe : e + 1 < 2 ^ w) :
    WP w (pass3 t) (fun c τ => c ≤ 7 * e + 3 ∧ τ.var (t + 1230) = capProd (n + 1) N b e) σ := by
  refine forLoop_wp_const e (fun k ρ => ρ.var t = n ∧ ρ.var (t + 1231) = b ∧
      ρ.var (t + 1230) = capProd (n + 1) N b k) 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [round3, Stmt.Assigns]) (by simp [round3, Stmt.Assigns])
    (by simp [round3, Stmt.Assigns]) he h1 hwe (fun k ρ v h => by simpa using h)
    (fun k ρ v h => by simpa using h) ⟨hn, hB, by simp [capProd, hP]; omega⟩
    (fun k ρ hk ⟨hn', hB', hP'⟩ hi _ h1' => ?_)
    (fun c ρ hc ⟨_, _, hP'⟩ _ _ _ _ => ⟨by omega, hP'⟩)
  have hdiv : n / b ≤ n := Nat.div_le_self n b
  by_cases hq : n / b < capProd (n + 1) N b k
  · have : n < capProd (n + 1) N b k * b := by
      by_contra h
      exact absurd ((Nat.le_div_iff_mul_le hb).2 (not_lt.1 h)) (not_le.2 hq)
    wp_simp [round3, hn', hB', hP', hq, h1', capProd]
    omega
  · have hle : capProd (n + 1) N b k * b ≤ n := (Nat.le_div_iff_mul_le hb).1 (not_lt.1 hq)
    wp_simp [round3, hn', hB', hP', hq, h1', capProd]
    omega

end FirstTest

end GraphLinear.KernelMachine
