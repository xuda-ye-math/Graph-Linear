import GraphLinear.KernelMachine.SeedNameMath
import GraphLinear.Routines.Keeps
import GraphLinear.Structured.ForLoop

/-!
# The seed names from the ranks on the machine

Three counting loops turn the ranks `rk` of the roots `0, …, m - 1` (array `1105`, `m` in
`t + 1404`) into the table of the seed names:

* `countPass`: the array `1106` receives the number `cnt rk m u` of the roots of rank `u`
  (`countPass_wp`, `7 m + 3` operations);
* `prefixPass`: the array `1107` receives the number `pre c u` of the values below `u` taken
  exactly once (`prefixPass_wp`, `7 n + 4` operations);
* `namePass`: at the vertex `xs[i]` of every root `i` whose rank is taken once, the array
  `1013` receives `pre c (rk i) + 1`, and `t + 1400` counts these roots (`namePass_wp`,
  `12 m + 4` operations); the result is `SeedNameMath.outF`.
-/

namespace GraphLinear.KernelMachine.SeedPasses

open Structured Routines SeedNameMath

variable {w : ℕ}

/-! ### The counts of the ranks -/

/-- One root `i` (in `t + 1450`): add one to the count of its rank. -/
def countBody (t a : ℕ) : Stmt :=
  .seq (.load (t + 1452) (a + 1105) (t + 1450)) <|
    .seq (.load (t + 1453) (a + 1106) (t + 1452)) <|
    .seq (.alu .add (t + 1453) (t + 1453) (t + 4)) (.store (a + 1106) (t + 1452) (t + 1453))

/-- The counts of the ranks of the roots `0, …, m - 1`. -/
def countPass (t a : ℕ) : Stmt := forLoop (t + 1450) (t + 1404) (t + 1451) (t + 4) (countBody t a)

theorem cnt_succ (rk : ℕ → ℕ) (k u : ℕ) :
    cnt rk (k + 1) u = cnt rk k u + if rk k = u then 1 else 0 := by
  simp only [cnt, List.range_succ, List.filter_append, List.length_append]
  by_cases h : rk k = u <;> simp [h]

theorem cnt_le (rk : ℕ → ℕ) (k u : ℕ) : cnt rk k u ≤ k := by
  simp only [cnt]
  exact (List.length_filter_le _ _).trans (by simp)

/-- **The counts of the ranks.** -/
theorem countPass_wp {t a n m : ℕ} {rk : ℕ → ℕ} {σ : HState}
    (hRK : σ.arr (a + 1105) = tab n rk) (hC : σ.arr (a + 1106) = tab n fun _ => 0)
    (hm : σ.var (t + 1404) = m) (h1 : σ.var (t + 4) = 1) (hmn : m ≤ n)
    (hrk : ∀ i < m, rk i < n) (hw : n + 1 < 2 ^ w) :
    WP w (countPass t a) (fun c σ' => c ≤ 7 * m + 3 ∧ σ'.arr (a + 1106) = tab n (cnt rk m) ∧
      Keeps (win t 1450 1454) (· = a + 1106) σ σ' ∧ σ'.live = σ.live ∧ σ'.used = σ.used) σ := by
  have core : WP w (countPass t a) (fun c σ' => c ≤ 7 * m + 3 ∧
      σ'.arr (a + 1106) = tab n (cnt rk m)) σ := by
    refine forLoop_wp_const m (fun k ρ => ρ.arr (a + 1105) = tab n rk ∧
        ρ.arr (a + 1106) = tab n (cnt rk k)) 4 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by simp [countBody, Stmt.Assigns]) (by simp [countBody, Stmt.Assigns])
      (by simp [countBody, Stmt.Assigns]) hm h1 (by omega) (fun k ρ v h => by simpa using h)
      (fun k ρ v h => by simpa using h) ⟨hRK, by rw [hC]; exact tab_congr fun u _ => rfl⟩
      (fun k ρ hk ⟨hR, hc⟩ hi _ h1' => ?_) (fun c ρ hc ⟨_, hc'⟩ _ _ _ _ => ⟨by omega, hc'⟩)
    have hu := hrk k hk
    have hle := cnt_le rk k (rk k)
    wp_simp [countBody, hi, h1', hR, hc, getD_tab _ (show k < n by omega), getD_tab _ hu,
      length_tab, set_tab]
    refine ⟨by omega, hu, by omega, hu, by omega, tab_congr fun u _ => ?_⟩
    rw [Function.update_apply, cnt_succ]
    by_cases h : u = rk k
    · subst h; simp
    · simp [h, Ne.symm h]
  exact ((core.frame').used_frame fun B _ => by
    simp [countPass, forLoop, countBody, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hC'⟩, hf⟩, hu⟩ => ⟨hc, hC', hf.keeps (fun x h => by
        simp only [countPass, forLoop, countBody, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by
        simp only [countPass, forLoop, countBody, Stmt.Writes, false_or, or_false] at h; exact h)
      (by simp [countPass, forLoop, countBody, Stmt.Reads])
      (by simp [countPass, forLoop, countBody, Stmt.Prints])
      (by simp [countPass, forLoop, countBody, Stmt.Moves]), hf.live, hu⟩

/-! ### The prefix counts -/

/-- One value `u` (in `t + 1461`): store the number of the values below `u` taken once, then
count `u` if it is taken once. -/
def prefixBody (t a : ℕ) : Stmt :=
  .seq (.store (a + 1107) (t + 1461) (t + 1460)) <|
    .seq (.load (t + 1463) (a + 1106) (t + 1461)) <|
    .seq (.alu .eq (t + 1464) (t + 1463) (t + 4)) (.alu .add (t + 1460) (t + 1460) (t + 1464))

/-- The prefix counts of the values `0, …, n - 1` taken once. -/
def prefixPass (t a : ℕ) : Stmt :=
  .seq (.const (t + 1460) 0) (forLoop (t + 1461) t (t + 1462) (t + 4) (prefixBody t a))

theorem pre_succ (c : ℕ → ℕ) (k : ℕ) : pre c (k + 1) = pre c k + if c k = 1 then 1 else 0 := by
  simp only [pre, List.range_succ, List.filter_append, List.length_append]
  by_cases h : c k = 1 <;> simp [h]

theorem pre_le (c : ℕ → ℕ) (k : ℕ) : pre c k ≤ k := by
  simp only [pre]
  exact (List.length_filter_le _ _).trans (by simp)

/-- **The prefix counts.** -/
theorem prefixPass_wp {t a n : ℕ} {c : ℕ → ℕ} {σ : HState}
    (hC : σ.arr (a + 1106) = tab n c) (hP : σ.arr (a + 1107) = tab n fun _ => 0)
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (hw : n + 1 < 2 ^ w) :
    WP w (prefixPass t a) (fun k σ' => k ≤ 7 * n + 4 ∧ σ'.arr (a + 1107) = tab n (pre c) ∧
      Keeps (win t 1460 1465) (· = a + 1107) σ σ' ∧ σ'.live = σ.live ∧ σ'.used = σ.used) σ := by
  have core : WP w (prefixPass t a) (fun k σ' => k ≤ 7 * n + 4 ∧
      σ'.arr (a + 1107) = tab n (pre c)) σ := by
    rw [prefixPass, wp_seq, wp_const]
    refine ⟨Nat.two_pow_pos w, ?_⟩
    refine forLoop_wp_const n (fun k ρ => ρ.arr (a + 1106) = tab n c ∧
        ρ.arr (a + 1107) = tab n (fun u => if u < k then pre c u else 0) ∧
        ρ.var (t + 1460) = pre c k) 4 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by simp [prefixBody, Stmt.Assigns]) (by simp [prefixBody, Stmt.Assigns])
      (by simp [prefixBody, Stmt.Assigns]) (by simp [hn]) (by simp [h1]) (by omega)
      (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
      ⟨by simpa using hC, by simp [hP], by simp [pre]⟩
      (fun k ρ hk ⟨hc, hp, hs⟩ hi _ h1' => ?_)
      (fun k ρ hk ⟨_, hp, _⟩ _ _ _ _ => ⟨by omega, ?_⟩)
    · have hle := pre_le c k
      wp_simp [prefixBody, hi, h1', hc, hp, hs, getD_tab _ hk, length_tab, set_tab]
      refine ⟨hk, hk, by split_ifs <;> omega, by split_ifs <;> omega, by omega,
        tab_congr fun u _ => ?_, by rw [pre_succ]⟩
      rw [Function.update_apply]
      by_cases h : u = k
      · subst h; simp
      · simp only [h, ↓reduceIte]
        by_cases h' : u < k
        · simp [h', show u < k + 1 by omega]
        · simp [h', show ¬ u < k + 1 by omega]
    · rw [hp]
      exact tab_congr fun u hu => by simp [hu]
  exact ((core.frame').used_frame fun B _ => by
    simp [prefixPass, forLoop, prefixBody, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hP'⟩, hf⟩, hu⟩ => ⟨hc, hP', hf.keeps (fun x h => by
        simp only [prefixPass, forLoop, prefixBody, Stmt.Assigns, false_or] at h
        simp only [win]; omega)
      (fun B h => by
        simp only [prefixPass, forLoop, prefixBody, Stmt.Writes, false_or, or_false] at h
        exact h)
      (by simp [prefixPass, forLoop, prefixBody, Stmt.Reads])
      (by simp [prefixPass, forLoop, prefixBody, Stmt.Prints])
      (by simp [prefixPass, forLoop, prefixBody, Stmt.Moves]), hf.live, hu⟩

/-! ### The names -/

/-- One root `i` (in `t + 1470`): if its rank `u` is taken once, store `pre c u + 1` at its
vertex and count it in `t + 1400`. -/
def nameBody (t a : ℕ) : Stmt :=
  .seq (.load (t + 1472) (a + 1105) (t + 1470)) <|
    .seq (.load (t + 1473) (a + 1106) (t + 1472)) <|
    .seq (.alu .eq (t + 1474) (t + 1473) (t + 4)) <|
    .ite (t + 1474)
      (.seq (.load (t + 1475) (a + 1103) (t + 1470)) <|
        .seq (.load (t + 1476) (a + 1107) (t + 1472)) <|
        .seq (.alu .add (t + 1476) (t + 1476) (t + 4)) <|
        .seq (.store (a + 1013) (t + 1475) (t + 1476)) (.alu .add (t + 1400) (t + 1400) (t + 4)))
      .skip

/-- The names of the roots `0, …, m - 1`. -/
def namePass (t a : ℕ) : Stmt :=
  .seq (.const (t + 1400) 0) (forLoop (t + 1470) (t + 1404) (t + 1471) (t + 4) (nameBody t a))

/-- The number of the roots `0, …, k - 1` whose rank is taken once. -/
def nseed (rk c : ℕ → ℕ) (k : ℕ) : ℕ := ((List.range k).filter fun i => c (rk i) = 1).length

theorem nseed_succ (rk c : ℕ → ℕ) (k : ℕ) :
    nseed rk c (k + 1) = nseed rk c k + if c (rk k) = 1 then 1 else 0 := by
  simp only [nseed, List.range_succ, List.filter_append, List.length_append]
  by_cases h : c (rk k) = 1 <;> simp [h]

theorem nseed_le (rk c : ℕ → ℕ) (k : ℕ) : nseed rk c k ≤ k := by
  simp only [nseed]
  exact (List.length_filter_le _ _).trans (by simp)

theorem not_mem_take_getElem {xs : List ℕ} (hnd : xs.Nodup) {k : ℕ} (hk : k < xs.length) :
    xs[k] ∉ xs.take k := by
  intro h
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
  rw [List.getElem_take] at e
  have := (hnd.getElem_inj_iff).1 e
  simp at hj
  omega

theorem outF_succ {xs : List ℕ} (hnd : xs.Nodup) (rk c : ℕ → ℕ) {k : ℕ} (hk : k < xs.length)
    (v : ℕ) : outF xs rk c (k + 1) v =
      if v = xs[k] ∧ c (rk k) = 1 then pre c (rk k) + 1 else outF xs rk c k v := by
  have htake : xs.take (k + 1) = xs.take k ++ [xs[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  by_cases hv : v = xs[k]
  · subst hv
    have hidx : xs.idxOf xs[k] = k := hnd.idxOf_getElem k hk
    have hnm := not_mem_take_getElem hnd hk
    simp only [outF, htake, List.mem_append, List.mem_singleton, or_true, true_and, hidx, hnm,
      false_and, ↓reduceIte]
  · simp only [outF, htake, List.mem_append, List.mem_singleton, hv, or_false, false_and,
      ↓reduceIte]

/-- **The names.** -/
theorem namePass_wp {t a n : ℕ} {rk c : ℕ → ℕ} {xs : List ℕ} {σ : HState}
    (hRK : σ.arr (a + 1105) = tab n rk) (hC : σ.arr (a + 1106) = tab n c)
    (hP : σ.arr (a + 1107) = tab n (pre c))
    (hV : ∀ i (h : i < xs.length), (σ.arr (a + 1103))[i]?.getD 0 = xs[i])
    (hVl : n ≤ (σ.arr (a + 1103)).length) (hO : σ.arr (a + 1013) = tab n fun _ => 0)
    (hm : σ.var (t + 1404) = xs.length) (h1 : σ.var (t + 4) = 1) (hnd : xs.Nodup)
    (hxs : ∀ x ∈ xs, x < n) (hmn : xs.length ≤ n) (hrk : ∀ i < xs.length, rk i < n)
    (hw : n + 2 < 2 ^ w) :
    WP w (namePass t a) (fun k σ' => k ≤ 12 * xs.length + 4 ∧
      σ'.arr (a + 1013) = tab n (outF xs rk c xs.length) ∧
      σ'.var (t + 1400) = nseed rk c xs.length ∧
      Keeps (fun x => x = t + 1400 ∨ t + 1470 ≤ x ∧ x < t + 1477) (· = a + 1013) σ σ' ∧
      σ'.live = σ.live ∧ σ'.used = σ.used) σ := by
  have core : WP w (namePass t a) (fun k σ' => k ≤ 12 * xs.length + 4 ∧
      σ'.arr (a + 1013) = tab n (outF xs rk c xs.length) ∧
      σ'.var (t + 1400) = nseed rk c xs.length) σ := by
    rw [namePass, wp_seq, wp_const]
    refine ⟨Nat.two_pow_pos w, ?_⟩
    refine forLoop_wp_const xs.length (fun k ρ => ρ.arr (a + 1105) = tab n rk ∧
        ρ.arr (a + 1106) = tab n c ∧ ρ.arr (a + 1107) = tab n (pre c) ∧
        ρ.arr (a + 1103) = σ.arr (a + 1103) ∧ ρ.arr (a + 1013) = tab n (outF xs rk c k) ∧
        ρ.var (t + 1400) = nseed rk c k) 9 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by simp [nameBody, Stmt.Assigns]) (by simp [nameBody, Stmt.Assigns])
      (by simp [nameBody, Stmt.Assigns]) (by simp [hm]) (by simp [h1]) (by omega)
      (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
      ⟨by simpa using hRK, by simpa using hC, by simpa using hP, by simp,
        by rw [HState.setVar_arr, hO]; exact tab_congr fun v _ => by simp [outF],
        by simp [nseed]⟩
      (fun k ρ hk ⟨hr, hc, hp, hv, ho, hs⟩ hi _ h1' => ?_)
      (fun k ρ hk ⟨_, _, _, _, ho, hs⟩ _ _ _ _ => ⟨by omega, ho, hs⟩)
    have hkn : k < n := by omega
    have hu := hrk k hk
    have hx := hxs _ (List.getElem_mem hk)
    have hpu := pre_le c (rk k)
    have hns := nseed_le rk c k
    by_cases hcc : c (rk k) = 1
    · wp_simp [nameBody, hi, h1', hr, hc, hp, hv, ho, hs, getD_tab _ hkn, getD_tab _ hu, hcc,
        hV k hk, length_tab, set_tab]
      refine ⟨hkn, hu, by omega, by omega, hu, by omega, hx, by omega, by omega,
        tab_congr fun v _ => ?_, by simp [nseed_succ, hcc]⟩
      rw [Function.update_apply, outF_succ hnd rk c hk]
      by_cases h : v = xs[k]
      · simp [h, hcc]
      · simp [h]
    · wp_simp [nameBody, hi, h1', hr, hc, hp, hv, ho, hs, getD_tab _ hkn, getD_tab _ hu, hcc,
        length_tab]
      refine ⟨hkn, hu, by omega, tab_congr fun v _ => ?_, by simp [nseed_succ, hcc]⟩
      rw [outF_succ hnd rk c hk]
      simp [hcc]
  exact ((core.frame').used_frame fun B _ => by
    simp [namePass, forLoop, nameBody, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hO', hs⟩, hf⟩, hu⟩ => ⟨hc, hO', hs, hf.keeps (fun x h => by
        simp only [namePass, forLoop, nameBody, Stmt.Assigns, or_false, false_or] at h
        omega)
      (fun B h => by
        simp only [namePass, forLoop, nameBody, Stmt.Writes, false_or, or_false] at h
        exact h)
      (by simp [namePass, forLoop, nameBody, Stmt.Reads])
      (by simp [namePass, forLoop, nameBody, Stmt.Prints])
      (by simp [namePass, forLoop, nameBody, Stmt.Moves]), hf.live, hu⟩

end GraphLinear.KernelMachine.SeedPasses
