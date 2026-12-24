import GraphLinear.Dense.CompleteAdj

/-!
# Writing the record of a component

The records are written one after the other into the array `REC` (`d + 20`) of `B` cells, from
the write pointer `p` (`v + 22`) on; the written part `W` is followed by zeros (`padArr W B`).
`recWrite` writes the record `recOf k vc' adj'` of the relabelled local instance, where
`vc' a = vc (inv a)` and `adj' a b = adj (inv a) (inv b)` are read through the inverse
labelling `inv` (array `d + 26`) from the vertex colours (`d + 60`) and the table (`d + 61`):
`k`, a placeholder, the colours, the edges row by row (`recEdgeLoop_wp`), and finally the edge
count in the placeholder (`recWrite_wp`), in at most `14 k² + 15 k + 16` operations.
-/

namespace GraphLinear.Dense.Complete

open Structured Routines

variable {w : ℕ}

/-- The written part `W` of an array of `B` cells, followed by zeros. -/
def padArr (W : List ℕ) (B : ℕ) : List ℕ := W ++ List.replicate (B - W.length) 0

theorem length_padArr {W : List ℕ} {B : ℕ} (h : W.length ≤ B) : (padArr W B).length = B := by
  simp [padArr]
  omega

/-- Writing the next cell of a padded array. -/
theorem set_padArr {W : List ℕ} {B : ℕ} (h : W.length < B) (x : ℕ) :
    (padArr W B).set W.length x = padArr (W ++ [x]) B := by
  rw [padArr, padArr, List.set_append_right _ _ (le_refl _), Nat.sub_self,
    show B - W.length = (B - (W ++ [x]).length) + 1 by simp; omega, List.replicate_succ,
    List.set_cons_zero, List.append_assoc]
  rfl

/-- Writing a cell of the written part of a padded array. -/
theorem set_padArr_left {W : List ℕ} {B i : ℕ} (hi : i < W.length) (x : ℕ) :
    (padArr W B).set i x = padArr (W.set i x) B := by
  rw [padArr, padArr, List.set_append_left _ _ hi, List.length_set]

theorem recRow_succ (m : ℕ) (adj : ℕ → ℕ → ℕ) (a : ℕ) :
    recRow (m + 1) adj a = recRow m adj a ++
      (if a < m ∧ adj a m = 1 then [[a, m]] else []) := by
  rw [recRow, recRow, List.range_succ, List.filterMap_append]
  congr 1
  split_ifs <;> simp [*]

theorem length_recRow_mono (adj : ℕ → ℕ → ℕ) (a : ℕ) {m k : ℕ} (h : m ≤ k) :
    (recRow m adj a).length ≤ (recRow k adj a).length := by
  induction k with
  | zero => rw [Nat.le_zero.1 h]
  | succ k ih =>
    rcases Nat.lt_or_ge m (k + 1) with h' | h'
    · rw [recRow_succ, List.length_append]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · rw [show m = k + 1 by omega]

theorem length_flatten_of_two {L : List (List ℕ)} (h : ∀ l ∈ L, l.length = 2) :
    L.flatten.length = 2 * L.length := by
  rw [List.length_flatten, List.map_congr_left h, List.map_const', List.sum_replicate,
    smul_eq_mul, Nat.mul_comm]

theorem length_mem_recRow {m : ℕ} {adj : ℕ → ℕ → ℕ} {a : ℕ} :
    ∀ l ∈ recRow m adj a, l.length = 2 := by
  intro l hl
  simp only [recRow, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq] at hl
  obtain ⟨b, -, -, rfl⟩ := hl
  rfl

/-- The rows `0, …, a - 1` of the edges of a record. -/
def recPre (k : ℕ) (adj : ℕ → ℕ → ℕ) (a : ℕ) : List (List ℕ) :=
  (List.range a).flatMap (recRow k adj)

theorem recPre_succ (k : ℕ) (adj : ℕ → ℕ → ℕ) (a : ℕ) :
    recPre k adj (a + 1) = recPre k adj a ++ recRow k adj a := by
  rw [recPre, recPre, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem length_recPre_mono (k : ℕ) (adj : ℕ → ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    (recPre k adj a).length ≤ (recPre k adj b).length := by
  induction b with
  | zero => rw [Nat.le_zero.1 h]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [recPre_succ, List.length_append]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · rw [show a = b + 1 by omega]

theorem length_mem_recPre {k : ℕ} {adj : ℕ → ℕ → ℕ} {a : ℕ} :
    ∀ l ∈ recPre k adj a, l.length = 2 := by
  intro l hl
  obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hl
  exact length_mem_recRow l hb

theorem recPre_self (k : ℕ) (adj : ℕ → ℕ → ℕ) : recPre k adj k = recEdges k adj := rfl

section

variable {t v d j : ℕ} {σ : HState}

/-! ### The colours -/

/-- **The colours in label order**: `REC` receives `vc (inv 0), …, vc (inv (k - 1))` after the
written part. -/
theorem recVcLoop_wp {k B : ℕ} {W : List ℕ} {vc inv : ℕ → ℕ}
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (hk : σ.var (v + 119) = k) (h1 : σ.var (t + 4) = 1)
    (hq : σ.var (v + 45) = W.length) (hR : σ.arr (d + 20) = padArr W B)
    (hV : σ.arr (d + 60) = tab k vc) (hI : σ.arr (d + 26) = tab k inv)
    (hinv : ∀ a < k, inv a < k) (hB : W.length + k ≤ B) (hw : B + 1 < 2 ^ w) :
    WP w (recVcLoop t v d) (fun c τ => (c ≤ 7 * k + 3 ∧
      τ.arr (d + 20) = padArr (W ++ (List.range k).map fun a => vc (inv a)) B ∧
      τ.var (v + 45) = W.length + k) ∧
      Keeps (fun x => win v 41 48 x ∧ x ≠ v + 46) (· = d + 20) σ τ ∧ τ.live = σ.live ∧
      τ.used = σ.used) σ := by
  refine wp_plain (s := recVcLoop t v d) (fun x => win v 41 48 x ∧ x ≠ v + 46) (· = d + 20) ?_
    (fun x hx => by
      simp only [recVcLoop, forLoop, Stmt.Assigns, false_or] at hx
      simp only [win]; omega)
    (fun B hB => by simpa [recVcLoop, forLoop, Stmt.Writes] using hB)
    (by simp [recVcLoop, forLoop, Stmt.Pushes]) (by simp [recVcLoop, forLoop, Stmt.Reads])
    (by simp [recVcLoop, forLoop, Stmt.Prints]) (by simp [recVcLoop, forLoop, Stmt.Moves])
  refine forLoop_wp_const k (fun a ρ => ρ.var (v + 45) = W.length + a ∧
      ρ.arr (d + 60) = tab k vc ∧ ρ.arr (d + 26) = tab k inv ∧
      ρ.arr (d + 20) = padArr (W ++ (List.range a).map fun a => vc (inv a)) B) 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega)
    hk h1 (by omega) (fun i ρ x h => by simpa using h) (fun i ρ x h => by simpa using h)
    ⟨by simp [hq], hV, hI, by simp [hR]⟩
    (fun a ρ ha ⟨hq', hV', hI', hR'⟩ hav _ h1' => ?_)
    (fun c ρ hc ⟨hq', _, _, hR'⟩ _ _ _ _ => ⟨by omega, hR', hq'⟩)
  have hia := hinv a ha
  have hlen : (W ++ (List.range a).map fun a => vc (inv a)).length = W.length + a := by simp
  wp_simp [hav, hI', getD_tab _ ha, hV', getD_tab _ hia, hR', hq', h1',
    show d + 20 ≠ d + 60 by omega, show d + 20 ≠ d + 26 by omega, show t ≠ v + 43 by omega]
  refine ⟨by simpa using ha, by simpa using hia, ?_, by omega, le_rfl, by omega, ?_⟩
  · rw [length_padArr (by rw [hlen]; omega)]; omega
  · rw [← hlen, set_padArr (by rw [hlen]; omega), List.range_succ, List.map_append,
      List.append_assoc]
    rfl

/-! ### The edges -/

/-- **One row of the edges**: for the label `a`, the pairs `[a, b]`, `a < b < k`, with
`adj (inv a) (inv b) = 1` are written after the written part and counted. -/
theorem recEdgeInner_wp {k B a cnt : ℕ} {W : List ℕ} {inv : ℕ → ℕ} {adj : ℕ → ℕ → ℕ}
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (ha : a < k) (hav : σ.var (v + 41) = a)
    (hbase : σ.var (v + 38) = inv a * k) (hk : σ.var (v + 119) = k) (h1 : σ.var (t + 4) = 1)
    (hq : σ.var (v + 45) = W.length) (hc : σ.var (v + 46) = cnt)
    (hR : σ.arr (d + 20) = padArr W B) (hI : σ.arr (d + 26) = tab k inv)
    (hE : σ.arr (d + 61) = tab (k * k) (fun c => adj (c / k) (c % k)))
    (hinv : ∀ a < k, inv a < k) (hadj : ∀ i j, adj i j ≤ 1)
    (hB : W.length + 2 * (recRow k (fun a b => adj (inv a) (inv b)) a).length ≤ B)
    (hw : B + k * k + cnt + 1 < 2 ^ w) :
    WP w (forLoop (v + 43) (v + 119) (v + 44) (t + 4) (recEdgeInner t v d)) (fun c τ =>
      (c ≤ 14 * k + 3 ∧
        τ.arr (d + 20) =
          padArr (W ++ (recRow k (fun a b => adj (inv a) (inv b)) a).flatten) B ∧
        τ.var (v + 45) = W.length + 2 * (recRow k (fun a b => adj (inv a) (inv b)) a).length ∧
        τ.var (v + 46) = cnt + (recRow k (fun a b => adj (inv a) (inv b)) a).length) ∧
      Keeps (fun x => win v 43 49 x) (· = d + 20) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set adj' : ℕ → ℕ → ℕ := fun a b => adj (inv a) (inv b) with hadj'
  refine wp_plain (s := forLoop (v + 43) (v + 119) (v + 44) (t + 4) (recEdgeInner t v d))
    (fun x => win v 43 49 x) (· = d + 20) ?_
    (fun x hx => by
      simp only [recEdgeInner, forLoop, Stmt.Assigns, false_or, or_false] at hx
      simp only [win]; omega)
    (fun B hB => by simpa [recEdgeInner, forLoop, Stmt.Writes] using hB)
    (by simp [recEdgeInner, forLoop, Stmt.Pushes]) (by simp [recEdgeInner, forLoop, Stmt.Reads])
    (by simp [recEdgeInner, forLoop, Stmt.Prints]) (by simp [recEdgeInner, forLoop, Stmt.Moves])
  have hia := hinv a ha
  have hk2 : k ≤ k * k := Nat.le_mul_self k
  refine forLoop_wp_const k (fun b ρ => ρ.var (v + 41) = a ∧ ρ.var (v + 38) = inv a * k ∧
      ρ.var (v + 45) = W.length + 2 * (recRow b adj' a).length ∧
      ρ.var (v + 46) = cnt + (recRow b adj' a).length ∧
      ρ.arr (d + 26) = tab k inv ∧ ρ.arr (d + 61) = tab (k * k) (fun c => adj (c / k) (c % k)) ∧
      ρ.arr (d + 20) = padArr (W ++ (recRow b adj' a).flatten) B) 11
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [recEdgeInner, Stmt.Assigns]) (by simp [recEdgeInner, Stmt.Assigns])
    (by simp [recEdgeInner, Stmt.Assigns]; omega) hk h1 (by omega)
    (fun i ρ x h => by simpa using h) (fun i ρ x h => by simpa using h)
    ⟨hav, hbase, by simp [hq, recRow], by simp [hc, recRow], hI, hE, by simp [hR, recRow]⟩
    (fun b ρ hb ⟨hav', hbase', hq', hc', hI', hE', hR'⟩ hbv _ h1' => ?_)
    (fun c ρ hc ⟨_, _, hq', hc', _, _, hR'⟩ _ _ _ _ => ⟨by omega, hR', hq', hc'⟩)
  have hle := length_recRow_mono adj' a (show b + 1 ≤ k by omega)
  have hW : (W ++ (recRow b adj' a).flatten).length = W.length + 2 * (recRow b adj' a).length := by
    rw [List.length_append, length_flatten_of_two length_mem_recRow]
  have hsucc := recRow_succ b adj' a
  by_cases hab : a < b
  · have hib := hinv b hb
    have hcell : inv a * k + inv b < k * k := by
      have := Nat.mul_le_mul_right k (show inv a + 1 ≤ k by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hkpos : 0 < k := by omega
    have e1 : (inv a * k + inv b) / k = inv a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt hib, Nat.zero_add]
    have e2 : (inv a * k + inv b) % k = inv b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hib]
    by_cases he : adj (inv a) (inv b) = 0
    · have hne : ¬ (a < b ∧ adj' a b = 1) := fun h => by simp [hadj', he] at h
      simp only [hne, ↓reduceIte, List.append_nil] at hsucc
      wp_simp [recEdgeInner, hbv, hav', hab, hI', getD_tab _ hb, hbase', hE',
        getD_tab _ hcell, e1, e2, he]
      exact ⟨by omega, by simpa using hb, by omega, by simpa using hcell, by omega,
        by rw [hq', hsucc], by rw [hc', hsucc], by rw [hR', hsucc]⟩
    · have he1 : adj (inv a) (inv b) = 1 := by have := hadj (inv a) (inv b); omega
      have hyes : a < b ∧ adj' a b = 1 := ⟨hab, he1⟩
      simp only [hyes] at hsucc
      have hlen2 : (recRow (b + 1) adj' a).length = (recRow b adj' a).length + 1 := by
        rw [hsucc, List.length_append]; rfl
      wp_simp [recEdgeInner, hbv, hav', hab, hI', getD_tab _ hb, hbase', hE',
        getD_tab _ hcell, e1, e2, he, hq', hR', hc', h1', show t ≠ v + 41 by omega,
        show t ≠ v + 43 by omega, show t ≠ v + 44 by omega]
      have hfl : (recRow (b + 1) adj' a).flatten = (recRow b adj' a).flatten ++ [a, b] := by
        rw [hsucc, List.flatten_append]; rfl
      have hB' : W.length + 2 * (recRow (b + 1) adj' a).length ≤ B := by
        have := length_recRow_mono adj' a (show b + 1 ≤ k by omega); omega
      refine ⟨by omega, by simpa using hb, by omega, by simpa using hcell, ?_, by omega, ?_,
        by omega, by omega, le_rfl, by omega, by omega, ?_⟩
      · rw [length_padArr (by omega)]; omega
      · rw [length_padArr (by omega)]; omega
      · rw [← hW, set_padArr (by omega), show (W ++ (recRow b adj' a).flatten).length + 1 =
          (W ++ (recRow b adj' a).flatten ++ [a]).length by
            simp only [List.length_append, List.length_singleton],
          set_padArr (by rw [List.length_append, List.length_singleton, hW]; omega), hfl]
        simp
  · have hne : ¬ (a < b ∧ adj' a b = 1) := fun h => hab h.1
    simp only [hne, ↓reduceIte, List.append_nil] at hsucc
    wp_simp [recEdgeInner, hbv, hav', hab]
    exact ⟨by omega, hbase', by rw [hq', hsucc], by rw [hc', hsucc], hI', hE',
      by rw [hR', hsucc]⟩

/-- **The edges of the record**, row by row, after the written part, with their number in
`v + 46`; at most `14 k² + 8 k + 3` operations. -/
theorem recEdgeLoop_wp {k B : ℕ} {W : List ℕ} {inv : ℕ → ℕ} {adj : ℕ → ℕ → ℕ}
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (hk : σ.var (v + 119) = k) (h1 : σ.var (t + 4) = 1)
    (hq : σ.var (v + 45) = W.length) (hc : σ.var (v + 46) = 0)
    (hR : σ.arr (d + 20) = padArr W B) (hI : σ.arr (d + 26) = tab k inv)
    (hE : σ.arr (d + 61) = tab (k * k) (fun c => adj (c / k) (c % k)))
    (hinv : ∀ a < k, inv a < k) (hadj : ∀ i j, adj i j ≤ 1)
    (hB : W.length + 2 * (recEdges k (fun a b => adj (inv a) (inv b))).length ≤ B)
    (hw : 2 * B + k * k + 1 < 2 ^ w) :
    WP w (recEdgeLoop t v d) (fun c τ =>
      (c ≤ 14 * (k * k) + 8 * k + 3 ∧
        τ.arr (d + 20) =
          padArr (W ++ (recEdges k (fun a b => adj (inv a) (inv b))).flatten) B ∧
        τ.var (v + 45) = W.length + 2 * (recEdges k (fun a b => adj (inv a) (inv b))).length ∧
        τ.var (v + 46) = (recEdges k (fun a b => adj (inv a) (inv b))).length) ∧
      Keeps (fun x => win v 38 49 x) (· = d + 20) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set adj' : ℕ → ℕ → ℕ := fun a b => adj (inv a) (inv b) with hadj'
  refine wp_plain (s := recEdgeLoop t v d) (fun x => win v 38 49 x) (· = d + 20) ?_
    (fun x hx => by
      simp only [recEdgeLoop, recEdgeRow, recEdgeInner, forLoop, Stmt.Assigns, false_or,
        or_false] at hx
      simp only [win]; omega)
    (fun B hB => by simpa [recEdgeLoop, recEdgeRow, recEdgeInner, forLoop, Stmt.Writes] using hB)
    (by simp [recEdgeLoop, recEdgeRow, recEdgeInner, forLoop, Stmt.Pushes])
    (by simp [recEdgeLoop, recEdgeRow, recEdgeInner, forLoop, Stmt.Reads])
    (by simp [recEdgeLoop, recEdgeRow, recEdgeInner, forLoop, Stmt.Prints])
    (by simp [recEdgeLoop, recEdgeRow, recEdgeInner, forLoop, Stmt.Moves])
  have hk2 : k ≤ k * k := Nat.le_mul_self k
  have hEk : 2 * (recEdges k adj').length ≤ B := by omega
  refine forLoop_wp_const k (fun a ρ =>
      ρ.var (v + 45) = W.length + 2 * (recPre k adj' a).length ∧
      ρ.var (v + 46) = (recPre k adj' a).length ∧
      ρ.arr (d + 26) = tab k inv ∧ ρ.arr (d + 61) = tab (k * k) (fun c => adj (c / k) (c % k)) ∧
      ρ.arr (d + 20) = padArr (W ++ (recPre k adj' a).flatten) B) (14 * k + 5)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [recEdgeRow, recEdgeInner, forLoop, Stmt.Assigns])
    (by simp [recEdgeRow, recEdgeInner, forLoop, Stmt.Assigns])
    (by simp [recEdgeRow, recEdgeInner, forLoop, Stmt.Assigns]; omega) hk h1 (by omega)
    (fun i ρ x h => by simpa using h) (fun i ρ x h => by simpa using h)
    ⟨by simp [hq, recPre], by simp [hc, recPre], hI, hE, by simp [hR, recPre]⟩
    (fun a ρ ha ⟨hq', hc', hI', hE', hR'⟩ hav hkv h1' => ?_)
    (fun c ρ hc ⟨hq', hc', _, _, hR'⟩ _ _ _ _ => ⟨by nlinarith, hR', hq', hc'⟩)
  have hia := hinv a ha
  have hia2 : inv a * k < 2 ^ w := by
    have := Nat.mul_le_mul_right k hia.le
    omega
  have hle := length_recPre_mono k adj' (show a + 1 ≤ k by omega)
  rw [recPre_succ, List.length_append] at hle
  have hpre := length_recPre_mono k adj' (show a ≤ k by omega)
  have hW : (W ++ (recPre k adj' a).flatten).length = W.length + 2 * (recPre k adj' a).length := by
    rw [List.length_append, length_flatten_of_two length_mem_recPre]
  wp_simp [recEdgeRow, hav, hI', getD_tab _ ha, hkv]
  refine ⟨by simpa using ha, hia2, ?_⟩
  have hB' : W.length + 2 * (recPre k adj' k).length ≤ B := hB
  have hrow : W.length + 2 * (recPre k adj' a).length + 2 * (recRow k adj' a).length ≤ B := by
    omega
  refine (recEdgeInner_wp (k := k) (B := B) (W := W ++ (recPre k adj' a).flatten)
    (cnt := (recPre k adj' a).length) (inv := inv) (adj := adj) hsep ha (by simp [hav])
    (by simp) (by simp [hkv])
    (by simp [h1', show t ≠ v + 34 by omega, show t ≠ v + 43 by omega])
    (by simp [hq', hW]) (by simp [hc']) (by simp [hR']) (by simp [hI']) (by simp [hE'])
    hinv hadj (by rw [hW]; exact hrow) (by omega)).mono
    fun c τ ⟨⟨hc, hR'', hq'', hc''⟩, hK, _, _⟩ => ?_
  rw [← hadj'] at hR'' hq'' hc''
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq'', hW, recPre_succ, List.length_append]; ring
  · rw [hc'', recPre_succ, List.length_append]
  · rw [hK.arr _ (by omega)]; simpa using hI'
  · rw [hK.arr _ (by omega)]; simpa using hE'
  · rw [hR'', recPre_succ, List.flatten_append, List.append_assoc]

/-! ### The record -/

/-- **The record of a component**, written from the pointer `p = |W|` on: `REC` gets the
record `recOf k vc' adj'` after `W`, `ROFF[j] := p`, and `p` moves to the end of the record; at
most `14 k² + 15 k + 16` operations. -/
theorem recWrite_wp {k B : ℕ} {W : List ℕ} {vc inv : ℕ → ℕ} {adj : ℕ → ℕ → ℕ}
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (hp : σ.var (v + 22) = W.length)
    (hj : σ.var (v + 23) = j) (hk : σ.var (v + 119) = k) (h1 : σ.var (t + 4) = 1)
    (hR : σ.arr (d + 20) = padArr W B) (hV : σ.arr (d + 60) = tab k vc)
    (hI : σ.arr (d + 26) = tab k inv)
    (hE : σ.arr (d + 61) = tab (k * k) (fun c => adj (c / k) (c % k)))
    (hjl : j < (σ.arr (d + 21)).length) (hinv : ∀ a < k, inv a < k)
    (hadj : ∀ i j, adj i j ≤ 1)
    (hB : W.length + (recOf k (fun a => vc (inv a)) (fun a b => adj (inv a) (inv b))).length ≤ B)
    (hw : 2 * B + k * k + 1 < 2 ^ w) :
    WP w (recWrite t v d) (fun c τ => (c ≤ 14 * (k * k) + 15 * k + 16 ∧
      τ.arr (d + 20) =
        padArr (W ++ recOf k (fun a => vc (inv a)) (fun a b => adj (inv a) (inv b))) B ∧
      τ.arr (d + 21) = (σ.arr (d + 21)).set j W.length ∧
      τ.var (v + 22) =
        W.length + (recOf k (fun a => vc (inv a)) (fun a b => adj (inv a) (inv b))).length) ∧
      Keeps (fun x => x = v + 22 ∨ win v 38 49 x) (fun A => A = d + 20 ∨ A = d + 21) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine wp_plain (s := recWrite t v d) (fun x => x = v + 22 ∨ win v 38 49 x)
    (fun A => A = d + 20 ∨ A = d + 21) ?_
    (fun x hx => by
      simp only [recWrite, recVcLoop, recEdgeLoop, recEdgeRow, recEdgeInner, forLoop,
        Stmt.Assigns, false_or, or_false] at hx
      simp only [win]; omega)
    (fun B hB => by
      simp only [recWrite, recVcLoop, recEdgeLoop, recEdgeRow, recEdgeInner, forLoop,
        Stmt.Writes, false_or, or_false] at hB
      omega)
    (by simp [recWrite, recVcLoop, recEdgeLoop, recEdgeRow, recEdgeInner, forLoop, Stmt.Pushes])
    (by simp [recWrite, recVcLoop, recEdgeLoop, recEdgeRow, recEdgeInner, forLoop, Stmt.Reads])
    (by simp [recWrite, recVcLoop, recEdgeLoop, recEdgeRow, recEdgeInner, forLoop, Stmt.Prints])
    (by simp [recWrite, recVcLoop, recEdgeLoop, recEdgeRow, recEdgeInner, forLoop, Stmt.Moves])
  set vc' : ℕ → ℕ := fun a => vc (inv a) with hvc'
  set adj' : ℕ → ℕ → ℕ := fun a b => adj (inv a) (inv b) with hadj'
  have hlen := length_recOf k vc' adj'
  have ht1 : t ≠ v + 41 := by omega
  have ht2 : t ≠ v + 42 := by omega
  have ht3 : t ≠ v + 43 := by omega
  have hrec : recOf k vc' adj' =
      k :: (recEdges k adj').length :: ((List.range k).map vc' ++ (recEdges k adj').flatten) :=
    rfl
  have hEl : (recEdges k adj').flatten.length = 2 * (recEdges k adj').length :=
    length_flatten_of_two fun l hl => length_mem_recPre (k := k) (a := k) l hl
  have hpad2 : ((padArr W B).set W.length k).set (W.length + 1) 0 = padArr (W ++ [k, 0]) B := by
    rw [set_padArr (by omega), show W.length + 1 = (W ++ [k]).length by simp,
      set_padArr (by simp; omega)]
    simp
  wp_simp [recWrite, hp, hk, h1, ht1, ht2, ht3, hR, Nat.mul_one, hpad2]
  refine ⟨by omega, by rw [length_padArr (by omega)]; omega, by omega,
    by rw [length_padArr (by omega)]; omega, by omega, ?_⟩
  refine (recVcLoop_wp (k := k) (B := B) (W := W ++ [k, 0]) (vc := vc) (inv := inv) hsep
    (by simp [hk]) (by simp [h1, ht1, ht2]) (by simp) (by simp) (by simp [hV])
    (by simp [hI]) hinv (by simp; omega) (by omega)).mono
    fun c₁ σ₁ ⟨⟨hc₁, hR₁, hq₁⟩, hK₁, _, _⟩ => ?_
  have hBE : (W ++ [k, 0] ++ (List.range k).map vc').length + 2 * (recEdges k adj').length ≤ B := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range]
    omega
  refine (recEdgeLoop_wp (k := k) (B := B) (W := W ++ [k, 0] ++ (List.range k).map vc')
    (inv := inv) (adj := adj) hsep
    (by rw [hK₁.var _ (by simp only [win]; omega)]; simp [hk])
    (by rw [hK₁.var _ (by simp only [win]; omega)]; simp [h1, ht1, ht2])
    (by rw [hq₁]; simp only [List.length_append, List.length_map, List.length_range])
    (by rw [hK₁.var _ (by simp only [win]; omega)]; simp)
    hR₁ (by rw [hK₁.arr _ (by omega)]; simp [hI]) (by rw [hK₁.arr _ (by omega)]; simp [hE])
    hinv hadj hBE (by omega)).mono
    fun c₂ σ₂ ⟨⟨hc₂, hR₂, hq₂, hn₂⟩, hK₂, _, _⟩ => ?_
  rw [← hadj'] at hR₂ hq₂ hn₂
  have e22 : σ₂.var (v + 22) = W.length := by
    rw [hK₂.var _ (by simp only [win]; omega), hK₁.var _ (by simp only [win]; omega)]; simp [hp]
  have e4 : σ₂.var (t + 4) = 1 := by
    rw [hK₂.var _ (by simp only [win]; omega), hK₁.var _ (by simp only [win]; omega)]
    simp [h1, ht1, ht2]
  have e23 : σ₂.var (v + 23) = j := by
    rw [hK₂.var _ (by simp only [win]; omega), hK₁.var _ (by simp only [win]; omega)]; simp [hj]
  have e21 : σ₂.arr (d + 21) = σ.arr (d + 21) := by
    rw [hK₂.arr _ (by omega), hK₁.arr _ (by omega)]; simp
  have hL2 : (W ++ [k, 0] ++ List.map vc' (List.range k) ++ (recEdges k adj').flatten).length =
      W.length + (recOf k vc' adj').length := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, hEl, hlen]
    omega
  simp only [e22, e4, e23, e21, hq₂, hn₂, hR₂, Nat.mul_one]
  refine ⟨by omega, by rw [length_padArr (by omega)]; omega, hjl, by omega, by omega, ?_, trivial,
    by simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range] at hL2 ⊢; omega⟩
  rw [set_padArr_left (by rw [hL2]; omega), hrec]
  congr 1
  rw [List.append_assoc, List.append_assoc, List.set_append_right _ _ (by omega)]
  simp

end

end GraphLinear.Dense.Complete
