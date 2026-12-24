import GraphLinear.Renew.Rows
import GraphLinear.Naming.Prefix

/-!
# One send: steps R3 to R5 of lem::renew

The data of one send (`Sending`: the batch, the receivers and the one-bit conditional bounds on
the pairs between them) and the conditional bounds for the row of one receiver, given all the
bits outside the row: the row is good with weight at least `(d s / 8)^k / (2 k!)`
(`row_good_condGE`, step R3), good with a prescribed word with weight at most `(4 d 2^(-r))^k`
(`row_word_condLE`, step R4), and successful (a nonempty word that differs from the words of a
set of at most `2^r'` representatives) with weight at least `(d s)^k / 1024`
(`row_succ_condGE`, step R5). Here `s = 2^(-h)` and `d = dAux`.
-/

namespace GraphLinear

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

namespace Naming

open Trials Trials.Row Real

variable {n : ℕ}

/-- **The data of one send** (def::batch, def::reservoir, hypotheses of lem::renew): the
receivers `U`, the batch `S` of ordered sender cells at `(h, r)` with `s N ≤ |S| ≤ 2 s N`,
`s = 2^(-h)`, and cells of at most `2^(-r) N` senders, at least `N / 32` and at most `N`
receivers, and a weight `v` on the bit vectors with the conditional one-bit bounds
`[d/(4N), 4d/N]` on the pairs between receivers and senders. Only `h ≥ 24` and `N ≥ 4 d` are
needed of "`h ≥ h₀`" and "`N` large". -/
structure Sending (N h r : ℕ) (U : Finset (Fin n)) (S : Cells n)
    (v : (Pair n → Bool) → ℝ) : Prop where
  /-- def::reservoir: the one-bit conditional bounds on the pairs between `U` and `S`. -/
  bdd : CondBdd (blockBits (crossBlock U (verts S))) v ((dAux : ℝ) / (4 * N)) (4 * dAux / N)
  /-- The sender cells are pairwise disjoint. -/
  disjoint : S.Pairwise Disjoint
  /-- The receivers are not senders. -/
  apart : Disjoint U (verts S)
  /-- `|S| ≥ 2^(-h) N`. -/
  lower : N ≤ 2 ^ h * size S
  /-- `|S| ≤ 2 · 2^(-h) N`. -/
  upper : 2 ^ h * size S ≤ 2 * N
  /-- Every sender cell has at most `2^(-r) N` vertices. -/
  cell : ∀ C ∈ S, 2 ^ r * #C ≤ N
  /-- At least `N / 32` receivers. -/
  recv : N ≤ 32 * #U
  /-- At most `N` receivers (`U ⊆ W`, `|W| ≤ N`). -/
  recv_le : #U ≤ N
  /-- `N ≥ 4 d`: the upper rate `4d/N` is at most one. -/
  large : 4 * dAux ≤ N
  /-- `h ≥ 24` (in the procedure `h ≥ h₀ = 40`). -/
  hh : 24 ≤ h
  /-- `r ≥ h + 1`. -/
  hr : h + 1 ≤ r

/-- lem::renew, step R5, the event of a successful row for a set `Rep` of representatives:
the word of `y` is not empty and differs from the words of the representatives. -/
def RowSucc (F : Graph n) (S : Cells n) (Rep : Finset (Fin n)) (y : Fin n) :
    Set (Pair n → Bool) :=
  {x | word (seen F x) S y ≠ [] ∧ ∀ z ∈ Rep, word (seen F x) S z ≠ word (seen F x) S y}

theorem Renew.dAux_cast : (dAux : ℝ) = 2 ^ 20 := by norm_num [dAux]

theorem Sending.pos {N h r : ℕ} {U : Finset (Fin n)} {S : Cells n} {v : (Pair n → Bool) → ℝ}
    (hs : Sending N h r U S v) : 0 < N :=
  lt_of_lt_of_le (by norm_num [dAux]) hs.large

theorem Sending.not_mem {N h r : ℕ} {U : Finset (Fin n)} {S : Cells n}
    {v : (Pair n → Bool) → ℝ} (hs : Sending N h r U S v) {y : Fin n} (hy : y ∈ U) :
    y ∉ verts S :=
  Finset.disjoint_left.1 hs.apart hy

/-- The row of a receiver has one position for each sender of the batch. -/
theorem Sending.card_row {N h r : ℕ} {U : Finset (Fin n)} {S : Cells n}
    {v : (Pair n → Bool) → ℝ} (hs : Sending N h r U S v) {y : Fin n} (hy : y ∈ U) :
    #(rowOf (verts S) y) = size S := by
  rw [card_rowOf (hs.not_mem hy)]
  exact card_groupUnion hs.disjoint

/-- Every cell of a row has at most `⌊2^(-r) N⌋` positions. -/
theorem Sending.row_cell_le {N h r : ℕ} {U : Finset (Fin n)} {S : Cells n}
    {v : (Pair n → Bool) → ℝ} (hs : Sending N h r U S v) (y : Fin n) (i : ℕ) :
    #((rowOf (verts S) y).filter fun e => cellOf S y e = i) ≤ N / 2 ^ r := by
  refine (card_row_cell_le S y i).trans ?_
  by_cases hi : i < S.length
  · rw [Renew.getD_cells_lt S hi, Nat.le_div_iff_mul_le (by positivity), mul_comm]
    exact hs.cell _ (List.getElem_mem hi)
  · rw [Renew.getD_cells_ge S (not_lt.1 hi)]
    simp

/-- The event of a successful row of `b` does not depend on the row of another receiver `a`
that is not a representative. -/
theorem succ_detBy_compl (F : Graph n) {S : Cells n} {Rep : Finset (Fin n)} {a b : Fin n}
    (hb : b ∉ verts S) (hba : b ≠ a) (hRep : ∀ z ∈ Rep, z ∉ verts S ∧ z ≠ a) :
    DetBy (↑(rowOf (verts S) a) : Set (Pair n))ᶜ (· ∈ RowSucc F S Rep b) := by
  intro x x' hxx
  have h1 : word (seen F x) S b = word (seen F x') S b := word_detBy_compl F hb hba x x' hxx
  have h2 : ∀ z ∈ Rep, word (seen F x) S z = word (seen F x') S z := fun z hz =>
    word_detBy_compl F (hRep z hz).1 (hRep z hz).2 x x' hxx
  apply propext
  constructor
  · rintro ⟨h3, h4⟩
    refine ⟨by rw [← h1]; exact h3, fun z hz => ?_⟩
    rw [← h1, ← h2 z hz]
    exact h4 z hz
  · rintro ⟨h3, h4⟩
    refine ⟨by rw [h1]; exact h3, fun z hz => ?_⟩
    rw [h1, h2 z hz]
    exact h4 z hz

/-- **lem::renew, step R3** ("even given every other receiver row, its probability of being
good is at least `((sN/2)^k / k!) (d/(4N))^k (1 - 4d/N)^(2sN)`"): given all the bits outside
the row of the receiver `y`, the row is good with conditional weight at least
`(d s / 8)^k / (2 k!)`, provided `2 (k - 1) 2^(-r) ≤ 2^(-h)` (at most half of the positions
lie in `k - 1` cells). For `k = 1, 2` this is at least `(d s)^k / 512`; for `k = 128`,
`h = 40` it is `1000 η`. -/
theorem row_good_condGE {N h r : ℕ} {U : Finset (Fin n)} {S : Cells n}
    {v : (Pair n → Bool) → ℝ} (hs : Sending N h r U S v) {k : ℕ}
    (hkr : 2 * (k - 1) * 2 ^ h ≤ 2 ^ r) {y : Fin n} (hy : y ∈ U) :
    CondGE (rowOf (verts S) y) v (rowGood S y k)
      (((dAux : ℝ) / (8 * 2 ^ h)) ^ k / (2 * (k.factorial : ℝ))) := by
  have hw := hs.bdd.1
  have hN0 := hs.pos
  have hcard := hs.card_row hy
  have hk' : 2 * (k - 1) * (N / 2 ^ r) ≤ #(rowOf (verts S) y) := by
    rw [hcard]
    have h1 : 2 * (k - 1) * (N / 2 ^ r) * 2 ^ h ≤ size S * 2 ^ h := by
      calc 2 * (k - 1) * (N / 2 ^ r) * 2 ^ h = (2 * (k - 1) * 2 ^ h) * (N / 2 ^ r) := by ring
        _ ≤ 2 ^ r * (N / 2 ^ r) := Nat.mul_le_mul_right _ hkr
        _ ≤ N := Nat.mul_div_le N (2 ^ r)
        _ ≤ 2 ^ h * size S := hs.lower
        _ = size S * 2 ^ h := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hd : (dAux : ℝ) = 2 ^ 20 := Renew.dAux_cast
  have hlo : (0 : ℝ) ≤ (dAux : ℝ) / (4 * N) := by positivity
  have hhi0 : (0 : ℝ) ≤ 4 * (dAux : ℝ) / N := by positivity
  have hhi : 4 * (dAux : ℝ) / N ≤ 1 := by
    rw [div_le_one hNr]
    exact_mod_cast hs.large
  have h1 := Row.good_condGE hs.bdd hlo hhi0 hhi (rowOf_subset_block hy) (cellOf S y)
    (N / 2 ^ r) (hs.row_cell_le y) k hk'
  refine h1.mono_bound hw ?_
  rw [hcard]
  have hσ1 : (N : ℝ) ≤ (2 : ℝ) ^ h * (size S : ℝ) := by exact_mod_cast hs.lower
  have hσ2 : (2 : ℝ) ^ h * (size S : ℝ) ≤ 2 * N := by exact_mod_cast hs.upper
  have hP24 : (2 : ℝ) ^ 24 ≤ (2 : ℝ) ^ h := pow_le_pow_right₀ (by norm_num) hs.hh
  have hσ0 : (0 : ℝ) ≤ (size S : ℝ) := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
  have ha : (dAux : ℝ) / (8 * 2 ^ h) ≤ (size S : ℝ) / 2 * ((dAux : ℝ) / (4 * N)) := by
    rw [hd, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hb : (1 : ℝ) / 2 ≤ 1 - (size S : ℝ) * (4 * (dAux : ℝ) / N) := by
    have h5 : (size S : ℝ) * 2 ^ 24 ≤ (size S : ℝ) * 2 ^ h :=
      mul_le_mul_of_nonneg_left hP24 hσ0
    have h6 : (size S : ℝ) * (4 * (dAux : ℝ) / N) ≤ 1 / 2 := by
      rw [hd, ← mul_div_assoc, div_le_iff₀ hNr]
      nlinarith
    linarith
  have hA : ((dAux : ℝ) / (8 * 2 ^ h)) ^ k ≤
      ((size S : ℝ) / 2) ^ k * ((dAux : ℝ) / (4 * N)) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ha k
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  calc ((dAux : ℝ) / (8 * 2 ^ h)) ^ k / (2 * (k.factorial : ℝ))
      = ((dAux : ℝ) / (8 * 2 ^ h)) ^ k / (k.factorial : ℝ) * (1 / 2) := by ring
    _ ≤ (((size S : ℝ) / 2) ^ k * ((dAux : ℝ) / (4 * N)) ^ k) / (k.factorial : ℝ) *
          (1 - (size S : ℝ) * (4 * (dAux : ℝ) / N)) := by
        refine mul_le_mul (div_le_div_of_nonneg_right hA hf.le) hb (by norm_num) ?_
        exact div_nonneg (by positivity) hf.le
    _ = ((size S : ℝ) / 2) ^ k / (k.factorial : ℝ) * ((dAux : ℝ) / (4 * N)) ^ k *
          (1 - (size S : ℝ) * (4 * (dAux : ℝ) / N)) := by ring

/-- **lem::renew, step R4** ("for any prescribed word, the probability of a good row giving
it is at most `(4 d β)^k`"): given all the bits outside the row of `y`, the row is good and
the word of `y` is a prescribed word (a function of the bits outside the row, for example the
word of another receiver, or the empty word) with conditional weight at most
`(4 d 2^(-r))^k`. -/
theorem row_word_condLE {N h r : ℕ} {U : Finset (Fin n)} {S : Cells n}
    {v : (Pair n → Bool) → ℝ} (hs : Sending N h r U S v) (F : Graph n) (k : ℕ) {y : Fin n}
    (hy : y ∈ U) (tgt : (Pair n → Bool) → List ℕ)
    (htgt : DetBy (↑(rowOf (verts S) y) : Set (Pair n))ᶜ tgt) :
    CondLE (rowOf (verts S) y) v {x | x ∈ rowGood S y k ∧ word (seen F x) S y = tgt x}
      ((4 * (dAux : ℝ) / 2 ^ r) ^ k) := by
  have hw := hs.bdd.1
  have hN0 := hs.pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hyS := hs.not_mem hy
  have hhi0 : (0 : ℝ) ≤ 4 * (dAux : ℝ) / N := by positivity
  have htgt' : DetBy (↑(rowOf (verts S) y) : Set (Pair n))ᶜ (fun x i => (tgt x).count i) :=
    htgt.comp (fun l i => l.count i)
  have h1 := Row.good_cnt_condLE hs.bdd hhi0 (rowOf_subset_block hy) (cellOf S y) (toBits F)
    (N / 2 ^ r) (hs.row_cell_le y) k (fun x i => (tgt x).count i) htgt'
  refine (h1.mono hw ?_).mono_bound hw ?_
  · rintro x ⟨hg, hword⟩
    refine ⟨hg, ?_⟩
    show cnt (rowOf (verts S) y) (cellOf S y) (toBits F) x = fun i => (tgt x).count i
    rw [cnt_row_eq_count hs.disjoint hyS, hword]
  · refine pow_le_pow_left₀ (by positivity) ?_ k
    have hB : ((N / 2 ^ r : ℕ) : ℝ) ≤ (N : ℝ) / 2 ^ r := by
      have h2 := Nat.cast_div_le (α := ℝ) (m := N) (n := 2 ^ r)
      simpa using h2
    calc ((N / 2 ^ r : ℕ) : ℝ) * (4 * (dAux : ℝ) / N)
        ≤ (N : ℝ) / 2 ^ r * (4 * (dAux : ℝ) / N) := mul_le_mul_of_nonneg_right hB hhi0
      _ = 4 * (dAux : ℝ) / 2 ^ r := by field_simp

/-- **lem::renew, step R5** ("each remaining row, even after earlier rows have been exposed,
has probability at least `(ds)^k/512 - (2^r' + 1)(4dβ)^k ≥ (ds)^k/1024` to be good and avoid
both those words and the empty word"): for `k ∈ {1, 2}`, `r' = k (r - h) - 20` and at most
`2^r'` representatives, given all the bits outside the row of a receiver `y` that is not a
representative, the row is successful with conditional weight at least `(d s)^k / 1024`. -/
theorem row_succ_condGE {N h r : ℕ} {U : Finset (Fin n)} {S : Cells n}
    {v : (Pair n → Bool) → ℝ} (hs : Sending N h r U S v) (F : Graph n) {k r' : ℕ}
    (hk : k = 1 ∨ k = 2) (hr' : r' + 20 = k * (r - h)) {Rep : Finset (Fin n)}
    (hRepU : Rep ⊆ U) (hRep : #Rep ≤ 2 ^ r') {y : Fin n} (hy : y ∈ U \ Rep) :
    CondGE (rowOf (verts S) y) v (RowSucc F S Rep y)
      ((dAux : ℝ) ^ k / (1024 * 2 ^ (k * h))) := by
  have hw := hs.bdd.1
  rw [Finset.mem_sdiff] at hy
  obtain ⟨hyU, hyRep⟩ := hy
  have hkr : 2 * (k - 1) * 2 ^ h ≤ 2 ^ r := by
    rcases hk with rfl | rfl
    · simp
    · have h3 : 2 ^ (h + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hs.hr
      rw [pow_succ] at h3
      omega
  have hgood := row_good_condGE hs hkr hyU
  let tgt : Option (Fin n) → (Pair n → Bool) → List ℕ := fun j x =>
    match j with
    | none => []
    | some z => word (seen F x) S z
  let J : Finset (Option (Fin n)) := insert none (Rep.image some)
  have hcol : ∀ j ∈ J, CondLE (rowOf (verts S) y) v
      {x | x ∈ rowGood S y k ∧ word (seen F x) S y = tgt j x}
      ((4 * (dAux : ℝ) / 2 ^ r) ^ k) := by
    intro j hj
    refine row_word_condLE hs F k hyU (tgt j) ?_
    cases j with
    | none => exact fun _ _ _ => rfl
    | some z =>
      have hz : z ∈ Rep := by
        rcases Finset.mem_insert.1 hj with h3 | h3
        · cases h3
        · obtain ⟨z', hz', h4⟩ := Finset.mem_image.1 h3
          cases h4
          exact hz'
      exact word_detBy_compl F (hs.not_mem (hRepU hz)) (fun h3 => hyRep (h3 ▸ hz))
  have h1 := CondLE.biUnion hw J
    (fun j => {x | x ∈ rowGood S y k ∧ word (seen F x) S y = tgt j x})
    (fun _ => (4 * (dAux : ℝ) / 2 ^ r) ^ k) hcol
  have h2 := hgood.sdiff hw h1
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  refine (h2.mono hw ?_).mono_bound hw ?_
  · rintro x ⟨hg, hn⟩
    constructor
    · intro he
      exact hn (Set.mem_iUnion₂.2 ⟨none, Finset.mem_insert_self _ _, hg, he⟩)
    · intro z hz he
      exact hn (Set.mem_iUnion₂.2 ⟨some z,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz), hg, he.symm⟩)
  · have hJ : (#J : ℝ) ≤ 2 ^ r' + 1 := by
      have h3 : #J ≤ #Rep + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
      have h4 : #J ≤ 2 ^ r' + 1 := h3.trans (Nat.add_le_add_right hRep 1)
      exact_mod_cast h4
    have hrh : h ≤ r := by
      have := hs.hr
      omega
    have hQ : (2 : ℝ) ^ r = 2 ^ (r - h) * 2 ^ h := by
      rw [← pow_add]
      congr 1
      omega
    have hT : (2 : ℝ) ^ r' * 2 ^ 20 = (2 ^ (r - h)) ^ k := by
      rw [← pow_add, hr', ← pow_mul, mul_comm]
    have hT1 : (1 : ℝ) ≤ 2 ^ r' := one_le_pow₀ (by norm_num)
    have hβ0 : (0 : ℝ) ≤ (4 * (dAux : ℝ) / 2 ^ r) ^ k := by positivity
    have hJβ : (#J : ℝ) * (4 * (dAux : ℝ) / 2 ^ r) ^ k ≤
        2 * (2 ^ r' * (4 * (dAux : ℝ) / 2 ^ r) ^ k) := by
      calc (#J : ℝ) * (4 * (dAux : ℝ) / 2 ^ r) ^ k
          ≤ (2 ^ r' + 1) * (4 * (dAux : ℝ) / 2 ^ r) ^ k := mul_le_mul_of_nonneg_right hJ hβ0
        _ ≤ (2 * 2 ^ r') * (4 * (dAux : ℝ) / 2 ^ r) ^ k :=
          mul_le_mul_of_nonneg_right (by linarith) hβ0
        _ = 2 * (2 ^ r' * (4 * (dAux : ℝ) / 2 ^ r) ^ k) := by ring
    have hX0 : (0 : ℝ) < 2 ^ (r - h) := by positivity
    have hTβ : (2 : ℝ) ^ r' * (4 * (dAux : ℝ) / 2 ^ r) ^ k =
        4 ^ k * ((dAux : ℝ) / 2 ^ h) ^ k / 2 ^ 20 := by
      rw [eq_div_iff (by positivity), mul_comm ((2 : ℝ) ^ r') _, mul_assoc, hT, hQ, ← mul_pow,
        ← mul_pow]
      congr 1
      field_simp
    have e1 : ((dAux : ℝ) / (8 * 2 ^ h)) ^ k = ((dAux : ℝ) / 2 ^ h) ^ k / 8 ^ k := by
      rw [← div_pow]
      congr 1
      ring
    have e3 : (dAux : ℝ) ^ k / (1024 * 2 ^ (k * h)) = ((dAux : ℝ) / 2 ^ h) ^ k / 1024 := by
      rw [pow_mul', div_pow]
      ring
    have hW : (0 : ℝ) ≤ ((dAux : ℝ) / 2 ^ h) ^ k := by positivity
    rw [e1, e3]
    rw [hTβ] at hJβ
    rcases hk with rfl | rfl
    · norm_num [Nat.factorial] at hJβ ⊢
      linarith
    · norm_num [Nat.factorial] at hJβ ⊢
      linarith

end Naming

end GraphLinear
