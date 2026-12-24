import GraphLinear.Input.Facts
import GraphLinear.KernelMachine.Cells
import GraphLinear.KernelMachine.Cost

/-!
# The word, cell and cost conditions of the kernel branch from the bounds of the driver

The contracts of the kernel branch take word conditions (`4096 (n + m + 1)` and `ℓ ^ 10` are
words, the conditions `LocalOK` of the local canonization), a number `capOf` of free cells and
cost `runCost`. The driver gives one word condition `κ₀ b(n) ≤ w`, a cell budget `(n + 2) ^ e₀`
and asks for the cost `K (n + m + 1 + f A j u)`. This module derives the former from the
latter, with room for the preparation of the entries (`601` cells and
`20 (b n + 1) + 3009` operations):

* `word_linear`, `word_scale`, `localOK_of_le`: the word conditions, for `κ₀ ≥ 18` and
  `κ₀ ≥ 9 κW`;
* `cells_stagesG`, `cells_stagesH`, `cells_front`: `601 + capOf … ≤ (n + 2) ^ e₀` for
  `e₀ ≥ cS + 14`, and the same for the kept cells;
* `cost_accept`, `cost_decline`, `cost_cmp`, `cost_test`: the costs, for
  `K ≥ entryConst cS S W` and `A₁ ≥ A 9^j + 8` (`K ≥ 43400` for the tests alone).
-/

namespace GraphLinear.Driver.KernelEntry

open Finset Machine Input Structured Kernel Routines Routines.Local KernelMachine Scales

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {es : List (Fin n × Fin n)} {ℓ' U : ℕ}
  {loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k)} {R : KernelMachine.Procs} {W : Program}
  {A j cS : ℕ} {S : Program} {t a w : ℕ}

/-! ### The word conditions -/

omit [DecidableRel G.Adj] in
/-- An edge list has at most `n²` entries; more precisely `2 m + n ≤ n²`. -/
theorem two_mul_length_add_le (hes : IsEdgeList G es) : 2 * es.length + n ≤ n * n := by
  rw [hes.length_eq]
  exact two_mul_edgeCount_add_le G

omit [DecidableRel G.Adj] in
/-- `4096 (n + m + 1)` is a word once `κ₀ b(n) ≤ w` with `κ₀ ≥ 14`. -/
theorem word_linear {κ₀ : ℕ} (hκ : 14 ≤ κ₀) (hw : κ₀ * b n ≤ w) (hes : IsEdgeList G es) :
    4096 * (n + es.length + 1) < 2 ^ w := by
  have hm : es.length ≤ n * n := by have := two_mul_length_add_le hes; omega
  have h := linear_lt_two_pow_wordSize (κ := 14) (n := n) (m := es.length) (C := 4096)
    (by norm_num) (by norm_num) hm
  refine h.trans_le (Nat.pow_le_pow_right two_pos ?_)
  exact (Nat.mul_le_mul_right _ hκ).trans hw

/-- The tenth power of the scale is a word once `κ₀ b(n) ≤ w` with `κ₀ ≥ 11`. -/
theorem word_scale {κ₀ : ℕ} (hκ : 11 ≤ κ₀) (hw : κ₀ * b n ≤ w) : ℓ n ^ 10 < 2 ^ w := by
  have hb := one_le_b n
  have hℓ : ℓ n ≤ 2 ^ b n := by
    have h1 : Nat.clog 2 (b n) ≤ b n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have h2 : b n + 1 ≤ 2 ^ b n := Nat.lt_two_pow_self
    have h3 : ℓ n ≤ b n + 1 := by
      rw [ℓ]
      exact max_le (by omega) (by omega)
    omega
  have h11 : 11 * b n ≤ κ₀ * b n := Nat.mul_le_mul_right _ hκ
  calc ℓ n ^ 10 ≤ (2 ^ b n) ^ 10 := Nat.pow_le_pow_left hℓ 10
    _ = 2 ^ (b n * 10) := by rw [← pow_mul]
    _ < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The word conditions of the local canonization on at most `n` points hold once
`κ₀ b(n) ≤ w` with `κ₀ ≥ 18` and `κ₀ ≥ 9 κW`. -/
theorem localOK_of_le {κ₀ κW u : ℕ} (hu : u ≤ n) (hκ : 18 ≤ κ₀) (hκW : 9 * κW ≤ κ₀)
    (hw : κ₀ * b n ≤ w) : LocalOK w κW u := by
  have h := localOK_wordSize (n := n) hu hκ hκW
  have hw' : wordSize κ₀ n ≤ w := hw
  exact ⟨h.1.trans hw', h.2.trans_le (Nat.pow_le_pow_right two_pos hw')⟩

/-! ### The cells -/

/-- The cells needed by a list of stages are at least the cells needed by a prefix. -/
theorem capOf_le_append : ∀ Ss Ts : List Stage, capOf Ss ≤ capOf (Ss ++ Ts)
  | [], _ => Nat.zero_le _
  | T :: Ss, Ts => by
    have ih := capOf_le_append Ss Ts
    rw [List.cons_append, capOf, capOf]
    omega

/-- The cells kept by a list of stages are among the cells that it needs. -/
theorem keepOf_le_capOf : ∀ Ss : List Stage, keepOf Ss ≤ capOf Ss
  | [] => le_rfl
  | T :: Ss => by
    have ih := keepOf_le_capOf Ss
    have e : keepOf (T :: Ss) = T.keep + keepOf Ss := by simp [keepOf]
    rw [e, capOf]
    omega

theorem add_le_two_pow (c : ℕ) : c + 858 ≤ 2 ^ (c + 10) := by
  have h1 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
  calc c + 858 ≤ 2 ^ c * 1024 := by omega
    _ = 2 ^ (c + 10) := by rw [pow_add]; norm_num

/-- The polynomial bound on the cells of the branch, with `601` cells to spare, is at most
`(n + 2) ^ e₀` for `e₀ ≥ cS + 14`. -/
theorem cells_poly {m u e₀ : ℕ} (cS : ℕ) (hm : 2 * m + n ≤ n * n) (hu : u ≤ n)
    (he : cS + 14 ≤ e₀) :
    601 + ((cS + 600) * (n + m + 1) + 3 * (u + 1) ^ 2 + locPeak u) ≤ (n + 2) ^ e₀ := by
  have hg : gadgetOrder u ≤ 27 * (n + 1) ^ 4 :=
    (gadgetOrder_le u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))
  have hu2 : (u + 1) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hP : (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hQ : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hX : n + m + 1 ≤ (n + 2) ^ 2 := by
    have : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    omega
  have h16 : 16 ≤ (n + 2) ^ 4 :=
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hPQ : (n + 2) ^ 2 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hyQ : n + 2 ≤ (n + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hcX : (cS + 600) * (n + m + 1) ≤ (cS + 600) * (n + 2) ^ 4 :=
    Nat.mul_le_mul_left _ (hX.trans hPQ)
  have hc : cS + 858 ≤ 2 ^ (cS + 10) := add_le_two_pow cS
  have e1 : (cS + 858) * (n + 2) ^ 4 = (cS + 600) * (n + 2) ^ 4 + 258 * (n + 2) ^ 4 := by ring
  calc 601 + ((cS + 600) * (n + m + 1) + 3 * (u + 1) ^ 2 + locPeak u)
      ≤ (cS + 858) * (n + 2) ^ 4 := by
        rw [e1, locPeak]
        omega
    _ ≤ 2 ^ (cS + 10) * (n + 2) ^ 4 := Nat.mul_le_mul_right _ hc
    _ ≤ (n + 2) ^ (cS + 10) * (n + 2) ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (n + 2) ^ (cS + 14) := by rw [← pow_add]
    _ ≤ (n + 2) ^ e₀ := Nat.pow_le_pow_right (by omega) he

/-- **The cells of the branch on the first graph** fit the budget of the driver. -/
theorem cells_stagesG {e₀ : ℕ} (hes : IsEdgeList G es) (he : cS + 14 ≤ e₀) :
    601 + capOf (stagesG G es ℓ' loc R W A j cS S t a) ≤ (n + 2) ^ e₀ :=
  (Nat.add_le_add_left (capOf_stagesG_le hes) 601).trans
    (cells_poly cS (two_mul_length_add_le hes) (numAmbiguous_le G ℓ') he)

/-- **The cells of the comparison mode** fit the budget of the driver. -/
theorem cells_stagesH {e₀ : ℕ} (hes : IsEdgeList G es) (he : cS + 14 ≤ e₀) :
    601 + capOf (stagesH G es ℓ' U loc R W A j cS S t a) ≤ (n + 2) ^ e₀ :=
  (Nat.add_le_add_left (capOf_stagesH_le hes) 601).trans
    (cells_poly cS (two_mul_length_add_le hes) (numAmbiguous_le G ℓ') he)

/-- **The cells of the stages up to the second test** fit the budget of the driver. -/
theorem cells_front {e₀ : ℕ} (hes : IsEdgeList G es) (he : 14 ≤ e₀) :
    601 + capOf (frontStages G es ℓ' R t a) ≤ (n + 2) ^ e₀ :=
  (Nat.add_le_add_left (capOf_le_append _ _) 601).trans
    (cells_stagesG (loc := fun _ _ => 1) (W := []) (A := 0) (j := 0) (cS := 0) (S := []) hes
      (by omega))

/-! ### The costs -/

/-- The cost factor of the entries of the kernel procedure. -/
def entryConst (cS : ℕ) (S W : Program) : ℕ := branchConst cS S W + 3100

/-- The cost factor of the entries is at least `43400`. -/
theorem le_entryConst (cS : ℕ) (S W : Program) : 43400 ≤ entryConst cS S W := by
  unfold entryConst branchConst KK
  omega

theorem b_le_succ (n : ℕ) : b n ≤ n + 1 :=
  Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)

/-- **The cost of an accepting run on the first graph**, with the preparation of the entry. -/
theorem cost_accept {K A₁ c : ℕ} (hj : 1 ≤ j) (hK : entryConst cS S W ≤ K)
    (hA : A * 9 ^ j + 8 ≤ A₁) (hc : c ≤ 20 * (b n + 1) + 3009) :
    c + runCost (stagesG G es (ℓ n) loc R W A j cS S t a) ≤
      K * (n + es.length + 1 + f A₁ j (numAmbiguous G (ℓ n))) := by
  have h1 := runCost_stagesG_le_counted (G := G) (es := es) (loc := loc) (R := R) (W := W)
    (A := A) (cS := cS) (S := S) (t := t) (a := a) hj
  have h2 := b_le_succ n
  have h3 : f (A * 9 ^ j + 8) j (numAmbiguous G (ℓ n)) ≤ f A₁ j (numAmbiguous G (ℓ n)) :=
    f_mono_A j _ hA
  have h4 : (branchConst cS S W + 3100) * (n + es.length + 1 +
      f (A * 9 ^ j + 8) j (numAmbiguous G (ℓ n))) ≤
      K * (n + es.length + 1 + f A₁ j (numAmbiguous G (ℓ n))) :=
    Nat.mul_le_mul hK (by omega)
  rw [add_mul] at h4
  generalize branchConst cS S W * (n + es.length + 1 +
    f (A * 9 ^ j + 8) j (numAmbiguous G (ℓ n))) = P at h1 h4
  omega

/-- **The cost of the comparison mode**, with the preparation of the entry. -/
theorem cost_cmp {K A₁ c : ℕ} (hj : 1 ≤ j) (hK : entryConst cS S W ≤ K)
    (hA : A * 9 ^ j + 8 ≤ A₁) (hc : c ≤ 20 * (b n + 1) + 3009) :
    c + (runCost (stagesH G es (ℓ n) U loc R W A j cS S t a) + 2) ≤
      K * (n + es.length + 1 + f A₁ j U) := by
  have h1 := runCost_stagesH_le_counted (G := G) (es := es) (U := U) (loc := loc) (R := R)
    (W := W) (A := A) (cS := cS) (S := S) (t := t) (a := a) hj
  have h2 := b_le_succ n
  have h3 : f (A * 9 ^ j + 8) j U ≤ f A₁ j U := f_mono_A j _ hA
  have h4 : (branchConst cS S W + 3100) * (n + es.length + 1 + f (A * 9 ^ j + 8) j U) ≤
      K * (n + es.length + 1 + f A₁ j U) :=
    Nat.mul_le_mul hK (by omega)
  rw [add_mul] at h4
  generalize branchConst cS S W * (n + es.length + 1 + f (A * 9 ^ j + 8) j U) = P at h1 h4
  omega

/-- The linear part of the cost: the stages up to the second test and the preparation. -/
theorem cost_linear {K c : ℕ} (hK : 43400 ≤ K) (hc : c ≤ 20 * (b n + 1) + 3009) (m : ℕ) :
    c + (12920 * (n + m + 1) + 100 * (ℓ n ^ 2 + 1) + 2) + 2 ≤ K * (n + m + 1) := by
  have h2 := b_le_succ n
  have h3 := sq_scale_le n
  have h5 : 43400 * (n + m + 1) ≤ K * (n + m + 1) := Nat.mul_le_mul_right _ hK
  omega

/-- **The cost of a declining run on the first graph**, with the preparation of the entry. -/
theorem cost_decline {K c : ℕ} (hK : entryConst cS S W ≤ K)
    (hc : c ≤ 20 * (b n + 1) + 3009) (h : ¬ KernelAccepts G (ℓ n)) :
    c + runCost (stagesG G es (ℓ n) loc R W A j cS S t a) ≤ K * (n + es.length + 1) := by
  have h1 := runCost_stagesG_of_declines (es := es) (loc := loc) (R := R) (W := W) (A := A)
    (j := j) (cS := cS) (S := S) (t := t) (a := a) h
  have h2 := cost_linear ((le_entryConst cS S W).trans hK) hc es.length
  omega

/-- **The cost of the tests of the kernel procedure**, with the preparation of the entry and a
rejection. -/
theorem cost_test {K c : ℕ} (hK : 43400 ≤ K) (hc : c ≤ 20 * (b n + 1) + 3009) :
    c + runCost (frontStages G es (ℓ n) R t a) + 2 ≤ K * (n + es.length + 1) := by
  have h1 := runCost_le_costOf (frontStages G es (ℓ n) R t a)
  rw [costOf_front] at h1
  have h2 := cost_linear hK hc es.length
  omega

end GraphLinear.Driver.KernelEntry
