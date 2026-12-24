import GraphLinear.Routines.Keeps
import GraphLinear.Structured.ForLoop
import GraphLinear.Structured.Runs

/-!
# The passes of one level of the ranking of a rooted forest

The small passes of a level, on the queue `ORD = a + 4` (the vertex at each position), the block
ends `C = a + 2` and the variables `t + 20, …, t + 36` (`t` holds `0`, `t + 1` holds `1`; the
level occupies the positions `lo, …, lo + n - 1` with `lo` in `t + 25` and `n` in `t + 24`; the
next level starts at `hi` in `t + 20`):

* `offPass`: the offsets `OFF = a + 13` of the lists of children, by prefix sums of
  `C[u + 1] - C[u]`, and their total `m` in `t + 27`;
* `ePass`: the ranks `RK[ORD[hi + k]]` of the vertices of the next level (`E = a + 14`);
* `minPass`: the least value of `GR = a + 7` on the level (`t + 35`);
* `k1Pass`: the values of `GR` on the level minus that least value (`K1 = a + 17`);
* `writePass`: `RK[ORD[lo + i]] := RK2[i]` for the new ranks `RK2 = a + 40`.

Every pass is stated for arbitrary tables (`tab`); the passes change only their own variables
and their output array.
-/

namespace GraphLinear.KernelMachine.ForestRank

open Machine Structured Routines

variable {w : ℕ}

/-! ### The offsets of the lists of children -/

/-- One round of the offset pass: `OFF[i] := acc`, `acc += C[u + 1] - C[u]` for
`u = ORD[lo + i]`. -/
def offRound (t a : ℕ) : Stmt :=
  .seq (.store (a + 13) (t + 28) (t + 27)) <| .seq (.alu .add (t + 30) (t + 25) (t + 28)) <|
    .seq (.load (t + 31) (a + 4) (t + 30)) <| .seq (.load (t + 32) (a + 2) (t + 31)) <|
    .seq (.alu .add (t + 33) (t + 31) (t + 1)) <| .seq (.load (t + 34) (a + 2) (t + 33)) <|
    .seq (.alu .sub (t + 34) (t + 34) (t + 32)) (.alu .add (t + 27) (t + 27) (t + 34))

/-- The offset pass: the prefix sums of the numbers of children, and their total. -/
def offPass (t a : ℕ) : Stmt :=
  .seq (.const (t + 27) 0) <| .seq (forLoop (t + 28) (t + 24) (t + 29) (t + 1) (offRound t a))
    (.store (a + 13) (t + 24) (t + 27))

/-- The prefix sums of the numbers `C[u + 1] - C[u]` on the level. -/
def preSum (cc ord : ℕ → ℕ) (lo i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, (cc (ord (lo + j) + 1) - cc (ord (lo + j)))

theorem preSum_mono (cc ord : ℕ → ℕ) (lo : ℕ) {i j : ℕ} (h : i ≤ j) :
    preSum cc ord lo i ≤ preSum cc ord lo j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem preSum_succ (cc ord : ℕ → ℕ) (lo i : ℕ) :
    preSum cc ord lo (i + 1) = preSum cc ord lo i + (cc (ord (lo + i) + 1) - cc (ord (lo + i))) :=
  Finset.sum_range_succ _ _

/-- The offset pass writes the prefix sums, in at most `11 n + 5` operations. -/
theorem offPass_wp {t a N n lo : ℕ} {cc ord : ℕ → ℕ} {σ : HState} (h1 : σ.var (t + 1) = 1)
    (hn : σ.var (t + 24) = n) (hlo : σ.var (t + 25) = lo) (hQ : σ.arr (a + 4) = tab N ord)
    (hC : σ.arr (a + 2) = tab (N + 1) cc) (hO : (σ.arr (a + 13)).length = n + 1)
    (hpos : ∀ i < n, lo + i < N ∧ ord (lo + i) < N) (hcc : ∀ v ≤ N, cc v ≤ N)
    (hpre : preSum cc ord lo n < 2 ^ w) (hw : N + 1 < 2 ^ w) :
    WP w (offPass t a) (fun c τ => c ≤ 11 * n + 5 ∧
      τ.arr (a + 13) = tab (n + 1) (preSum cc ord lo) ∧ τ.var (t + 27) = preSum cc ord lo n ∧
      Keeps (win t 27 35) (· = a + 13) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine ((?_ : WP w (offPass t a) (fun c τ => c ≤ 11 * n + 5 ∧
      τ.arr (a + 13) = tab (n + 1) (preSum cc ord lo) ∧ τ.var (t + 27) = preSum cc ord lo n)
        σ).frame'.used_frame fun B _ => by simp [offPass, offRound, forLoop, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hτ, h27⟩, hf⟩, hu⟩ => ⟨hc, hτ, h27, hf.keeps (fun x h => by
        simp only [offPass, offRound, forLoop, Stmt.Assigns, false_or, or_false] at h
        simp only [win]; omega)
      (fun B h => by simpa [offPass, offRound, forLoop, Stmt.Writes] using h)
      (by simp [offPass, offRound, forLoop, Stmt.Reads])
      (by simp [offPass, offRound, forLoop, Stmt.Prints])
      (by simp [offPass, offRound, forLoop, Stmt.Moves]), hf.live, hu⟩
  have hnN : n ≤ N := by
    by_contra h
    have := (hpos (n - 1) (by omega)).1
    omega
  rw [offPass, wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq]
  refine forLoop_wp_const n (fun k ρ => ρ.var (t + 25) = lo ∧ ρ.var (t + 27) = preSum cc ord lo k ∧
      ρ.arr (a + 4) = tab N ord ∧ ρ.arr (a + 2) = tab (N + 1) cc ∧
      ρ.arr (a + 13) = tab (n + 1) (fun i => if i < k then preSum cc ord lo i
        else (σ.arr (a + 13))[i]?.getD 0)) 8
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [offRound, Stmt.Assigns]) (by simp [offRound, Stmt.Assigns])
    (by simp [offRound, Stmt.Assigns]) (by simp [hn]) (by simp [h1]) (by omega)
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    (by simp [hlo, hQ, hC, preSum]; exact eq_tab hO)
    (fun k ρ hk ⟨hlo', h27, hQ', hC', hO'⟩ hi _ h1' => ?_)
    (fun c ρ hc ⟨_, h27, _, _, hO'⟩ _ _ hn' _ => ?_)
  · obtain ⟨hk₁, hk₂⟩ := hpos k hk
    have hu₁ := hcc (ord (lo + k)) (by omega)
    have hu₂ := hcc (ord (lo + k) + 1) (by omega)
    have hpk := preSum_mono cc ord lo (show k + 1 ≤ n by omega)
    rw [preSum_succ] at hpk
    wp_simp [offRound, hi, hlo', h27, hQ', hC', hO', h1', getD_tab _ hk₁,
      getD_tab _ (show ord (lo + k) < N + 1 by omega),
      getD_tab _ (show ord (lo + k) + 1 < N + 1 by omega), set_tab]
    refine ⟨by simp; omega, by omega, by simp; omega, by simp; omega, by omega, by simp; omega,
      by omega, by omega, le_rfl, by rw [preSum_succ], tab_congr fun i _ => ?_⟩
    rw [Function.update_apply]
    by_cases h₁ : i = k
    · subst h₁; simp
    · simp only [h₁, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · wp_simp [hn', h27, hO']
    refine ⟨by simp, by omega, ?_⟩
    rw [set_tab]
    refine tab_congr fun i hi => ?_
    rw [Function.update_apply]
    by_cases h₁ : i = n
    · subst h₁; simp
    · simp only [h₁, ↓reduceIte]
      split_ifs <;> first | rfl | omega

/-! ### The ranks of the next level -/

/-- One round of the gathering pass: `E[k] := RK[ORD[hi + k]]`. -/
def eRound (t a RK : ℕ) : Stmt :=
  .seq (.alu .add (t + 30) (t + 20) (t + 28)) <| .seq (.load (t + 31) (a + 4) (t + 30)) <|
    .seq (.load (t + 32) RK (t + 31)) (.store (a + 14) (t + 28) (t + 32))

/-- The gathering pass over the `m` vertices of the next level (`m` in `t + 27`). -/
def ePass (t a RK : ℕ) : Stmt := forLoop (t + 28) (t + 27) (t + 29) (t + 1) (eRound t a RK)

/-- The gathering pass reads the ranks of the next level, in at most `7 m + 3` operations. -/
theorem ePass_wp {t a RK N m hi : ℕ} {rk ord : ℕ → ℕ} {σ : HState} (h1 : σ.var (t + 1) = 1)
    (hm : σ.var (t + 27) = m) (hhi : σ.var (t + 20) = hi) (hQ : σ.arr (a + 4) = tab N ord)
    (hR : σ.arr RK = tab N rk) (hE : (σ.arr (a + 14)).length = m) (hRE : RK ≠ a + 14)
    (hpos : ∀ k < m, hi + k < N ∧ ord (hi + k) < N) (hw : N + 1 < 2 ^ w) :
    WP w (ePass t a RK) (fun c τ => c ≤ 7 * m + 3 ∧
      τ.arr (a + 14) = tab m (fun k => rk (ord (hi + k))) ∧
      Keeps (win t 28 35) (· = a + 14) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine ((?_ : WP w (ePass t a RK) (fun c τ => c ≤ 7 * m + 3 ∧
      τ.arr (a + 14) = tab m (fun k => rk (ord (hi + k)))) σ).frame'.used_frame
        fun B _ => by simp [ePass, eRound, forLoop, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hτ⟩, hf⟩, hu⟩ => ⟨hc, hτ, hf.keeps (fun x h => by
        simp only [ePass, eRound, forLoop, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by simpa [ePass, eRound, forLoop, Stmt.Writes] using h)
      (by simp [ePass, eRound, forLoop, Stmt.Reads])
      (by simp [ePass, eRound, forLoop, Stmt.Prints])
      (by simp [ePass, eRound, forLoop, Stmt.Moves]), hf.live, hu⟩
  have hmN : m ≤ N := by
    by_contra h
    have := (hpos (m - 1) (by omega)).1
    omega
  refine forLoop_wp_const m (fun k ρ => ρ.var (t + 20) = hi ∧ ρ.arr (a + 4) = tab N ord ∧
      ρ.arr RK = tab N rk ∧ ρ.arr (a + 14) = tab m (fun j => if j < k then rk (ord (hi + j))
        else (σ.arr (a + 14))[j]?.getD 0)) 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [eRound, Stmt.Assigns]) (by simp [eRound, Stmt.Assigns])
    (by simp [eRound, Stmt.Assigns]) hm h1 (by omega)
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨hhi, hQ, hR, by simpa using eq_tab hE⟩ (fun k ρ hk ⟨hhi', hQ', hR', hE'⟩ hi' _ _ => ?_)
    (fun c ρ hc ⟨_, _, _, hE'⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · obtain ⟨hk₁, hk₂⟩ := hpos k hk
    wp_simp [eRound, hi', hhi', hQ', hR', hE', hRE, getD_tab _ hk₁, getD_tab _ hk₂, set_tab]
    refine ⟨by omega, by simp; omega, by simp; omega, by simp; omega, le_rfl,
      tab_congr fun j _ => ?_⟩
    rw [Function.update_apply]
    by_cases h₁ : j = k
    · subst h₁; simp
    · simp only [h₁, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · rw [hE']
    exact tab_congr fun j hj => by simp [hj]

/-! ### The key of the marks -/

/-- One round of the minimum pass: `base := min base GR[ORD[lo + i]]`. -/
def minRound (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 30) (t + 25) (t + 28)) <| .seq (.load (t + 31) (a + 4) (t + 30)) <|
    .seq (.load (t + 32) (a + 7) (t + 31)) <| .seq (.alu .lt (t + 36) (t + 32) (t + 35))
      (.ite (t + 36) (.alu .add (t + 35) (t + 32) t) .skip)

/-- The minimum pass over the `n` vertices of the level, from `base := N`. -/
def minPass (t a nv : ℕ) : Stmt :=
  .seq (.alu .add (t + 35) nv t) (forLoop (t + 28) (t + 24) (t + 29) (t + 1) (minRound t a))

/-- The minimum pass finds the least value of `GR` on the level, in at most `9 n + 4`
operations. -/
theorem minPass_wp {t a nv N n lo : ℕ} {g ord : ℕ → ℕ} {σ : HState}
    (h0 : σ.var t = 0) (h1 : σ.var (t + 1) = 1) (hN : σ.var nv = N) (hn : σ.var (t + 24) = n)
    (hlo : σ.var (t + 25) = lo)
    (hQ : σ.arr (a + 4) = tab N ord) (hG : σ.arr (a + 7) = tab N g)
    (hpos : ∀ i < n, lo + i < N ∧ ord (lo + i) < N) (hg : ∀ v < N, g v < N)
    (hw : N + 1 < 2 ^ w) :
    WP w (minPass t a nv) (fun c τ => c ≤ 9 * n + 4 ∧
      (∀ i < n, τ.var (t + 35) ≤ g (ord (lo + i))) ∧
      (0 < n → ∃ i < n, τ.var (t + 35) = g (ord (lo + i))) ∧
      Keeps (win t 28 37) (fun _ => False) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine ((?_ : WP w (minPass t a nv) (fun c τ => c ≤ 9 * n + 4 ∧
      (∀ i < n, τ.var (t + 35) ≤ g (ord (lo + i))) ∧
      (0 < n → ∃ i < n, τ.var (t + 35) = g (ord (lo + i)))) σ).frame'.used_frame
        fun B _ => by simp [minPass, minRound, forLoop, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hτ, hτ'⟩, hf⟩, hu⟩ => ⟨hc, hτ, hτ', hf.keeps (fun x h => by
        simp only [minPass, minRound, forLoop, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by simp [minPass, minRound, forLoop, Stmt.Writes] at h)
      (by simp [minPass, minRound, forLoop, Stmt.Reads])
      (by simp [minPass, minRound, forLoop, Stmt.Prints])
      (by simp [minPass, minRound, forLoop, Stmt.Moves]), hf.live, hu⟩
  have hnN : n ≤ N := by
    by_contra h
    have := (hpos (n - 1) (by omega)).1
    omega
  rw [minPass, wp_seq, wp_alu]
  simp only [AluOp.eval, hN, h0, Nat.add_zero]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp n (fun k ρ => ρ.var t = 0 ∧ ρ.var (t + 25) = lo ∧
      ρ.arr (a + 4) = tab N ord ∧ ρ.arr (a + 7) = tab N g ∧ ρ.var (t + 35) ≤ N ∧
      (∀ i < k, ρ.var (t + 35) ≤ g (ord (lo + i))) ∧
      (ρ.var (t + 35) = N ∨ ∃ i < k, ρ.var (t + 35) = g (ord (lo + i)))) (fun _ => 6)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [minRound, Stmt.Assigns]) (by simp [minRound, Stmt.Assigns])
    (by simp [minRound, Stmt.Assigns]) (by simp [hn]) (by simp [h1]) (by omega)
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    (by simp [h0, hlo, hQ, hG]) (fun k ρ hk ⟨h0', hlo', hQ', hG', hb, hle, hex⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨_, _, _, _, hb, hle, hex⟩ _ _ _ _ => ⟨?_, hle, fun hpos' => ?_⟩)
  · obtain ⟨hk₁, hk₂⟩ := hpos k hk
    have hgk := hg _ hk₂
    wp_simp [minRound, hi, hlo', hQ', hG', h0', getD_tab _ hk₁, getD_tab _ hk₂]
    refine ⟨by omega, by simp; omega, by simp; omega, by split_ifs <;> omega, ?_⟩
    by_cases hlt : g (ord (lo + k)) < ρ.var (t + 35)
    · simp only [hlt, ↓reduceIte, Nat.one_ne_zero]
      refine ⟨by omega, le_rfl, by omega, fun i hi' => ?_, Or.inr ⟨k, by omega, rfl⟩⟩
      rcases Nat.lt_or_eq_of_le (show i ≤ k by omega) with h | h
      · have := hle i h; omega
      · rw [h]
    · simp only [hlt, ↓reduceIte]
      refine ⟨by omega, hb, fun i hi' => ?_, hex.imp_right fun ⟨i, hi', he⟩ =>
        ⟨i, by omega, he⟩⟩
      rcases Nat.lt_or_eq_of_le (show i ≤ k by omega) with h | h
      · exact hle i h
      · rw [h]; omega
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hc
    omega
  · rcases hex with h | h
    · have := hle 0 hpos'
      have := hg _ (hpos 0 hpos').2
      omega
    · exact h

/-- One round of the shift pass: `K1[i] := GR[ORD[lo + i]] - base`. -/
def k1Round (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 30) (t + 25) (t + 28)) <| .seq (.load (t + 31) (a + 4) (t + 30)) <|
    .seq (.load (t + 32) (a + 7) (t + 31)) <| .seq (.alu .sub (t + 32) (t + 32) (t + 35))
      (.store (a + 17) (t + 28) (t + 32))

/-- The shift pass over the `n` vertices of the level. -/
def k1Pass (t a : ℕ) : Stmt := forLoop (t + 28) (t + 24) (t + 29) (t + 1) (k1Round t a)

/-- The shift pass writes `GR` on the level minus `base`, in at most `8 n + 3` operations. -/
theorem k1Pass_wp {t a N n lo base : ℕ} {g ord : ℕ → ℕ} {σ : HState} (h1 : σ.var (t + 1) = 1)
    (hn : σ.var (t + 24) = n) (hlo : σ.var (t + 25) = lo) (hb : σ.var (t + 35) = base)
    (hQ : σ.arr (a + 4) = tab N ord) (hG : σ.arr (a + 7) = tab N g)
    (hK : (σ.arr (a + 17)).length = n) (hpos : ∀ i < n, lo + i < N ∧ ord (lo + i) < N)
    (hg : ∀ v < N, g v < N) (hw : N + 1 < 2 ^ w) :
    WP w (k1Pass t a) (fun c τ => c ≤ 8 * n + 3 ∧
      τ.arr (a + 17) = tab n (fun i => g (ord (lo + i)) - base) ∧
      Keeps (win t 28 35) (· = a + 17) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine ((?_ : WP w (k1Pass t a) (fun c τ => c ≤ 8 * n + 3 ∧
      τ.arr (a + 17) = tab n (fun i => g (ord (lo + i)) - base)) σ).frame'.used_frame
        fun B _ => by simp [k1Pass, k1Round, forLoop, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hτ⟩, hf⟩, hu⟩ => ⟨hc, hτ, hf.keeps (fun x h => by
        simp only [k1Pass, k1Round, forLoop, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by simpa [k1Pass, k1Round, forLoop, Stmt.Writes] using h)
      (by simp [k1Pass, k1Round, forLoop, Stmt.Reads])
      (by simp [k1Pass, k1Round, forLoop, Stmt.Prints])
      (by simp [k1Pass, k1Round, forLoop, Stmt.Moves]), hf.live, hu⟩
  have hnN : n ≤ N := by
    by_contra h
    have := (hpos (n - 1) (by omega)).1
    omega
  refine forLoop_wp_const n (fun k ρ => ρ.var (t + 25) = lo ∧ ρ.var (t + 35) = base ∧
      ρ.arr (a + 4) = tab N ord ∧ ρ.arr (a + 7) = tab N g ∧
      ρ.arr (a + 17) = tab n (fun j => if j < k then g (ord (lo + j)) - base
        else (σ.arr (a + 17))[j]?.getD 0)) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [k1Round, Stmt.Assigns]) (by simp [k1Round, Stmt.Assigns])
    (by simp [k1Round, Stmt.Assigns]) hn h1 (by omega)
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨hlo, hb, hQ, hG, by simpa using eq_tab hK⟩
    (fun k ρ hk ⟨hlo', hb', hQ', hG', hK'⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨_, _, _, _, hK'⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · obtain ⟨hk₁, hk₂⟩ := hpos k hk
    have hgk := hg _ hk₂
    wp_simp [k1Round, hi, hlo', hb', hQ', hG', hK', getD_tab _ hk₁, getD_tab _ hk₂, set_tab]
    refine ⟨by omega, by simp; omega, by simp; omega, by omega, by simp; omega, le_rfl,
      tab_congr fun j _ => ?_⟩
    rw [Function.update_apply]
    by_cases h₁ : j = k
    · subst h₁; simp
    · simp only [h₁, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · rw [hK']
    exact tab_congr fun j hj => by simp [hj]

/-! ### The new ranks -/

/-- One round of the writing pass: `RK[ORD[lo + i]] := RK2[i]`. -/
def writeRound (t a RK : ℕ) : Stmt :=
  .seq (.alu .add (t + 30) (t + 25) (t + 28)) <| .seq (.load (t + 31) (a + 4) (t + 30)) <|
    .seq (.load (t + 32) (a + 40) (t + 28)) (.store RK (t + 31) (t + 32))

/-- The writing pass over the `n` vertices of the level. -/
def writePass (t a RK : ℕ) : Stmt := forLoop (t + 28) (t + 24) (t + 29) (t + 1) (writeRound t a RK)

/-- The writing pass stores the new ranks `f v` of the vertices `v` of the level, in at most
`7 n + 3` operations. -/
theorem writePass_wp {t a RK N n lo : ℕ} {f r2 rk ord : ℕ → ℕ} {σ : HState}
    (h1 : σ.var (t + 1) = 1) (hn : σ.var (t + 24) = n) (hlo : σ.var (t + 25) = lo)
    (hQ : σ.arr (a + 4) = tab N ord) (hR2 : σ.arr (a + 40) = tab n r2)
    (hR : σ.arr RK = tab N rk) (hRQ : RK ≠ a + 4) (hR2R : RK ≠ a + 40)
    (hpos : ∀ i < n, lo + i < N ∧ ord (lo + i) < N) (hr2 : ∀ i < n, r2 i = f (ord (lo + i)))
    (hw : N + 1 < 2 ^ w) :
    WP w (writePass t a RK) (fun c τ => c ≤ 7 * n + 3 ∧
      τ.arr RK = tab N (fun v => if v ∈ (List.range n).map (fun i => ord (lo + i)) then f v
        else rk v) ∧
      Keeps (win t 28 35) (· = RK) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine ((?_ : WP w (writePass t a RK) (fun c τ => c ≤ 7 * n + 3 ∧
      τ.arr RK = tab N (fun v => if v ∈ (List.range n).map (fun i => ord (lo + i)) then f v
        else rk v)) σ).frame'.used_frame
        fun B _ => by simp [writePass, writeRound, forLoop, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hτ⟩, hf⟩, hu⟩ => ⟨hc, hτ, hf.keeps (fun x h => by
        simp only [writePass, writeRound, forLoop, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by simpa [writePass, writeRound, forLoop, Stmt.Writes] using h)
      (by simp [writePass, writeRound, forLoop, Stmt.Reads])
      (by simp [writePass, writeRound, forLoop, Stmt.Prints])
      (by simp [writePass, writeRound, forLoop, Stmt.Moves]), hf.live, hu⟩
  have hnN : n ≤ N := by
    by_contra h
    have := (hpos (n - 1) (by omega)).1
    omega
  refine forLoop_wp_const n (fun k ρ => ρ.var (t + 25) = lo ∧ ρ.arr (a + 4) = tab N ord ∧
      ρ.arr (a + 40) = tab n r2 ∧ ρ.arr RK = tab N (fun v =>
        if v ∈ (List.range k).map (fun i => ord (lo + i)) then f v else rk v)) 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [writeRound, Stmt.Assigns]) (by simp [writeRound, Stmt.Assigns])
    (by simp [writeRound, Stmt.Assigns]) hn h1 (by omega)
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨hlo, hQ, hR2, by simpa using hR⟩ (fun k ρ hk ⟨hlo', hQ', hR2', hR'⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨_, _, _, hR'⟩ _ _ _ _ => ⟨by omega, hR'⟩)
  obtain ⟨hk₁, hk₂⟩ := hpos k hk
  wp_simp [writeRound, hi, hlo', hQ', hR2', hR', hRQ, hR2R, Ne.symm hRQ, Ne.symm hR2R,
    getD_tab _ hk₁, getD_tab _ hk, set_tab]
  refine ⟨by omega, by simp; omega, by simp; omega, by simp; omega, le_rfl,
    tab_congr fun v _ => ?_⟩
  rw [Function.update_apply]
  by_cases h₁ : v = ord (lo + k)
  · subst h₁; simp [hr2 k hk, List.range_succ]
  · simp [h₁, List.range_succ]

end GraphLinear.KernelMachine.ForestRank
