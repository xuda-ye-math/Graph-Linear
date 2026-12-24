import GraphLinear.KernelMachine.BallLayers

/-!
# The kernel procedure on the machine: the search of the ball of one vertex

The search of the ball of radius `d` at a vertex `x` (`searchOne`): the queue is emptied, `x`
is stamped, the arcs at `x` form the first layer, `d` layers are processed (`layerStep`) and the
last layer is compared with the stamps (`finLoop`). The flag `ok` ends as the bit of
`treeBall (outOf koff) hd op x d` (`searchOne_wp`); the queue holds all the layers of depth at
most `d` in turn, so their total length must be at most its capacity `n`.
-/

namespace GraphLinear.KernelMachine

open Machine Structured Routines

namespace BallSearch

variable {w : ℕ}

/-! ### The layers -/

/-- The layers of the unfolding at `x` for incidence lists given by offsets. -/
abbrev lay (koff hd op : ℕ → ℕ) (x : ℕ) : ℕ → List ℕ := layer (outOf koff) hd op x

/-- The arcs of the layers of depth below `i`, in order. -/
def below (koff hd op : ℕ → ℕ) (x i : ℕ) : List ℕ := (List.range i).flatMap (lay koff hd op x)

/-- The vertices stamped after `i` layers: `x` and the heads of the arcs of depth below `i`. -/
def stamped (koff hd op : ℕ → ℕ) (x i : ℕ) : List ℕ :=
  x :: (List.range i).flatMap fun j => (lay koff hd op x j).map hd

variable {koff hd op : ℕ → ℕ} {x : ℕ}

theorem lay_succ (i : ℕ) : lay koff hd op x (i + 1) = next koff hd op (lay koff hd op x i) := rfl

theorem below_succ (i : ℕ) :
    below koff hd op x (i + 1) = below koff hd op x i ++ lay koff hd op x i := by
  simp [below, List.range_succ, List.flatMap_append]

theorem stamped_succ (i : ℕ) :
    stamped koff hd op x (i + 1) = stamped koff hd op x i ++ (lay koff hd op x i).map hd := by
  simp [stamped, List.range_succ, List.flatMap_append]

theorem length_below_mono {i j : ℕ} (h : i ≤ j) :
    (below koff hd op x i).length ≤ (below koff hd op x j).length := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [below, List.range_add, List.flatMap_append]

/-- The arcs of the layers are arcs, and their heads are vertices. -/
theorem mem_lay {n A : ℕ} (hx : x < n) (hko : ∀ v < n, koff v ≤ koff (v + 1) ∧ koff (v + 1) ≤ A)
    (hhd : ∀ j < A, hd j < n) : ∀ i, ∀ j ∈ lay koff hd op x i, j < A ∧ hd j < n
  | 0, j, hj => by
    have hj' : koff x ≤ j ∧ j < koff x + (koff (x + 1) - koff x) := List.mem_range'_1.1 hj
    have := hko x hx
    exact ⟨by omega, hhd j (by omega)⟩
  | i + 1, j, hj => by
    rw [lay_succ, next, List.mem_flatMap] at hj
    obtain ⟨j', hj', hj⟩ := hj
    have hv := (mem_lay hx hko hhd i j' hj').2
    have hj'' : koff (hd j') ≤ j ∧ j < koff (hd j') + (koff (hd j' + 1) - koff (hd j')) :=
      List.mem_range'_1.1 (List.mem_filter.1 hj).1
    have := hko _ hv
    exact ⟨by omega, hhd j (by omega)⟩

/-- The bit of the last test is the bit of `treeBall`. -/
theorem finOf_stamped (d : ℕ) :
    finOf hd (stamped koff hd op x d) (lay koff hd op x d) =
      if treeBall (outOf koff) hd op x d = true then 1 else 0 := by
  simp [finOf, stamped, treeBall, List.all_eq_true]

/-! ### The search -/

/-- **The search of the ball of radius `d`** (in `t + 1317`) at the vertex in `t + 1305` with the
stamp in `t + 1306`. -/
def searchOne (t a : ℕ) : Stmt :=
  .seq (.const (t + 1308) 0) <| .seq (.const (t + 1309) 0) <| .seq (.const (t + 1307) 1) <|
  .seq (.store (a + 1100) (t + 1305) (t + 1306)) <|
  .seq (.load (t + 1310) (a + 1004) (t + 1305)) <|
  .seq (.alu .add (t + 1311) (t + 1305) (t + 4)) <|
  .seq (.load (t + 1312) (a + 1004) (t + 1311)) <|
  .seq (.alu .sub (t + 1330) (t + 1312) (t + 1310)) <|
  .seq (.alu .add (t + 1329) (t + 1310) (t + 1330)) <|
  .seq (expLoop t a) <|
  .seq (forLoop (t + 1313) (t + 1317) (t + 1314) (t + 4) (layerStep t a)) <|
  finLoop t a

theorem searchOne_wp {t a n A s Δ d : ℕ} {M0 : ℕ → ℕ} {ρ : HState}
    (hx : x < n) (h1 : ρ.var (t + 4) = 1) (hxv : ρ.var (t + 1305) = x)
    (hs : ρ.var (t + 1306) = s) (hdv : ρ.var (t + 1317) = d)
    (hK : ρ.arr (a + 1004) = tab (n + 1) koff) (hH : ρ.arr (a + 1006) = tab A hd)
    (hO : ρ.arr (a + 1007) = tab A op) (hM : ρ.arr (a + 1100) = tab n M0)
    (hQ : (ρ.arr (a + 1101)).length = n)
    (hko : ∀ v < n, koff v ≤ koff (v + 1) ∧ koff (v + 1) ≤ A) (hhd : ∀ j < A, hd j < n)
    (hdeg : ∀ v < n, (outOf koff v).length ≤ Δ) (hM0 : ∀ v < n, M0 v < s)
    (hcap : (below koff hd op x (d + 1)).length ≤ n)
    (hw : A + n + 1 < 2 ^ w) (hws : s < 2 ^ w) (hwd : d + 1 < 2 ^ w) :
    WP w (searchOne t a) (fun c τ => c ≤ 30 + 8 * Δ +
        ∑ i ∈ Finset.range d, ((lay koff hd op x i).length * (18 + 8 * Δ) + 7) +
        9 * (lay koff hd op x d).length ∧
      τ.var (t + 1307) = (if treeBall (outOf koff) hd op x d = true then 1 else 0) ∧
      τ.arr (a + 1100) = marks n s M0 (stamped koff hd op x d) ∧
      (τ.arr (a + 1101)).length = n ∧
      Keeps (win t 1307 1334) (fun B => B = a + 1100 ∨ B = a + 1101) ρ τ) ρ := by
  have hM' : ρ.arr (a + 1100) = marks n s M0 [] := by rw [hM]; simp [marks]
  have hkx := hko x hx
  have hdx : koff (x + 1) - koff x ≤ Δ := by simpa [outOf] using hdeg x hx
  rw [searchOne]
  wp_simp [hxv, hs, h1, hK, hM', getD_tab koff (show x < n + 1 by omega),
    getD_tab koff (show x + 1 < n + 1 by omega), marks_set]
  refine ⟨by omega, by simp; omega, by simp; omega, by omega, by simp; omega, by omega, by omega,
    ?_⟩
  have hW : ∀ i, 1307 ≤ i ∧ i < 1334 → win t 1307 1334 (t + i) :=
    fun i h => ⟨Nat.add_le_add_left h.1 t, Nat.add_lt_add_left h.2 t⟩
  set ρ₁ := ((((((((ρ.setVar (t + 1308) 0).setVar (t + 1309) 0).setVar (t + 1307) 1).setArr
    (a + 1100) (marks n s M0 [x])).setVar (t + 1310) (koff x)).setVar (t + 1311) (x + 1)).setVar
    (t + 1312) (koff (x + 1))).setVar (t + 1330) (koff (x + 1) - koff x)).setVar (t + 1329)
    (koff x + (koff (x + 1) - koff x)) with hρ₁
  have K₁ : Keeps (win t 1307 1334) (fun B => B = a + 1100 ∨ B = a + 1101) ρ ρ₁ := by
    rw [hρ₁]
    exact (((((((((Keeps.refl ρ).setVar (hW 1308 (by decide)) _).setVar
      (hW 1309 (by decide)) _).setVar (hW 1307 (by decide)) _).setArr (Or.inl rfl) _).setVar
      (hW 1310 (by decide)) _).setVar (hW 1311 (by decide)) _).setVar
      (hW 1312 (by decide)) _).setVar (hW 1330 (by decide)) _).setVar (hW 1329 (by decide)) _
  have hq₀ : QueueAt (a + 1101) (t + 1308) (t + 1309) n [] [] ρ₁ :=
    QueueAt.empty (by simp [hρ₁, hQ]) (by simp [hρ₁]) (by simp [hρ₁])
  have hfil : (List.range' (koff x) (koff (x + 1) - koff x)).filter
      (· ≠ koff x + (koff (x + 1) - koff x)) = lay koff hd op x 0 := by
    rw [List.filter_eq_self.2]
    · rfl
    · intro j hj
      have := List.mem_range'_1.1 hj
      simp only [ne_eq, decide_eq_true_eq]
      omega
  have hb1 : (below koff hd op x 1).length ≤ (below koff hd op x (d + 1)).length :=
    length_below_mono (by omega)
  have hl0 : below koff hd op x 1 = lay koff hd op x 0 := by simp [below]
  rw [hl0] at hb1
  have hmem := mem_lay (op := op) hx hko hhd
  refine ((expLoop_wp (lo := koff x) (cnt := koff (x + 1) - koff x)
    (o := koff x + (koff (x + 1) - koff x)) hq₀ (by simp [hρ₁, h1]) (by simp [hρ₁])
    (by simp [hρ₁]) (by simp [hρ₁]) (by simp only [hfil]; simp; omega) (by omega)
    (by omega)).frame').mono fun c₁ ρ₂ ⟨⟨hc₁, hq₁⟩, F₁⟩ => ?_
  rw [List.nil_append, hfil] at hq₁
  have K₂ : Keeps (win t 1307 1334) (fun B => B = a + 1100 ∨ B = a + 1101) ρ₁ ρ₂ :=
    F₁.keeps (fun x h => by
        simp [expLoop, forLoop, expRound, enq, Stmt.Assigns] at h
        simp only [win]
        omega)
      (fun B h => by simp [expLoop, forLoop, expRound, enq, Stmt.Writes] at h; exact Or.inr h)
      (by simp [expLoop, forLoop, expRound, enq, Stmt.Reads])
      (by simp [expLoop, forLoop, expRound, enq, Stmt.Prints])
      (by simp [expLoop, forLoop, expRound, enq, Stmt.Moves])
  have K₁₂ := K₁.trans K₂
  have h2d : ρ₂.var (t + 1317) = d := by
    rw [F₁.var _ (by simp [expLoop, forLoop, expRound, enq, Stmt.Assigns])]
    simp [hρ₁, hdv]
  have h21 : ρ₂.var (t + 4) = 1 := (K₁₂.var _ (by simp [win])).trans h1
  have hM₂ : ρ₂.arr (a + 1100) = marks n s M0 (stamped koff hd op x 0) := by
    rw [F₁.arr _ (by simp [expLoop, forLoop, expRound, enq, Stmt.Writes])]
    simp [hρ₁, stamped]
  have hok₂ : ρ₂.var (t + 1307) = okOf (stamped koff hd op x 0) := by
    rw [F₁.var _ (by simp [expLoop, forLoop, expRound, enq, Stmt.Assigns])]
    simp [hρ₁, stamped, okOf]
  refine forLoop_wp d (fun i ρ' =>
      QueueAt (a + 1101) (t + 1308) (t + 1309) n (below koff hd op x i) (lay koff hd op x i) ρ' ∧
      ρ'.arr (a + 1100) = marks n s M0 (stamped koff hd op x i) ∧
      ρ'.var (t + 1307) = okOf (stamped koff hd op x i) ∧
      Keeps (win t 1307 1334) (fun B => B = a + 1100 ∨ B = a + 1101) ρ ρ')
    (fun i => (lay koff hd op x i).length * (18 + 8 * Δ) + 4)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [layerStep, arcStep, expLoop, forLoop, expRound, enq, deq, Stmt.Assigns])
    (by simp [layerStep, arcStep, expLoop, forLoop, expRound, enq, deq, Stmt.Assigns])
    (by simp [layerStep, arcStep, expLoop, forLoop, expRound, enq, deq, Stmt.Assigns])
    h2d h21 hwd
    (fun i ρ' v ⟨h1, h2, h3, h4⟩ => ⟨h1.setVar (by omega) (by omega) v, by simpa using h2,
      by simpa using h3, h4.setVar (hW 1313 (by decide)) v⟩)
    (fun i ρ' v ⟨h1, h2, h3, h4⟩ => ⟨h1.setVar (by omega) (by omega) v, by simpa using h2,
      by simpa using h3, h4.setVar (hW 1314 (by decide)) v⟩)
    ⟨by simpa [below] using hq₁, hM₂, hok₂, K₁₂⟩
    (fun i ρ' hi ⟨hq', hM', hok', K'⟩ _ _ h1' => ?_)
    (fun c ρ' hc ⟨hq', hM', hok', K'⟩ _ _ _ h1' => ?_)
  · have hcap' : (below koff hd op x i).length + (lay koff hd op x i).length +
        (next koff hd op (lay koff hd op x i)).length ≤ n := by
      have := length_below_mono (koff := koff) (hd := hd) (op := op) (x := x)
        (show i + 1 + 1 ≤ d + 1 by omega)
      rw [below_succ, below_succ, lay_succ] at this
      simp only [List.length_append] at this
      omega
    refine (layerStep_wp hq' h1' ((K'.var _ (by simp [win])).trans hs) hok'
      ((K'.arr _ (by simp)).trans hK) ((K'.arr _ (by simp)).trans hH)
      ((K'.arr _ (by simp)).trans hO) hM' (hmem i) hko hdeg hM0 hcap' hw hws).mono
      fun c τ ⟨hc, hqτ, hMτ, hokτ, Kτ⟩ => ⟨hc, ?_, ?_, ?_, K'.trans Kτ⟩
    · rw [below_succ, lay_succ]
      exact hqτ
    · rw [stamped_succ]
      exact hMτ
    · rw [stamped_succ]
      exact hokτ
  · refine (finLoop_wp hq' h1' ((K'.var _ (by simp [win])).trans hs) hok'
      ((K'.arr _ (by simp)).trans hH) hM' (hmem d) hM0 (by omega)).mono
      fun c' τ ⟨hc', hokτ, Kτ⟩ => ⟨?_, by rw [hokτ, finOf_stamped], by rw [Kτ.arr _ id]; exact hM',
        by rw [Kτ.arr _ id, hq'.length_eq], K'.trans (Kτ.mono (fun _ h => h) fun _ h => h.elim)⟩
    have hsum : ∑ k ∈ Finset.range d, ((lay koff hd op x k).length * (18 + 8 * Δ) + 4 + 3) =
        ∑ i ∈ Finset.range d, ((lay koff hd op x i).length * (18 + 8 * Δ) + 7) :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [hsum] at hc
    omega

/-! ### The cost of one search -/

/-- The geometric bound `Δ + Δ² + ⋯ + Δᵏ + 1 ≤ (1 + Δ)ᵏ`. -/
theorem sum_pow_succ_add_one_le (Δ : ℕ) :
    ∀ k, ∑ i ∈ Finset.range k, Δ ^ (i + 1) + 1 ≤ (1 + Δ) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := sum_pow_succ_add_one_le Δ k
    have hp : Δ ^ k ≤ (1 + Δ) ^ k := Nat.pow_le_pow_left (by omega) k
    have hm := Nat.mul_le_mul_right Δ hp
    rw [Finset.sum_range_succ, pow_succ, pow_succ]
    nlinarith

/-- **The cost of one search** is at most `64 (1 + Δ) ^ (d + 2)` when the layer of depth `i` has
at most `Δ ^ (i + 1)` arcs and `Δ ≥ 1`. -/
theorem searchCost_le {Δ d : ℕ} {f : ℕ → ℕ} (hΔ : 1 ≤ Δ) (hf : ∀ i, f i ≤ Δ ^ (i + 1)) :
    30 + 8 * Δ + ∑ i ∈ Finset.range d, (f i * (18 + 8 * Δ) + 7) + 9 * f d ≤
      64 * (1 + Δ) ^ (d + 2) := by
  have hg := sum_pow_succ_add_one_le Δ d
  have hs : ∑ i ∈ Finset.range d, (f i * (18 + 8 * Δ) + 7) =
      (∑ i ∈ Finset.range d, f i) * (18 + 8 * Δ) + 7 * d := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    simp [mul_comm]
  have hfs : ∑ i ∈ Finset.range d, f i ≤ ∑ i ∈ Finset.range d, Δ ^ (i + 1) :=
    Finset.sum_le_sum fun i _ => hf i
  have hP2 : 2 ^ d ≤ (1 + Δ) ^ d := Nat.pow_le_pow_left (by omega) d
  have hd2 : d < 2 ^ d := Nat.lt_two_pow_self
  have hfd : f d ≤ (1 + Δ) ^ d * (1 + Δ) := by
    refine (hf d).trans ?_
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_left Δ 1) d) (Nat.le_add_left Δ 1)
  have e : (1 + Δ) ^ (d + 2) = (1 + Δ) ^ d * (1 + Δ) * (1 + Δ) := by ring
  rw [hs, e]
  set P := (1 + Δ) ^ d
  set S := ∑ i ∈ Finset.range d, f i
  have h1 : S * (18 + 8 * Δ) ≤ P * (18 + 8 * Δ) := Nat.mul_le_mul_right _ (by omega)
  have h2 : P * (1 + Δ) * 2 ≤ P * (1 + Δ) * (1 + Δ) := Nat.mul_le_mul_left _ (by omega)
  have h3 : 1 + Δ ≤ P * (1 + Δ) := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

end BallSearch

end GraphLinear.KernelMachine
