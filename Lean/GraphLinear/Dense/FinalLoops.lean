import GraphLinear.Dense.Code

/-!
# The loops of the final naming

The final naming of the propagation phase (propagation def::steps) on the word RAM works on the
enumeration `L` of the active vertices (array `d + 5`) with their colours `K` (array `d + 6`),
`s` entries each, the colours below `s`. Three counting loops over `s` entries, with the
scratch arrays `d + 20` (the cell sizes) and `d + 21` (a member of every cell):

* `countLoop_wp`: the size of the cell of every colour, a member of it, and the colour of every
  active vertex `x` stored at `d[x]`, in at most `10 s + 3` operations;
* `markLoop_wp`: the mark `1` of an active vertex in a cell of at least two vertices and `0` of
  one in a singleton cell, stored at `d + 4` at its own index, in at most `8 s + 3` operations;
* `nameLoop_wp`: the members of the singleton cells in the order of their colours appended to
  the names (array `d + 3`, their number in the variable `v + 6`), in at most `9 s + 3`
  operations.

The loops use the variables `v + 21, …, v + 26`.
-/

namespace GraphLinear.Dense

open Machine Structured

namespace FinalStage

/-- One round of the counting loop: `x := L[i]`, `k := K[i]`, `cnt[k] += 1`, `who[k] := x`,
`d[x] := k`. -/
def countBody (t v d : ℕ) : Stmt :=
  .seq (.load (v + 23) (d + 5) (v + 21)) <| .seq (.load (v + 24) (d + 6) (v + 21)) <|
  .seq (.load (v + 25) (d + 20) (v + 24)) <| .seq (.alu .add (v + 25) (v + 25) (t + 4)) <|
  .seq (.store (d + 20) (v + 24) (v + 25)) <| .seq (.store (d + 21) (v + 24) (v + 23)) <|
    .store d (v + 23) (v + 24)

/-- One round of the marking loop: `x := L[i]`, `mark[x] := (1 < cnt[K[i]])`. -/
def markBody (t v d : ℕ) : Stmt :=
  .seq (.load (v + 23) (d + 5) (v + 21)) <| .seq (.load (v + 24) (d + 6) (v + 21)) <|
  .seq (.load (v + 25) (d + 20) (v + 24)) <| .seq (.alu .lt (v + 26) (t + 4) (v + 25)) <|
    .store (d + 4) (v + 23) (v + 26)

/-- One round of the naming loop over the colours `k`: if `cnt[k] = 1`, append `who[k]` to the
names. -/
def nameBody (t v d : ℕ) : Stmt :=
  .seq (.load (v + 25) (d + 20) (v + 21)) <| .seq (.alu .eq (v + 26) (v + 25) (t + 4)) <|
    .ite (v + 26)
      (.seq (.load (v + 23) (d + 21) (v + 21)) <| .seq (.store (d + 3) (v + 6) (v + 23)) <|
        .alu .add (v + 6) (v + 6) (t + 4))
      .skip

/-- A loop over the `s` active entries (`s` in the variable `v + 7`). -/
def actLoop (t v : ℕ) (body : Stmt) : Stmt := forLoop (v + 21) (v + 7) (v + 22) (t + 4) body

/-- The members of the singleton cells among the colours below `k`, in the order of their
colours: the entries `who[j]` for the colours `j < k` of exactly one entry of `K`. -/
def batchVals (K who : List ℕ) (k : ℕ) : List ℕ :=
  ((List.range k).filter fun j => K.count j = 1).map fun j => who[j]?.getD 0

theorem batchVals_succ (K who : List ℕ) (k : ℕ) :
    batchVals K who (k + 1) =
      batchVals K who k ++ if K.count k = 1 then [who[k]?.getD 0] else [] := by
  unfold batchVals
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases h : K.count k = 1 <;> simp [h]

theorem length_batchVals_mono (K who : List ℕ) {k k' : ℕ} (h : k ≤ k') :
    (batchVals K who k).length ≤ (batchVals K who k').length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [batchVals_succ, List.length_append]
    omega

/-- An entry of an array whose first `s` entries are `L`. -/
theorem getD_of_take {A L : List ℕ} {s i : ℕ} (h : A.take s = L) (hi : i < s) :
    A[i]?.getD 0 = L.getD i 0 := by
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

theorem le_length_of_take {A L : List ℕ} {s : ℕ} (h : A.take s = L) (hL : L.length = s) :
    s ≤ A.length := by
  have := congrArg List.length h
  rw [List.length_take, hL] at this
  omega

/-- Storing at the end of a prefix extends the prefix. -/
theorem take_set_succ {A : List ℕ} {N x : ℕ} (h : N < A.length) :
    (A.set N x).take (N + 1) = A.take N ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self h]
  rfl

theorem getD_eq {L : List ℕ} {i : ℕ} (h : i < L.length) : L.getD i 0 = L[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem getD_mem {L : List ℕ} {i : ℕ} (h : i < L.length) : L.getD i 0 ∈ L := by
  rw [getD_eq h]
  exact List.getElem_mem _

theorem count_take_succ {K : List ℕ} {i : ℕ} (hi : i < K.length) (k : ℕ) :
    (K.take (i + 1)).count k = (K.take i).count k + if K.getD i 0 = k then 1 else 0 := by
  have e : K.take (i + 1) = K.take i ++ [K[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    rfl
  rw [e, getD_eq hi, List.count_append]
  by_cases h : K[i] = k
  · subst h; simp
  · simp [h]

theorem mem_take_succ {K : List ℕ} {i : ℕ} (hi : i < K.length) (k : ℕ) :
    k ∈ K.take (i + 1) ↔ k ∈ K.take i ∨ K.getD i 0 = k := by
  have e : K.take (i + 1) = K.take i ++ [K[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    rfl
  rw [e, getD_eq hi, List.mem_append, List.mem_singleton]
  exact or_congr_right eq_comm

/-- The entries of a duplicate-free list at distinct positions differ. -/
theorem getD_ne_of_nodup {L : List ℕ} (hnd : L.Nodup) {i j : ℕ} (hi : i < L.length)
    (hj : j < L.length) (hij : j ≠ i) : L.getD j 0 ≠ L.getD i 0 := by
  rw [getD_eq hi, getD_eq hj]
  exact fun e => hij ((List.Nodup.getElem_inj_iff hnd).1 e)

variable {w : ℕ}

/-- **The counting loop.** -/
theorem countLoop_wp {t v d n s : ℕ} {L K : List ℕ} {σ : HState}
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (h1 : σ.var (t + 4) = 1) (hs : σ.var (v + 7) = s)
    (hL : L.length = s) (hK : K.length = s) (hLn : ∀ x ∈ L, x < n) (hKs : ∀ k ∈ K, k < s)
    (hnd : L.Nodup) (h5 : (σ.arr (d + 5)).take s = L) (h6 : (σ.arr (d + 6)).take s = K)
    (hd : (σ.arr d).length = n) (hA1 : σ.arr (d + 20) = tab s fun _ => 0)
    (hA2 : (σ.arr (d + 21)).length = s) (hw : s + 2 < 2 ^ w) :
    WP w (actLoop t v (countBody t v d)) (fun c τ => c ≤ 10 * s + 3 ∧
      τ.arr (d + 20) = tab s (fun k => K.count k) ∧ (τ.arr (d + 21)).length = s ∧
      (∀ k ∈ K, ∃ j < s, K.getD j 0 = k ∧ (τ.arr (d + 21))[k]?.getD 0 = L.getD j 0) ∧
      (τ.arr d).length = n ∧ ∀ j < s, (τ.arr d)[L.getD j 0]? = some (K.getD j 0)) σ := by
  have t21 : t + 4 ≠ v + 21 := by omega
  have t22 : t + 4 ≠ v + 22 := by omega
  have t23 : t + 4 ≠ v + 23 := by omega
  have t24 : t + 4 ≠ v + 24 := by omega
  have t25 : t + 4 ≠ v + 25 := by omega
  have hs5 := le_length_of_take h5 hL
  have hs6 := le_length_of_take h6 hK
  refine forLoop_wp_const s (fun i ρ => ρ.arr (d + 5) = σ.arr (d + 5) ∧
      ρ.arr (d + 6) = σ.arr (d + 6) ∧ ρ.arr (d + 20) = tab s (fun k => (K.take i).count k) ∧
      (ρ.arr (d + 21)).length = s ∧
      (∀ k ∈ K.take i, ∃ j < i, K.getD j 0 = k ∧ (ρ.arr (d + 21))[k]?.getD 0 = L.getD j 0) ∧
      (ρ.arr d).length = n ∧ ∀ j < i, (ρ.arr d)[L.getD j 0]? = some (K.getD j 0)) 7
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [countBody, Stmt.Assigns]) (by simp [countBody, Stmt.Assigns])
    (by simp [countBody, Stmt.Assigns]; omega) hs h1 (by omega)
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨rfl, rfl, by simp [hA1], hA2, by simp, hd, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    (fun i ρ hi ⟨e5, e6, eA1, eA2l, eA2, edl, ed⟩ hiv _ h1' => ?_)
    (fun c ρ hc ⟨_, _, eA1, eA2l, eA2, edl, ed⟩ _ _ _ _ => ⟨by omega, ?_, eA2l, ?_, edl, ed⟩)
  · have hx := getD_of_take h5 hi
    have hk := getD_of_take h6 hi
    have hKi : K.getD i 0 < s := hKs _ (getD_mem (by omega))
    have hLi : L.getD i 0 < n := hLn _ (getD_mem (by omega))
    have hcnt : (K.take i).count (K.getD i 0) ≤ i := (List.count_le_length).trans (by simp)
    wp_simp [countBody, hiv, e5, e6, eA1, hx, hk, getD_tab _ hKi, t21, t23, t24, t25, h1']
    refine ⟨by omega, by omega, by simpa using hKi, by omega, by simpa using hKi, by omega,
      by omega, le_rfl, ?_, eA2l, ?_,
      edl, ?_⟩
    · rw [set_tab]
      refine tab_congr fun k _ => ?_
      rw [count_take_succ (by omega), Function.update_apply]
      by_cases e : k = K.getD i 0
      · subst e; simp
      · simp only [e, Ne.symm e, ↓reduceIte, Nat.add_zero]
    · intro k hk'
      rw [mem_take_succ (by omega)] at hk'
      by_cases e : K.getD i 0 = k
      · subst e
        refine ⟨i, by omega, rfl, ?_⟩
        rw [List.getElem?_set_self (by omega)]
        rfl
      · obtain ⟨j, hj, e1, e2⟩ := eA2 k (hk'.resolve_right e)
        refine ⟨j, by omega, e1, ?_⟩
        rw [List.getElem?_set_ne (by omega)]
        exact e2
    · intro j hj
      by_cases e : j = i
      · subst e
        rw [List.getElem?_set_self (by omega)]
      · rw [List.getElem?_set_ne (getD_ne_of_nodup hnd (by omega) (by omega) e).symm]
        exact ed j (by omega)
  · rw [eA1]
    exact tab_congr fun k _ => by rw [List.take_of_length_le (by omega)]
  · intro k hk'
    exact eA2 k (by rw [List.take_of_length_le (by omega)]; exact hk')

/-- **The marking loop.** -/
theorem markLoop_wp {t v d n s : ℕ} {L K : List ℕ} {code g : ℕ → ℕ} {σ : HState}
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (h1 : σ.var (t + 4) = 1) (hs : σ.var (v + 7) = s)
    (hL : L.length = s) (hK : K.length = s) (hLn : ∀ x ∈ L, x < n) (hKs : ∀ k ∈ K, k < s)
    (h5 : (σ.arr (d + 5)).take s = L) (h6 : (σ.arr (d + 6)).take s = K)
    (hA1 : σ.arr (d + 20) = tab s (fun k => K.count k)) (h4 : σ.arr (d + 4) = tab n code)
    (hg : ∀ j < s, g (L.getD j 0) = if 1 < K.count (K.getD j 0) then 1 else 0)
    (hw : s + 2 < 2 ^ w) :
    WP w (actLoop t v (markBody t v d)) (fun c τ => c ≤ 8 * s + 3 ∧
      τ.arr (d + 4) = tab n (fun y => if y ∈ L then g y else code y)) σ := by
  have t23 : t + 4 ≠ v + 23 := by omega
  have t24 : t + 4 ≠ v + 24 := by omega
  have t25 : t + 4 ≠ v + 25 := by omega
  have hs5 := le_length_of_take h5 hL
  have hs6 := le_length_of_take h6 hK
  refine forLoop_wp_const s (fun i ρ => ρ.arr (d + 5) = σ.arr (d + 5) ∧
      ρ.arr (d + 6) = σ.arr (d + 6) ∧ ρ.arr (d + 20) = σ.arr (d + 20) ∧
      ρ.arr (d + 4) = tab n (fun y => if y ∈ L.take i then g y else code y)) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [markBody, Stmt.Assigns]) (by simp [markBody, Stmt.Assigns])
    (by simp [markBody, Stmt.Assigns]; omega) hs h1 (by omega)
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨rfl, rfl, rfl, by simp [h4]⟩
    (fun i ρ hi ⟨e5, e6, eA1, e4⟩ hiv _ h1' => ?_)
    (fun c ρ hc ⟨_, _, _, e4⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · have hx := getD_of_take h5 hi
    have hk := getD_of_take h6 hi
    have hKi : K.getD i 0 < s := hKs _ (getD_mem (by omega))
    have hLi : L.getD i 0 < n := hLn _ (getD_mem (by omega))
    wp_simp [markBody, hiv, e5, e6, eA1, e4, hA1, hx, hk, getD_tab _ hKi, t23, t24, t25, h1']
    refine ⟨by omega, by omega, by simpa using hKi, by split_ifs <;> omega,
      by simpa using hLi, le_rfl, ?_⟩
    rw [set_tab]
    refine tab_congr fun y _ => ?_
    have hm := mem_take_succ (K := L) (i := i) (by omega) y
    simp only [Function.update_apply, hm]
    by_cases e : y = L.getD i 0
    · subst e
      simp only [↓reduceIte, or_true, hg i hi]
    · simp only [e, ↓reduceIte, Ne.symm e, or_false]
  · rw [e4]
    exact tab_congr fun y _ => by rw [List.take_of_length_le (by omega)]

/-- **The naming loop.** -/
theorem nameLoop_wp {t v d n s N0 : ℕ} {K P : List ℕ} {σ : HState}
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (h1 : σ.var (t + 4) = 1) (hs : σ.var (v + 7) = s)
    (hA1 : σ.arr (d + 20) = tab s (fun k => K.count k)) (hN : σ.var (v + 6) = N0)
    (h3 : (σ.arr (d + 3)).take N0 = P) (h3l : (σ.arr (d + 3)).length = n)
    (hA2 : (σ.arr (d + 21)).length = s) (hsn : s ≤ n)
    (hcap : N0 + (batchVals K (σ.arr (d + 21)) s).length ≤ n) (hw : n + 2 < 2 ^ w) :
    WP w (actLoop t v (nameBody t v d)) (fun c τ => c ≤ 9 * s + 3 ∧
      τ.var (v + 6) = N0 + (batchVals K (σ.arr (d + 21)) s).length ∧
      (τ.arr (d + 3)).take (N0 + (batchVals K (σ.arr (d + 21)) s).length) =
        P ++ batchVals K (σ.arr (d + 21)) s ∧
      (τ.arr (d + 3)).length = n) σ := by
  have t6 : t + 4 ≠ v + 6 := by omega
  have t23 : t + 4 ≠ v + 23 := by omega
  have t25 : t + 4 ≠ v + 25 := by omega
  have t26 : t + 4 ≠ v + 26 := by omega
  refine forLoop_wp_const s (fun k ρ => ρ.arr (d + 20) = σ.arr (d + 20) ∧
      ρ.arr (d + 21) = σ.arr (d + 21) ∧
      ρ.var (v + 6) = N0 + (batchVals K (σ.arr (d + 21)) k).length ∧
      (ρ.arr (d + 3)).take (N0 + (batchVals K (σ.arr (d + 21)) k).length) =
        P ++ batchVals K (σ.arr (d + 21)) k ∧
      (ρ.arr (d + 3)).length = n) 6
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [nameBody, Stmt.Assigns]) (by simp [nameBody, Stmt.Assigns])
    (by simp [nameBody, Stmt.Assigns]; omega) hs h1 (by omega)
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨rfl, rfl, by simp [batchVals, hN], by simp [batchVals, h3], h3l⟩
    (fun k ρ hk ⟨eA1, eA2, e6, e3, e3l⟩ hiv _ h1' => ?_)
    (fun c ρ hc ⟨_, _, e6, e3, e3l⟩ _ _ _ _ => ⟨by omega, e6, e3, e3l⟩)
  have hle := length_batchVals_mono K (σ.arr (d + 21)) (show k + 1 ≤ s by omega)
  rw [batchVals_succ] at hle
  by_cases hc : K.count k = 1
  · simp only [hc, ↓reduceIte, List.length_append, List.length_singleton] at hle
    wp_simp [nameBody, hiv, eA1, eA2, hA1, getD_tab _ hk, h1', hc, e6, t6, t23, t25, t26]
    refine ⟨by simpa using hk, by omega, by omega, by omega, by omega, le_rfl, ?_, ?_, e3l⟩
    · simp only [batchVals_succ, hc, ↓reduceIte, List.length_append, List.length_singleton]
      omega
    · simp only [batchVals_succ, hc, ↓reduceIte, List.length_append, List.length_singleton]
      rw [← Nat.add_assoc, take_set_succ (by omega), e3, List.append_assoc]
  · wp_simp [nameBody, hiv, eA1, eA2, hA1, getD_tab _ hk, h1', hc, e6, t6, t23, t25, t26]
    refine ⟨by simpa using hk, by omega, ?_, ?_, e3l⟩
    · simp only [batchVals_succ, hc, ↓reduceIte, List.append_nil]
    · simp only [batchVals_succ, hc, ↓reduceIte, List.append_nil]
      exact e3

/-- The array `who` holds a member of every cell: for every colour `k` of `K`, the entry `k` is
the vertex `L[j]` of some position `j` of colour `k`. -/
def WhoOK (L K : List ℕ) (s : ℕ) (who : List ℕ) : Prop :=
  who.length = s ∧ ∀ k ∈ K, ∃ j < s, K.getD j 0 = k ∧ who[k]?.getD 0 = L.getD j 0

end FinalStage

open FinalStage in
/-- **The final naming** (propagation def::steps): with the cell sizes in the scratch array
`d + 20` and a member of every cell in the scratch array `d + 21` (`s` cells each, `s` the number
of active vertices), the counting loop, the marking loop and the naming loop. -/
def finalStage (t _a v d : ℕ) : Stmt :=
  .scope (d + 20) (v + 7) <| .scope (d + 21) (v + 7) <|
    .seq (actLoop t v (countBody t v d)) <|
    .seq (actLoop t v (markBody t v d)) (actLoop t v (nameBody t v d))

namespace FinalStage

variable {w : ℕ}

/-- **The final naming on lists**: the run of `finalStage` on an enumeration `L` of the active
vertices with their colours `K` below `s`, in at most `29 s + 11` operations. -/
theorem finalStage_wp {t a v d n s N0 : ℕ} {L K P : List ℕ} {code g : ℕ → ℕ} {σ : HState}
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (h1 : σ.var (t + 4) = 1) (hs : σ.var (v + 7) = s)
    (hL : L.length = s) (hK : K.length = s) (hLn : ∀ x ∈ L, x < n) (hKs : ∀ k ∈ K, k < s)
    (hnd : L.Nodup) (h5 : (σ.arr (d + 5)).take s = L) (h6 : (σ.arr (d + 6)).take s = K)
    (hd : (σ.arr d).length = n) (h4 : σ.arr (d + 4) = tab n code) (hN : σ.var (v + 6) = N0)
    (h3 : (σ.arr (d + 3)).take N0 = P) (h3l : (σ.arr (d + 3)).length = n)
    (hl20 : d + 20 ∉ σ.live) (hl21 : d + 21 ∉ σ.live) (hcap : σ.used + 2 * s < 2 ^ w)
    (hg : ∀ j < s, g (L.getD j 0) = if 1 < K.count (K.getD j 0) then 1 else 0)
    (hB : ∀ who, WhoOK L K s who → N0 + (batchVals K who s).length ≤ n)
    (hsn : s ≤ n) (hw : n + 2 < 2 ^ w) :
    WP w (finalStage t a v d) (fun c τ => c ≤ 29 * s + 11 ∧
      (∃ who, WhoOK L K s who ∧ τ.var (v + 6) = N0 + (batchVals K who s).length ∧
        (τ.arr (d + 3)).take (N0 + (batchVals K who s).length) = P ++ batchVals K who s) ∧
      (τ.arr (d + 3)).length = n ∧
      τ.arr (d + 4) = tab n (fun y => if y ∈ L then g y else code y) ∧
      (τ.arr d).length = n ∧ ∀ j < s, (τ.arr d)[L.getD j 0]? = some (K.getD j 0)) σ := by
  have n20 : d + 20 ≠ d + 21 := by omega
  rw [finalStage, wp_scope]
  refine ⟨hl20, by omega, ?_⟩
  rw [wp_scope]
  refine ⟨by simp [hl21], by rw [HState.used_alloc _ hl20]; simp only [HState.alloc_var]; omega,
    ?_⟩
  set ρ := (σ.alloc (d + 20) (σ.var (v + 7))).alloc (d + 21)
    ((σ.alloc (d + 20) (σ.var (v + 7))).var (v + 7)) with hρ
  have ρv : ρ.var = σ.var := rfl
  have ρa : ∀ B, B ≠ d + 20 → B ≠ d + 21 → ρ.arr B = σ.arr B := fun B h₁ h₂ => by
    simp [hρ, h₁, h₂]
  have ρ20 : ρ.arr (d + 20) = tab s fun _ => 0 := by simp [hρ, hs, replicate_eq_tab]
  have ρ21 : (ρ.arr (d + 21)).length = s := by simp [hρ, hs]
  rw [wp_seq]
  refine ((countLoop_wp hsep (by rw [ρv]; exact h1) (by rw [ρv]; exact hs) hL hK hLn hKs hnd
    (by rw [ρa _ (by omega) (by omega)]; exact h5) (by rw [ρa _ (by omega) (by omega)]; exact h6)
    (by rw [ρa _ (by omega) (by omega)]; exact hd) ρ20 ρ21 (by omega)).frame').mono
    fun c₁ ρ₁ ⟨⟨hc₁, eA1, eA2l, eA2, edl, ed⟩, hf₁⟩ => ?_
  have v₁ : ∀ x, x = t + 4 ∨ x = v + 6 ∨ x = v + 7 → ρ₁.var x = σ.var x := fun x hx =>
    (hf₁.var x (by simp [actLoop, forLoop, countBody, Stmt.Assigns]; omega)).trans (by rw [ρv])
  have a₁ : ∀ B, B ≠ d + 20 → B ≠ d + 21 → B ≠ d → ρ₁.arr B = σ.arr B := fun B b1 b2 b3 =>
    (hf₁.arr B (by simp [actLoop, forLoop, countBody, Stmt.Writes]; omega)).trans
      (ρa B b1 b2)
  rw [wp_seq]
  refine ((markLoop_wp (code := code) (g := g) hsep (by rw [v₁ _ (by omega)]; exact h1)
    (by rw [v₁ _ (by omega)]; exact hs) hL hK hLn hKs
    (by rw [a₁ _ (by omega) (by omega) (by omega)]; exact h5)
    (by rw [a₁ _ (by omega) (by omega) (by omega)]; exact h6) eA1
    (by rw [a₁ _ (by omega) (by omega) (by omega)]; exact h4) hg (by omega)).frame').mono
    fun c₂ ρ₂ ⟨⟨hc₂, e4⟩, hf₂⟩ => ?_
  have v₂ : ∀ x, x = t + 4 ∨ x = v + 6 ∨ x = v + 7 → ρ₂.var x = σ.var x := fun x hx =>
    (hf₂.var x (by simp [actLoop, forLoop, markBody, Stmt.Assigns]; omega)).trans (v₁ x hx)
  have a₂ : ∀ B, B ≠ d + 4 → ρ₂.arr B = ρ₁.arr B := fun B b =>
    hf₂.arr B (by simp [actLoop, forLoop, markBody, Stmt.Writes]; omega)
  have hwho : WhoOK L K s (ρ₁.arr (d + 21)) := ⟨eA2l, eA2⟩
  refine ((nameLoop_wp (K := K) (N0 := N0) (P := P) hsep (by rw [v₂ _ (by omega)]; exact h1)
    (by rw [v₂ _ (by omega)]; exact hs) (by rw [a₂ _ (by omega)]; exact eA1)
    ((v₂ _ (by omega)).trans hN)
    (by rw [a₂ _ (by omega), a₁ _ (by omega) (by omega) (by omega)]; exact h3)
    (by rw [a₂ _ (by omega), a₁ _ (by omega) (by omega) (by omega)]; exact h3l)
    (by rw [a₂ _ (by omega)]; exact eA2l) hsn
    (by rw [a₂ _ (by omega)]; exact hB _ hwho) hw).frame').mono
    fun c₃ ρ₃ ⟨⟨hc₃, e6, e3, e3l⟩, hf₃⟩ => ?_
  have a₃ : ∀ B, B ≠ d + 3 → ρ₃.arr B = ρ₂.arr B := fun B b =>
    hf₃.arr B (by simp [actLoop, forLoop, nameBody, Stmt.Writes]; omega)
  rw [a₂ _ (by omega)] at e6 e3
  simp only [HState.free_arr, HState.free_var, HState.alloc_var, hs,
    show d + 3 ≠ d + 21 by omega, show d + 3 ≠ d + 20 by omega,
    show d + 4 ≠ d + 21 by omega, show d + 4 ≠ d + 20 by omega,
    show d ≠ d + 21 by omega, show d ≠ d + 20 by omega, ↓reduceIte]
  refine ⟨by omega, ⟨_, hwho, e6, e3⟩, e3l, ?_, ?_, ?_⟩
  · rw [a₃ _ (by omega)]; exact e4
  · rw [a₃ _ (by omega), a₂ _ (by omega)]; exact edl
  · rw [a₃ _ (by omega), a₂ _ (by omega)]; exact ed

end FinalStage

end GraphLinear.Dense
