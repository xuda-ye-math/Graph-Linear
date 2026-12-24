import GraphLinear.Pilot.EdgeList
import GraphLinear.Routines.SortSpec
import GraphLinear.Structured.ForLoop
import GraphLinear.Structured.IncidenceFill

/-!
# The keys and the passes of the canonical edge list

The canonical edge list `canonPairs Π es` is computed on the word RAM from the stored edges `es`
(array `a`) and the numbering `Π` (array `a + 4`) by a radix sort of the indices of the edges.
This module holds the functional statement and the two passes around the sort:

* `canonPair π e`: the edge `e` renamed by `π` and oriented as `(min, max)`; `canonKey π es i`:
  the renamed oriented `i`-th stored edge, whose two components are the sort keys of `i`;
* `map_sortIdx_canonKey`: the indices sorted by the combined key `K₁ K + K₂`, read through the
  renamed oriented pairs, are `canonPairs π es`. The lexicographic order of pairs is total and
  antisymmetric, so a sorted permutation is unique, duplicate pairs included;
* `edgeKeyPass_wp`: the key arrays `K₁ = a + 80` and `K₂ = a + 81` receive
  `min (Π[u_j], Π[v_j])` and `max (Π[u_j], Π[v_j])`, in `13 m + 3` operations;
* `pairOutPass_wp`: for the sorted indices `s_i` (array `a + 86`), `L = a + 11` receives
  `L[2 i] = K₁[s_i]` and `L[2 i + 1] = K₂[s_i]`, in `10 m + 3` operations.
-/

namespace GraphLinear.Pilot

open Machine Structured Structured.Incidence Routines

variable {w : ℕ}

/-! ### The keys of the renamed edges -/

/-- The edge `e` renamed by `π` and oriented as `(min, max)`. -/
def canonPair (π : ℕ → ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (min (π e.1) (π e.2), max (π e.1) (π e.2))

/-- The `i`-th stored edge renamed and oriented (`(0, 0)` out of range): its components are the
two sort keys of the index `i`. -/
def canonKey (π : ℕ → ℕ) (es : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ := canonPair π (es.getD i (0, 0))

theorem map_range_canonKey (π : ℕ → ℕ) (es : List (ℕ × ℕ)) :
    (List.range es.length).map (canonKey π es) = es.map (canonPair π) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_map, List.length_range] at h₁
  simp [canonKey, List.getElem?_eq_getElem h₁]

theorem canonKey_lt {π : ℕ → ℕ} {es : List (ℕ × ℕ)} {K i : ℕ}
    (hK : ∀ e ∈ es, π e.1 < K ∧ π e.2 < K) (hi : i < es.length) :
    (canonKey π es i).1 < K ∧ (canonKey π es i).2 < K := by
  have he : es.getD i (0, 0) ∈ es := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have := hK _ he
  simp only [canonKey, canonPair]
  omega

/-- A combined key `a K + b` with `b < K` compares lexicographically. -/
theorem lex_of_combine_le {a₁ b₁ a₂ b₂ K : ℕ} (h₂ : b₂ < K)
    (h : a₁ * K + b₁ ≤ a₂ * K + b₂) : a₁ < a₂ ∨ a₁ = a₂ ∧ b₁ ≤ b₂ := by
  rcases lt_trichotomy a₁ a₂ with h' | rfl | h'
  · exact Or.inl h'
  · exact Or.inr ⟨rfl, by omega⟩
  · exfalso
    have : (a₂ + 1) * K ≤ a₁ * K := Nat.mul_le_mul_right K h'
    have e : (a₂ + 1) * K = a₂ * K + K := by ring
    omega

/-- The combined key `K₁ K + K₂` of an index is below `K²`. -/
theorem canonKey_combine_lt {π : ℕ → ℕ} {es : List (ℕ × ℕ)} {K i : ℕ}
    (hK : ∀ e ∈ es, π e.1 < K ∧ π e.2 < K) (hi : i < es.length) :
    (canonKey π es i).1 * K + (canonKey π es i).2 < K * K := by
  obtain ⟨h1, h2⟩ := canonKey_lt hK hi
  have : ((canonKey π es i).1 + 1) * K ≤ K * K := Nat.mul_le_mul_right K h1
  have e : ((canonKey π es i).1 + 1) * K = (canonKey π es i).1 * K + K := by ring
  omega

/-- **The canonical pairs by a radix sort.** With all renamed endpoints below `K`, the indices
of the stored edges sorted by the combined key `K₁ K + K₂` of their renamed oriented pairs,
read through the pairs, are the canonical pairs. -/
theorem map_sortIdx_canonKey {π : ℕ → ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (hK : ∀ e ∈ es, π e.1 < K ∧ π e.2 < K) :
    (sortIdx (fun i => (canonKey π es i).1 * K + (canonKey π es i).2) (K * K)
      es.length).map (canonKey π es) = canonPairs π es := by
  have hp := sortIdx_perm fun i (hi : i < es.length) => canonKey_combine_lt hK hi
  refine List.Perm.eq_of_pairwise (le := fun p q => pairLe p q = true) ?_ ?_ ?_ ?_
  · intro p q _ _ h₁ h₂
    simp only [pairLe, decide_eq_true_eq] at h₁ h₂
    exact Prod.ext (by omega) (by omega)
  · rw [List.pairwise_map]
    refine (List.Pairwise.and_mem.1 pairwise_sortIdx).imp fun {x y} ⟨_, hy, h⟩ => ?_
    have hy' := List.mem_range.1 (hp.mem_iff.1 hy)
    obtain ⟨-, hb⟩ := canonKey_lt hK hy'
    have hle := lex_of_combine_le (a₁ := (canonKey π es x).1) (b₁ := (canonKey π es x).2)
      (a₂ := (canonKey π es y).1) hb (by unfold ByKey at h; beta_reduce at h; omega)
    simp only [pairLe, decide_eq_true_eq]
    omega
  · exact List.pairwise_mergeSort
      (fun a b c hab hbc => by simp only [pairLe, decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [pairLe, Bool.or_eq_true, decide_eq_true_eq]; omega) _
  · refine ((hp.map _).trans ?_).trans (List.mergeSort_perm (es.map (canonPair π)) pairLe).symm
    rw [map_range_canonKey]

theorem getD_flat_fst {es : List (ℕ × ℕ)} {i : ℕ} (hi : i < es.length) :
    (flat es)[i + i]?.getD 0 = es[i].1 := by
  rw [← two_mul, (getElem?_flat_two_mul hi).1, Option.getD_some]

theorem getD_flat_snd {es : List (ℕ × ℕ)} {i : ℕ} (hi : i < es.length) :
    (flat es)[i + i + 1]?.getD 0 = es[i].2 := by
  rw [← two_mul, (getElem?_flat_two_mul hi).2, Option.getD_some]

/-! ### The key arrays -/

/-- One round of the key pass for the edge `j` (in `t + 122`): `u := E[2 j]`, `v := E[2 j + 1]`,
then `K₁[j] := min (Π[u], Π[v])` and `K₂[j] := max (Π[u], Π[v])`. -/
def edgeKeyRound (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 124) (t + 122) (t + 122)) <| .seq (.load (t + 125) a (t + 124)) <|
  .seq (.alu .add (t + 126) (t + 124) (t + 4)) <| .seq (.load (t + 127) a (t + 126)) <|
  .seq (.load (t + 128) (a + 4) (t + 125)) <| .seq (.load (t + 129) (a + 4) (t + 127)) <|
  .seq (.alu .lt (t + 130) (t + 128) (t + 129)) <|
  .ite (t + 130)
    (.seq (.store (a + 80) (t + 122) (t + 128)) (.store (a + 81) (t + 122) (t + 129)))
    (.seq (.store (a + 80) (t + 122) (t + 129)) (.store (a + 81) (t + 122) (t + 128)))

/-- The key pass over the `m` stored edges (`m` in `t + 120`). -/
def edgeKeyPass (t a : ℕ) : Stmt := forLoop (t + 122) (t + 120) (t + 123) (t + 4) (edgeKeyRound t a)

/-- Writing the value of round `k` into a table filled up to `k`. -/
theorem set_tab_ite {m k v : ℕ} {f g : ℕ → ℕ} (hv : v = f k) :
    (tab m fun i => if i < k then f i else g i).set k v =
      tab m fun i => if i < k + 1 then f i else g i := by
  rw [set_tab]
  refine tab_congr fun i _ => ?_
  rw [Function.update_apply]
  by_cases h : i = k
  · subst h; simp [hv]
  · simp only [h, ↓reduceIte]
    split_ifs <;> first | rfl | omega

theorem arrFun_eq (l : List ℕ) (v : ℕ) : arrFun l v = l[v]?.getD 0 := by
  simp [arrFun, List.getD_eq_getElem?_getD]

/-- **The key pass**: `K₁` and `K₂` receive the two keys of the renamed oriented edges, in
`13 m + 3` operations. -/
theorem edgeKeyPass_wp {t a n : ℕ} {es : List (ℕ × ℕ)} {σ : HState}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hm : σ.var (t + 120) = es.length)
    (h1 : σ.var (t + 4) = 1) (hE : σ.arr a = flat es) (hP4 : (σ.arr (a + 4)).length = n)
    (hK₁ : (σ.arr (a + 80)).length = es.length) (hK₂ : (σ.arr (a + 81)).length = es.length)
    (hw : 2 * es.length + 1 < 2 ^ w) :
    WP w (edgeKeyPass t a) (fun c τ => c ≤ 13 * es.length + 3 ∧
      τ.arr (a + 80) = tab es.length (fun i => (canonKey (arrFun (σ.arr (a + 4))) es i).1) ∧
      τ.arr (a + 81) = tab es.length (fun i => (canonKey (arrFun (σ.arr (a + 4))) es i).2)) σ := by
  set π := arrFun (σ.arr (a + 4)) with hπ
  set m := es.length with hm'
  refine forLoop_wp_const m (fun k ρ => ρ.arr a = flat es ∧ ρ.arr (a + 4) = σ.arr (a + 4) ∧
      ρ.arr (a + 80) = tab m (fun i => if i < k then (canonKey π es i).1
        else (σ.arr (a + 80))[i]?.getD 0) ∧
      ρ.arr (a + 81) = tab m (fun i => if i < k then (canonKey π es i).2
        else (σ.arr (a + 81))[i]?.getD 0)) 10
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [edgeKeyRound, Stmt.Assigns]) (by simp [edgeKeyRound, Stmt.Assigns])
    (by simp [edgeKeyRound, Stmt.Assigns]) hm h1 (by omega)
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨hE, rfl, ?_, ?_⟩ (fun k ρ hk ⟨hA, hP, h80, h81⟩ hi _ hone => ?_)
    (fun c ρ hc ⟨_, _, h80, h81⟩ _ _ _ _ => ⟨by omega, ?_, ?_⟩)
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab hK₁
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab hK₂
  · have hk' : k < es.length := hk
    have hu := (hes _ (List.getElem_mem hk')).1
    have hv := (hes _ (List.getElem_mem hk')).2
    wp_simp [edgeKeyRound, hi, hA, hP, hone, h80, h81, length_flat, getD_flat_fst hk',
      getD_flat_snd hk']
    have ek : canonKey π es k = (min (π es[k].1) (π es[k].2), max (π es[k].1) (π es[k].2)) := by
      simp [canonKey, canonPair, List.getElem?_eq_getElem hk']
    simp only [hπ, arrFun_eq] at ek
    simp only [length_tab, hP4]
    refine ⟨by omega, by omega, by omega, by omega, hu, hv, by split_ifs <;> omega, ?_⟩
    by_cases hlt : (σ.arr (a + 4))[es[k].1]?.getD 0 < (σ.arr (a + 4))[es[k].2]?.getD 0
    · simp only [hlt, ↓reduceIte, one_ne_zero]
      exact ⟨hk, hk, le_rfl, set_tab_ite (by rw [ek, min_eq_left hlt.le]),
        set_tab_ite (by rw [ek, max_eq_right hlt.le])⟩
    · have hle := not_lt.1 hlt
      simp only [hlt, ↓reduceIte]
      exact ⟨hk, hk, le_rfl, set_tab_ite (by rw [ek, min_eq_right hle]),
        set_tab_ite (by rw [ek, max_eq_left hle])⟩
  · rw [h80]
    exact tab_congr fun i hi => by simp [hi]
  · rw [h81]
    exact tab_congr fun i hi => by simp [hi]

/-! ### The output of the sorted pairs -/

/-- One round of the output pass for the position `i` (in `t + 150`): `s := S[i]`,
`L[2 i] := K₁[s]`, `L[2 i + 1] := K₂[s]`. -/
def pairOutRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 152) (a + 86) (t + 150)) <| .seq (.load (t + 153) (a + 80) (t + 152)) <|
  .seq (.load (t + 154) (a + 81) (t + 152)) <| .seq (.alu .add (t + 155) (t + 150) (t + 150)) <|
  .seq (.store (a + 11) (t + 155) (t + 153)) <| .seq (.alu .add (t + 156) (t + 155) (t + 4)) <|
  .store (a + 11) (t + 156) (t + 154)

/-- The output pass over the `m` sorted indices (`m` in `t + 120`). -/
def pairOutPass (t a : ℕ) : Stmt :=
  forLoop (t + 150) (t + 120) (t + 151) (t + 4) (pairOutRound t a)

/-- Writing the two words of round `k` into a table of pair words filled up to `2 k`. -/
theorem set_set_tab_ite {m k v₁ v₂ : ℕ} {f g : ℕ → ℕ} (h₁ : v₁ = f (k + k))
    (h₂ : v₂ = f (k + k + 1)) :
    ((tab m fun x => if x < k + k then f x else g x).set (k + k) v₁).set (k + k + 1) v₂ =
      tab m fun x => if x < k + 1 + (k + 1) then f x else g x := by
  rw [set_tab, set_tab]
  refine tab_congr fun x _ => ?_
  simp only [Function.update_apply]
  by_cases e₂ : x = k + k + 1
  · subst e₂; simp [h₂]; omega
  · by_cases e₁ : x = k + k
    · subst e₁; simp [h₁]; omega
    · simp only [e₂, e₁, ↓reduceIte]
      split_ifs <;> first | rfl | omega

/-- **The output pass**: `L` receives the words of the pairs `(K₁[s], K₂[s])` of the sorted
indices `s`, in `10 m + 3` operations. -/
theorem pairOutPass_wp {t a m : ℕ} {S : List ℕ} {k₁ k₂ : ℕ → ℕ} {σ : HState}
    (hm : σ.var (t + 120) = m) (h1 : σ.var (t + 4) = 1) (hS : σ.arr (a + 86) = S)
    (hSl : S.length = m) (hSm : ∀ s ∈ S, s < m) (hK₁ : σ.arr (a + 80) = tab m k₁)
    (hK₂ : σ.arr (a + 81) = tab m k₂) (hL : (σ.arr (a + 11)).length = 2 * m)
    (hw : 2 * m + 1 < 2 ^ w) :
    WP w (pairOutPass t a) (fun c τ => c ≤ 10 * m + 3 ∧
      τ.arr (a + 11) = flat (S.map fun s => (k₁ s, k₂ s))) σ := by
  set P := S.map fun s => (k₁ s, k₂ s) with hP
  have hPl : P.length = m := by simp [hP, hSl]
  refine forLoop_wp_const m (fun k ρ => ρ.arr (a + 86) = S ∧ ρ.arr (a + 80) = tab m k₁ ∧
      ρ.arr (a + 81) = tab m k₂ ∧
      ρ.arr (a + 11) = tab (2 * m) (fun x => if x < k + k then (flat P)[x]?.getD 0
        else (σ.arr (a + 11))[x]?.getD 0)) 7
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [pairOutRound, Stmt.Assigns]) (by simp [pairOutRound, Stmt.Assigns])
    (by simp [pairOutRound, Stmt.Assigns]) hm h1 (by omega)
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨hS, hK₁, hK₂, ?_⟩ (fun k ρ hk ⟨hA, h80, h81, hLk⟩ hi _ hone => ?_)
    (fun c ρ hc ⟨_, _, _, hLk⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · simp only [Nat.add_zero, Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab hL
  · have hkS : k < S.length := by omega
    have hkP : k < P.length := by omega
    have hsk : S[k] < m := hSm _ (List.getElem_mem hkS)
    wp_simp [pairOutRound, hi, hA, h80, h81, hLk, hone, List.getElem?_eq_getElem hkS,
      getD_tab _ hsk, length_tab]
    refine ⟨by omega, hsk, hsk, by omega, by omega, by omega, by omega, le_rfl, ?_⟩
    refine set_set_tab_ite ?_ ?_
    · rw [getD_flat_fst hkP]
      simp [hP]
    · rw [getD_flat_snd hkP]
      simp [hP]
  · rw [hLk]
    refine (tab_congr (g := fun x => (flat P)[x]?.getD 0)
      fun x hx => by simp [show x < m + m by omega]).trans ?_
    exact (eq_tab (by rw [length_flat, hPl])).symm

end GraphLinear.Pilot
