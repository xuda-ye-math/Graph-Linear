import GraphLinear.Dense.CompFam

/-!
# The search for the components on the word RAM: the scan of a row

The queue of the search is the array `d + 12` itself: the vertices are appended at the write
pointer `v + 40` and read at the read pointer `v + 41`; the array `d + 20` marks the visited
vertices. The queue is described by the list `Q` of the appended vertices (`QueueOf`).

`visit mk Q z` appends `z` to `Q` when its mark is nonzero and it is not in `Q` yet; the scan of
the first `j` entries of a row is the fold of `visit` (`mem_foldl_visit`: a vertex is in the
result exactly when it was in `Q` or is a marked entry). `bfsEntry_wp`: one entry costs at most
`9` operations; `bfsRow_wp`: the row of `y` costs at most `12 |R y| + 3`.
-/

namespace GraphLinear.Dense.Comp

open Finset Structured Routines

variable {w : ℕ}

/-! ### The visits -/

/-- Append `z` to `Q` if its mark is nonzero and it is not in `Q` yet. -/
def visit (mk : ℕ → ℕ) (Q : List ℕ) (z : ℕ) : List ℕ :=
  if mk z ≠ 0 ∧ z ∉ Q then Q ++ [z] else Q

theorem mem_foldl_visit (mk : ℕ → ℕ) : ∀ (L Q : List ℕ) (z : ℕ),
    z ∈ L.foldl (visit mk) Q ↔ z ∈ Q ∨ (z ∈ L ∧ mk z ≠ 0)
  | [], Q, z => by simp
  | u :: L, Q, z => by
    rw [List.foldl_cons, mem_foldl_visit mk L, visit]
    split_ifs with h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h' | rfl) | ⟨h', h''⟩)
        · exact Or.inl h'
        · exact Or.inr ⟨Or.inl rfl, h.1⟩
        · exact Or.inr ⟨Or.inr h', h''⟩
      · rintro (h' | ⟨rfl | h', h''⟩)
        · exact Or.inl (Or.inl h')
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨h', h''⟩
    · simp only [List.mem_cons]
      constructor
      · rintro (h' | ⟨h', h''⟩)
        · exact Or.inl h'
        · exact Or.inr ⟨Or.inr h', h''⟩
      · rintro (h' | ⟨rfl | h', h''⟩)
        · exact Or.inl h'
        · exact Or.inl (by by_contra hc; exact h ⟨h'', hc⟩)
        · exact Or.inr ⟨h', h''⟩

theorem prefix_foldl_visit (mk : ℕ → ℕ) : ∀ (L Q : List ℕ), Q <+: L.foldl (visit mk) Q
  | [], Q => List.prefix_refl Q
  | u :: L, Q => by
    rw [List.foldl_cons]
    refine List.IsPrefix.trans ?_ (prefix_foldl_visit mk L _)
    unfold visit
    split_ifs
    · exact List.prefix_append Q [u]
    · exact List.prefix_refl Q

theorem nodup_foldl_visit (mk : ℕ → ℕ) : ∀ (L Q : List ℕ), Q.Nodup →
    (L.foldl (visit mk) Q).Nodup
  | [], Q, h => h
  | u :: L, Q, h => by
    rw [List.foldl_cons]
    refine nodup_foldl_visit mk L _ ?_
    unfold visit
    split_ifs with hu
    · exact List.nodup_append.2 ⟨h, List.nodup_singleton u, fun a ha b hb e => by
        rw [List.mem_singleton] at hb; subst hb; subst e; exact hu.2 ha⟩
    · exact h

theorem foldl_visit_take_succ (mk : ℕ → ℕ) {L : List ℕ} {j : ℕ} (hj : j < L.length)
    (Q : List ℕ) :
    (L.take (j + 1)).foldl (visit mk) Q = visit mk ((L.take j).foldl (visit mk) Q) L[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- A list of distinct numbers below `n` has at most `n` entries. -/
theorem length_le_of_nodup {L : List ℕ} {n : ℕ} (hL : L.Nodup) (hlt : ∀ z ∈ L, z < n) :
    L.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hL, ← Finset.card_range n]
  exact Finset.card_le_card fun z hz => Finset.mem_range.2 (hlt z (List.mem_toFinset.1 hz))

/-- The first `k + 1` cells after a store at `k`. -/
theorem take_set_succ {l : List ℕ} {k : ℕ} (hk : k < l.length) (z : ℕ) :
    (l.set k z).take (k + 1) = l.take k ++ [z] := by
  rw [List.take_add_one, List.getElem?_set_self (by simpa using hk), Option.toList_some,
    List.take_set_of_le (le_refl k)]

/-! ### One entry -/

/-- One entry `z` of the row of the vertex being expanded: if `z` is marked and not visited,
mark it visited and append it to the queue. -/
def bfsEntry (a v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 53) (v + 48) (v + 51)) <| .seq (.load (v + 54) (a + 2) (v + 53)) <|
  .seq (.load (v + 55) (d + 4) (v + 54)) <|
  .ite (v + 55)
    (.seq (.load (v + 56) (d + 20) (v + 54)) <|
      .ite (v + 56) .skip
        (.seq (.store (d + 20) (v + 54) (v + 21)) <| .seq (.store (d + 12) (v + 40) (v + 54))
          (.alu .add (v + 40) (v + 40) (v + 21))))
    .skip

/-- The queue `Q` in the array `d + 12` of `n` cells, with the write pointer `v + 40` and the
visited marks in `d + 20`. -/
structure QueueOf (v d n : ℕ) (Q : List ℕ) (ρ : HState) : Prop where
  tl : ρ.var (v + 40) = Q.length
  cells : (ρ.arr (d + 12)).take Q.length = Q
  len : (ρ.arr (d + 12)).length = n
  vis : ρ.arr (d + 20) = tab n (fun u => if u ∈ Q then 1 else 0)

theorem QueueOf.of_eq {v d n : ℕ} {Q : List ℕ} {ρ ρ' : HState} (h : QueueOf v d n Q ρ)
    (h40 : ρ'.var (v + 40) = ρ.var (v + 40)) (h12 : ρ'.arr (d + 12) = ρ.arr (d + 12))
    (h20 : ρ'.arr (d + 20) = ρ.arr (d + 20)) : QueueOf v d n Q ρ' :=
  ⟨h40.trans h.tl, h12 ▸ h.cells, h12 ▸ h.len, h20.trans h.vis⟩

theorem bfsEntry_wp {a v d n y j : ℕ} {R : ℕ → List ℕ} {mk : ℕ → ℕ} {Q : List ℕ} {ρ : HState}
    (hR : RowsAt a n R ρ) (hy : y < n) (hj : j < (R y).length)
    (h48 : ρ.var (v + 48) = ofsR R y) (h51 : ρ.var (v + 51) = j) (h1 : ρ.var (v + 21) = 1)
    (h4 : (ρ.arr (d + 4)).length = n) (hmk : ∀ z, (ρ.arr (d + 4))[z]?.getD 0 = mk z)
    (hq : QueueOf v d n Q ρ) (hQ : Q.Nodup) (hQn : ∀ z ∈ Q, z < n)
    (hw : ofsR R n + n + 1 < 2 ^ w) :
    WP w (bfsEntry a v d) (fun c ρ' => c ≤ 9 ∧ QueueOf v d n (visit mk Q (R y)[j]) ρ' ∧
      Frame (bfsEntry a v d) ρ ρ') ρ := by
  refine ((?_ : WP w (bfsEntry a v d) (fun c ρ' => c ≤ 9 ∧
    QueueOf v d n (visit mk Q (R y)[j]) ρ') ρ).frame').mono
    fun c ρ' ⟨⟨h₁, h₂⟩, hf⟩ => ⟨h₁, h₂, hf⟩
  obtain ⟨hlt, hget⟩ := hR.entry hy hj
  have hz : (R y)[j] < n := hR.lt y hy _ (List.getElem_mem hj)
  have hp : ofsR R y + j < ofsR R n := by have := length_le_ofsR R hy; omega
  have hvis : (ρ.arr (d + 20))[(R y)[j]]?.getD 0 = if (R y)[j] ∈ Q then 1 else 0 := by
    rw [hq.vis, getD_tab _ hz]
  have hQl : Q.length ≤ n := length_le_of_nodup hQ hQn
  by_cases hm : mk (R y)[j] = 0
  · have hv : visit mk Q (R y)[j] = Q := by simp [visit, hm]
    rw [hv]
    wp_simp [bfsEntry, h48, h51, hget, hmk, hm]
    exact ⟨by omega, hlt, by rw [h4]; exact hz, by omega,
      hq.of_eq (by simp) (by simp) (by simp)⟩
  · by_cases hQz : (R y)[j] ∈ Q
    · have hv : visit mk Q (R y)[j] = Q := by simp [visit, hQz]
      rw [hv]
      wp_simp [bfsEntry, h48, h51, hget, hmk, hm, hvis, hQz]
      exact ⟨by omega, hlt, by rw [h4]; exact hz, by rw [hq.vis, length_tab]; exact hz, by omega,
        hq.of_eq (by simp) (by simp) (by simp)⟩
    · have hv : visit mk Q (R y)[j] = Q ++ [(R y)[j]] := by simp [visit, hm, hQz]
      have hlen : Q.length < n := by
        have := length_le_of_nodup (L := Q ++ [(R y)[j]]) (n := n)
          (List.nodup_append.2 ⟨hQ, List.nodup_singleton _, fun a ha b hb e => by
            rw [List.mem_singleton] at hb; subst hb; subst e; exact hQz ha⟩)
          (fun z hz' => by
            rcases List.mem_append.1 hz' with h' | h'
            · exact hQn z h'
            · rw [List.mem_singleton.1 h']; exact hz)
        simpa using this
      rw [hv]
      wp_simp [bfsEntry, h48, h51, hget, hmk, hm, hvis, hQz, h1, hq.tl]
      have h20l : (R y)[j] < (ρ.arr (d + 20)).length := by rw [hq.vis, length_tab]; exact hz
      refine ⟨by omega, hlt, by rw [h4]; exact hz, h20l, h20l, by rw [hq.len]; exact hlen,
        by omega, le_rfl, ?_⟩
      refine ⟨by simp, ?_, by simp [hq.len], ?_⟩
      · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte, List.length_append,
          List.length_singleton]
        rw [take_set_succ (by rw [hq.len]; exact hlen), hq.cells]
      · simp only [HState.setVar_arr, HState.setArr_arr, show d + 20 ≠ d + 12 by omega,
          ↓reduceIte, hq.vis, set_tab]
        refine tab_congr fun u _ => ?_
        rw [Function.update_apply]
        by_cases e : u = (R y)[j]
        · simp [e]
        · simp [e]

/-! ### The scan of a row -/

/-- **The scan of the row of `y`** visits its entries in order, in at most `12 |R y| + 3`
operations; it changes only the queue, the visited marks and the variables `v + 40`,
`v + 51, …, v + 56`. -/
theorem bfsRow_wp {a v d n y : ℕ} {R : ℕ → List ℕ} {mk : ℕ → ℕ} {Q : List ℕ} {ρ : HState}
    (hR : RowsAt a n R ρ) (hy : y < n) (h48 : ρ.var (v + 48) = ofsR R y)
    (h50 : ρ.var (v + 50) = (R y).length) (h1 : ρ.var (v + 21) = 1)
    (h4 : (ρ.arr (d + 4)).length = n) (hmk : ∀ z, (ρ.arr (d + 4))[z]?.getD 0 = mk z)
    (hq : QueueOf v d n Q ρ) (hQ : Q.Nodup) (hQn : ∀ z ∈ Q, z < n)
    (hw : ofsR R n + n + 1 < 2 ^ w) (ha : a + 4 ≤ d ∨ d + 100 ≤ a) :
    WP w (forLoop (v + 51) (v + 50) (v + 52) (v + 21) (bfsEntry a v d)) (fun c ρ' =>
      c ≤ 12 * (R y).length + 3 ∧ QueueOf v d n ((R y).foldl (visit mk) Q) ρ' ∧
      (∀ B, B ≠ d + 12 → B ≠ d + 20 → ρ'.arr B = ρ.arr B) ∧
      (∀ x, x ≠ v + 40 → (x < v + 51 ∨ v + 56 < x) → ρ'.var x = ρ.var x)) ρ := by
  have hRn : ∀ z ∈ R y, z < n := hR.lt y hy
  refine forLoop_wp_const (R y).length (fun j ρ' =>
      QueueOf v d n (((R y).take j).foldl (visit mk) Q) ρ' ∧
      (∀ B, B ≠ d + 12 → B ≠ d + 20 → ρ'.arr B = ρ.arr B) ∧
      (∀ x, x ≠ v + 40 → (x < v + 51 ∨ v + 56 < x) → ρ'.var x = ρ.var x)) 9
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [bfsEntry, Stmt.Assigns]) (by simp [bfsEntry, Stmt.Assigns])
    (by simp [bfsEntry, Stmt.Assigns]) h50 h1 (by have := length_le_ofsR R hy; omega)
    (fun j ρ' x h => ?_) (fun j ρ' x h => ?_)
    ⟨by simpa using hq, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    (fun j ρ' hj ⟨hq', e1, e2⟩ hi _ hone => ?_) (fun c ρ' hc ⟨hq', e1, e2⟩ _ _ _ _ => ?_)
  · obtain ⟨hq', e1, e2⟩ := h
    exact ⟨hq'.of_eq (by simp) (by simp) (by simp), fun B h₁ h₂ => by simpa using e1 B h₁ h₂,
      fun z hz hz' => by
        rw [HState.setVar_var, Function.update_of_ne (by omega)]; exact e2 z hz hz'⟩
  · obtain ⟨hq', e1, e2⟩ := h
    exact ⟨hq'.of_eq (by simp) (by simp) (by simp), fun B h₁ h₂ => by simpa using e1 B h₁ h₂,
      fun z hz hz' => by
        rw [HState.setVar_var, Function.update_of_ne (by omega)]; exact e2 z hz hz'⟩
  · have hQj := nodup_foldl_visit mk ((R y).take j) Q hQ
    have hQjn : ∀ z ∈ ((R y).take j).foldl (visit mk) Q, z < n := fun z hz => by
      rcases (mem_foldl_visit mk _ _ z).1 hz with h' | ⟨h', -⟩
      · exact hQn z h'
      · exact hRn z (List.mem_of_mem_take h')
    have hRρ : RowsAt a n R ρ' :=
      hR.of_eq (e1 _ (by omega) (by omega)) (e1 _ (by omega) (by omega))
    refine (bfsEntry_wp (mk := mk) hRρ hy hj (by rw [e2 _ (by omega) (by omega), h48]) hi hone
      (by rw [e1 _ (by omega) (by omega), h4]) (fun z => by rw [e1 _ (by omega) (by omega), hmk])
      hq' hQj hQjn hw).mono fun c ρ'' ⟨hc, hq'', hf⟩ =>
        ⟨hc, ?_, fun B h₁ h₂ => ?_, fun x h₁ h₂ => ?_⟩
    · rw [foldl_visit_take_succ mk hj]; exact hq''
    · rw [hf.arr B (by simp [bfsEntry, Stmt.Writes]; omega), e1 B h₁ h₂]
    · rw [hf.var x (by simp [bfsEntry, Stmt.Assigns]; omega), e2 x h₁ h₂]
  · rw [List.take_length] at hq'
    exact ⟨by omega, hq', e1, e2⟩

end GraphLinear.Dense.Comp
