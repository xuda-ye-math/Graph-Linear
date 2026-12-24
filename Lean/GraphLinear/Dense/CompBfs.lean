import GraphLinear.Dense.CompSearch

/-!
# The search for the components on the word RAM: the breadth-first search

`bfsStep a v d` expands the vertex at the read pointer `v + 41` of the queue: it reads it,
advances the pointer, scans its row (`bfsRow_wp`) and sets the loop flag `v + 46` to
`(read pointer < write pointer)`. The loop of these steps (`bfsLoop_wp`) runs until every
vertex appended after the vertices `F` of the earlier components is expanded: the queue then
holds `F ++ cur` with `cur` closed under the marked entries of the rows, and the cost is at most
`11 |cur| + 12 ∑_{y ∈ cur} |R y| + 1`.

The statements are about lists of numbers; a predicate `P` that holds on the appended vertices
and passes to the marked entries of their rows (reachability from the start vertex) is kept.
-/

namespace GraphLinear.Dense.Comp

open Finset Structured Routines

variable {w : ℕ}

/-- Expand the vertex at the read pointer. -/
def bfsStep (a v d : ℕ) : Stmt :=
  .seq (.load (v + 47) (d + 12) (v + 41)) <| .seq (.alu .add (v + 41) (v + 41) (v + 21)) <|
  .seq (.load (v + 48) (a + 3) (v + 47)) <| .seq (.alu .add (v + 49) (v + 47) (v + 21)) <|
  .seq (.load (v + 50) (a + 3) (v + 49)) <| .seq (.alu .sub (v + 50) (v + 50) (v + 48)) <|
  .seq (forLoop (v + 51) (v + 50) (v + 52) (v + 21) (bfsEntry a v d)) <|
  .alu .lt (v + 46) (v + 41) (v + 40)

/-- The degrees of the vertices of `Q` at the positions `f, …, h - 1`. -/
def degSeg (R : ℕ → List ℕ) (Q : List ℕ) (f h : ℕ) : ℕ :=
  (((Q.take h).drop f).map fun y => (R y).length).sum

theorem degSeg_succ {R : ℕ → List ℕ} {Q Q' : List ℕ} {f h : ℕ} (hQ : Q <+: Q') (hf : f ≤ h)
    (hh : h < Q.length) :
    degSeg R Q' f (h + 1) = degSeg R Q f h + (R Q[h]).length := by
  obtain ⟨t, rfl⟩ := hQ
  have e1 : (Q ++ t).take (h + 1) = Q.take h ++ [Q[h]] := by
    rw [List.take_append_of_le_length (by omega), List.take_add_one,
      List.getElem?_eq_getElem hh, Option.toList_some]
  rw [degSeg, degSeg, e1, List.drop_append_of_le_length (by simp; omega)]
  simp

theorem degSeg_le {R : ℕ → List ℕ} {Q : List ℕ} {f h : ℕ} :
    degSeg R Q f h ≤ ((Q.drop f).map fun y => (R y).length).sum := by
  rw [degSeg]
  exact (((List.take_sublist h Q).drop f).map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- **One step of the search.** -/
theorem bfsStep_wp {a v d n h : ℕ} {R : ℕ → List ℕ} {mk : ℕ → ℕ} {Q : List ℕ} {ρ : HState}
    (hR : RowsAt a n R ρ) (hh : h < Q.length) (h41 : ρ.var (v + 41) = h)
    (h1 : ρ.var (v + 21) = 1) (h4 : (ρ.arr (d + 4)).length = n)
    (hmk : ∀ z, (ρ.arr (d + 4))[z]?.getD 0 = mk z)
    (hq : QueueOf v d n Q ρ) (hQ : Q.Nodup) (hQn : ∀ z ∈ Q, z < n)
    (hw : ofsR R n + n + 1 < 2 ^ w) (ha : a + 4 ≤ d ∨ d + 100 ≤ a) :
    WP w (bfsStep a v d) (fun c ρ' => c ≤ 12 * (R Q[h]).length + 10 ∧
      QueueOf v d n ((R Q[h]).foldl (visit mk) Q) ρ' ∧ ρ'.var (v + 41) = h + 1 ∧
      ρ'.var (v + 46) = (if h + 1 < ((R Q[h]).foldl (visit mk) Q).length then 1 else 0) ∧
      (∀ B, B ≠ d + 12 → B ≠ d + 20 → ρ'.arr B = ρ.arr B) ∧
      (∀ x, x ≠ v + 40 → x ≠ v + 41 → (x < v + 46 ∨ v + 56 < x) → ρ'.var x = ρ.var x)) ρ := by
  have hy : Q[h] < n := hQn _ (List.getElem_mem hh)
  have hQh : (ρ.arr (d + 12))[h]?.getD 0 = Q[h] := by
    have : (ρ.arr (d + 12))[h]? = Q[h]? := by rw [← hq.cells, List.getElem?_take_of_lt hh]
    rw [this, List.getElem?_eq_getElem hh]; rfl
  have hQl := length_le_of_nodup hQ hQn
  have hhl : h < (ρ.arr (d + 12)).length := by rw [hq.len]; omega
  obtain ⟨o1, o2, o3, o4⟩ := hR.offs_get hy
  have hle := length_le_ofsR R hy
  have hda : a ≠ d + 9 := by omega
  rw [bfsStep]
  wp_simp [h41, hQh, h1, o3, o4]
  refine ⟨hhl, by omega, o1, by omega, o2, by omega, ?_⟩
  have hda2 : a ≠ d + 10 := by omega
  refine (bfsRow_wp (mk := mk) (Q := Q) (hR.of_eq (by simp) (by simp)) hy (by simp)
    (by simp) (by simp [h1]) (by simp [h4]) (fun z => by simp [hmk])
    (hq.of_eq (by simp) (by simp) (by simp)) hQ hQn hw ha).mono
    fun c ρ' ⟨hc, hq', e1, e2⟩ => ?_
  have h41' : ρ'.var (v + 41) = h + 1 := by rw [e2 _ (by omega) (by omega)]; simp
  rw [h41', hq'.tl]
  refine ⟨by split_ifs <;> omega, by omega, hq'.of_eq (by simp) (by simp) (by simp),
    rfl, rfl, fun B h₁ h₂ => by rw [e1 B h₁ h₂]; simp, fun x h₁ h₂ h₃ => ?_⟩
  have hx46 : x ≠ v + 46 := by omega
  simp only [hx46, ↓reduceIte]
  rw [e2 x h₁ (by omega)]
  simp only [HState.setVar_var, Function.update_apply]
  split_ifs <;> first | rfl | omega

/-- The facts that the loop of the search keeps: the queue `Q` extends `Q₀`, the vertices from
the position `f` on satisfy `P`, the vertices at the positions `f, …, h - 1` are expanded. -/
structure BfsInv (a v d n f : ℕ) (R : ℕ → List ℕ) (mk : ℕ → ℕ) (P : ℕ → Prop) (Q₀ : List ℕ)
    (ρ : HState) (Q : List ℕ) (h : ℕ) (ρ' : HState) : Prop where
  pre : Q₀ <+: Q
  nodup : Q.Nodup
  lt : ∀ z ∈ Q, z < n
  prop : ∀ z ∈ Q.drop f, P z
  closed : ∀ k, f ≤ k → k < h → (hk : k < Q.length) → ∀ z ∈ R Q[k], mk z ≠ 0 → z ∈ Q
  queue : QueueOf v d n Q ρ'
  hd : ρ'.var (v + 41) = h
  fh : f ≤ h
  hl : h ≤ Q.length
  flag : ρ'.var (v + 46) = if h < Q.length then 1 else 0
  arr : ∀ B, B ≠ d + 12 → B ≠ d + 20 → ρ'.arr B = ρ.arr B
  var : ∀ x, x ≠ v + 40 → x ≠ v + 41 → (x < v + 46 ∨ v + 56 < x) → ρ'.var x = ρ.var x

/-- **The breadth-first search** from the queue `Q₀`, whose vertices from the position `f` on
satisfy `P`, expands every vertex from the position `f` on. -/
theorem bfsLoop_wp {a v d n f : ℕ} {R : ℕ → List ℕ} {mk : ℕ → ℕ} {P : ℕ → Prop}
    {Q₀ : List ℕ} {ρ : HState} (hR : RowsAt a n R ρ) (hf : f < Q₀.length)
    (h41 : ρ.var (v + 41) = f) (h46 : ρ.var (v + 46) = 1) (h1 : ρ.var (v + 21) = 1)
    (h4 : (ρ.arr (d + 4)).length = n) (hmk : ∀ z, (ρ.arr (d + 4))[z]?.getD 0 = mk z)
    (hq : QueueOf v d n Q₀ ρ) (hQ : Q₀.Nodup) (hQn : ∀ z ∈ Q₀, z < n)
    (hP : ∀ z ∈ Q₀.drop f, P z) (hPc : ∀ y, P y → ∀ z ∈ R y, mk z ≠ 0 → P z)
    (hw : ofsR R n + n + 1 < 2 ^ w) (ha : a + 4 ≤ d ∨ d + 100 ≤ a) :
    WP w (.loop (v + 46) (bfsStep a v d)) (fun c ρ' => ∃ Q,
      BfsInv a v d n f R mk P Q₀ ρ Q Q.length ρ' ∧
      c ≤ 11 * (Q.length - f) + 12 * ((Q.drop f).map fun y => (R y).length).sum + 1) ρ := by
  refine wp_loop (fun k ρ' => ∃ Q h, BfsInv a v d n f R mk P Q₀ ρ Q h ρ' ∧
      k ≤ 11 * (h - f) + 12 * degSeg R Q f h) (fun ρ' => n + 1 - ρ'.var (v + 41))
    (fun k ρ' hI' hc => ?_) (fun k ρ' hI' hc => ?_) ?_
  · -- one step
    obtain ⟨Q, h, hI, hcost⟩ := hI'
    have hfh := hI.fh
    have hhQ : h < Q.length := by
      by_contra hc'
      exact hc (by rw [hI.flag]; simp [hc'])
    have hQl := length_le_of_nodup hI.nodup hI.lt
    have hRρ : RowsAt a n R ρ' :=
      hR.of_eq (hI.arr _ (by omega) (by omega)) (hI.arr _ (by omega) (by omega))
    refine (bfsStep_wp (mk := mk) hRρ hhQ hI.hd (by rw [hI.var _ (by omega) (by omega)
      (by omega), h1]) (by rw [hI.arr _ (by omega) (by omega), h4])
      (fun z => by rw [hI.arr _ (by omega) (by omega), hmk]) hI.queue hI.nodup hI.lt hw
      ha).mono fun c ρ'' ⟨hc', hq'', h41'', h46'', e1, e2⟩ => ?_
    set y := Q[h] with hy
    set Q' := (R y).foldl (visit mk) Q with hQ'
    have hpre : Q <+: Q' := prefix_foldl_visit mk (R y) Q
    have hy' : y < n := hI.lt _ (List.getElem_mem hhQ)
    have hPy : P y := hI.prop y (by
      rw [List.mem_iff_getElem]
      exact ⟨h - f, by rw [List.length_drop]; omega, by simp [hy, Nat.add_sub_cancel' hI.fh]⟩)
    have hmemQ' : ∀ z, z ∈ Q' ↔ z ∈ Q ∨ (z ∈ R y ∧ mk z ≠ 0) := mem_foldl_visit mk (R y) Q
    have hQ'l := hpre.length_le
    have hget : ∀ k (hk : k < Q.length), Q'[k]'(by omega) = Q[k] := fun k hk =>
      (List.IsPrefix.getElem hpre hk).symm
    refine ⟨⟨Q', h + 1, ⟨hI.pre.trans hpre, nodup_foldl_visit mk _ _ hI.nodup, fun z hz => ?_,
      fun z hz => ?_, fun k h₁ h₂ hk z hz hm => ?_, hq'', h41'', hI.fh.trans (Nat.le_succ h),
      ?_, by rw [h46''], fun B h₁ h₂ => by rw [e1 B h₁ h₂, hI.arr B h₁ h₂],
      fun x h₁ h₂ h₃ => by rw [e2 x h₁ h₂ h₃, hI.var x h₁ h₂ h₃]⟩, ?_⟩, ?_⟩
    · rcases (hmemQ' z).1 hz with h' | ⟨h', -⟩
      · exact hI.lt z h'
      · exact hRρ.lt y hy' z h'
    · obtain ⟨t, ht⟩ := hpre
      rw [← ht, List.drop_append_of_le_length (by have := hI.hl; have := hI.fh; omega)] at hz
      rcases List.mem_append.1 hz with h' | h'
      · exact hI.prop z h'
      · have hzQ' : z ∈ Q' := by rw [← ht]; exact List.mem_append_right _ h'
        rcases (hmemQ' z).1 hzQ' with h'' | ⟨h'', hm⟩
        · have hnd := nodup_foldl_visit mk (R y) Q hI.nodup
          rw [← hQ', ← ht, List.nodup_append] at hnd
          exact absurd rfl (hnd.2.2 z h'' z h')
        · exact hPc y hPy z h'' hm
    · by_cases hkh : k < h
      · have hk' : k < Q.length := by omega
        rw [hget k hk'] at hz
        exact hpre.subset (hI.closed k h₁ hkh hk' z hz hm)
      · obtain rfl : k = h := by omega
        rw [hget k hhQ] at hz
        exact (hmemQ' z).2 (Or.inr ⟨hz, hm⟩)
    · omega
    · have := degSeg_succ (R := R) hpre hI.fh hhQ
      rw [this, ← hy]
      omega
    · rw [h41'', hI.hd]; omega
  · -- the exit
    obtain ⟨Q, h, hI, hcost⟩ := hI'
    have hhQ : h = Q.length := by
      have := hI.hl
      by_contra hc'
      rw [hI.flag] at hc
      simp [show h < Q.length by omega] at hc
    subst hhQ
    refine ⟨Q, hI, ?_⟩
    have : degSeg R Q f Q.length = ((Q.drop f).map fun y => (R y).length).sum := by
      rw [degSeg, List.take_length]
    omega
  · refine ⟨Q₀, f, ⟨List.prefix_refl _, hQ, hQn, hP, fun k h₁ h₂ => absurd h₁ (by omega),
      hq, h41, le_rfl, hf.le, by rw [h46]; simp [hf], fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
      by simp [degSeg]⟩

end GraphLinear.Dense.Comp
