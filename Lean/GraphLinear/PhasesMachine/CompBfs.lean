import GraphLinear.PhasesMachine.CompSearch

/-!
# The components of the cut matrix on the word RAM: the breadth-first search

`step v d` expands the point at the head `v + 1202` of the queue: it reads it, advances the
head, scans its row (`row_wp`) and sets the loop flag `v + 1215` to `head < tail`
(`step_wp`, at most `11 |row y| + 10` operations). The loop of these steps (`loop_wp`) runs until
every point appended after the points `f` first points is expanded: the queue is then closed
under the rows from the position `f` on, a predicate `P` that holds on the appended points and
passes along the rows holds on them, and the cost is at most
`12 |cur| + 11 ∑_{y ∈ cur} |row y| + 1` for the points `cur` appended from `f` on.
-/

namespace GraphLinear.PhasesMachine.CompSearch

open Finset Blocks Structured Routines BlocksMachine Dense.Comp
open scoped Classical

variable {u : ℕ}

/-- The variables of a step of the search. -/
def WS (v : ℕ) (x : ℕ) : Prop := x = v + 1201 ∨ x = v + 1202 ∨ v + 1206 ≤ x ∧ x ≤ v + 1215

/-- A cell of the front of the queue. -/
theorem QAt.read {v d : ℕ} {Q : List ℕ} {cid : ℕ → ℕ} {ρ : HState} (h : QAt v d u Q cid ρ)
    {k : ℕ} (hk : k < Q.length) :
    k < (ρ.arr (d + 110)).length ∧ (ρ.arr (d + 110))[k]?.getD 0 = Q[k] := by
  have hl : Q.length ≤ (ρ.arr (d + 110)).length := by
    have := congrArg List.length h.cl
    rw [List.length_take] at this
    omega
  refine ⟨by omega, ?_⟩
  have e : (ρ.arr (d + 110))[k]? = Q[k]? := by rw [← h.cl, List.getElem?_take_of_lt hk]
  rw [e, List.getElem?_eq_getElem hk]
  rfl

/-- **One step of the search.** -/
theorem step_wp {w v d : ℕ} {E : Mat u} {Q : List ℕ} {cid : ℕ → ℕ} {h : ℕ} {ρ : HState}
    (hC : Ctx w v d u E ρ) (hq : QAt v d u Q cid ρ) (hh : h < Q.length)
    (h02 : ρ.var (v + 1202) = h) (hck : ∀ z, z ∉ Q → cid z = ρ.var (v + 214)) :
    WP w (step v d) (fun c ρ' => c ≤ 11 * (rowN E Q[h]).length + 10 ∧
      QAt v d u ((rowN E Q[h]).foldl (visit (fun _ => 1)) Q) cid ρ' ∧
      ρ'.var (v + 1202) = h + 1 ∧
      ρ'.var (v + 1215) =
        (if h + 1 < ((rowN E Q[h]).foldl (visit (fun _ => 1)) Q).length then 1 else 0) ∧
      Fr (WS v) (BS d) ρ ρ') ρ := by
  have hy : Q[h] < u := hq.lt _ (List.getElem_mem hh)
  obtain ⟨r1, r2⟩ := hq.read hh
  obtain ⟨o1, o2, o3, o4⟩ := rowsAt_offs hC.rows hy
  have hQl := hq.length_le
  have hw := hC.word
  rw [step]
  wp_simp [h02, r2, hC.one, o2, o3, Nat.add_sub_cancel_left]
  refine ⟨r1, by omega, by omega, by omega, by omega, by omega, ?_⟩
  set ρ₁ := (((((ρ.setVar (v + 1206) Q[h]).setVar (v + 1202) (h + 1)).setVar (v + 1207)
    (offs (rowsOf E) Q[h])).setVar (v + 1208) (Q[h] + 1)).setVar (v + 1209)
    (offs (rowsOf E) Q[h] + (rowN E Q[h]).length)).setVar (v + 1209) (rowN E Q[h]).length
    with hρ₁
  have f1 : Fr (WS v) (BS d) ρ ρ₁ := by rw [hρ₁]; fr_close [WS, BS]
  have hC1 := hC.of_fr f1 (by simp [WS]) (by simp [WS]) (by simp [BS]) (by simp [BS])
  refine (row_wp hC1 hy (by simp [hρ₁]) (by simp [hρ₁])
    (hq.of_eq (by simp [hρ₁]) (by simp [hρ₁]) (by simp [hρ₁]) (by simp [hρ₁]))
    (fun z hz => by rw [hck z hz]; simp [hρ₁])).mono fun c ρ' ⟨hc, hq', hf⟩ => ?_
  have e02 : ρ'.var (v + 1202) = h + 1 := by rw [hf.var _ (by simp [WR])]; simp [hρ₁]
  wp_simp [e02, hq'.tl]
  refine ⟨by split_ifs <;> omega, by omega, hq'.of_eq (by simp) (by simp) (by simp) (by simp),
    ?_⟩
  exact (f1.trans (hf.mono (fun x hx => by simp only [WR, WS] at hx ⊢; omega)
    fun _ h => h)).trans (Fr.setVar _ (by simp [WS]) _)

/-- The facts that the loop of the search keeps: the queue `Q` extends `Q₀`, the points from the
position `f` on satisfy `P`, the points at the positions `f, …, h - 1` are expanded. -/
structure BInv (v d u : ℕ) (E : Mat u) (f : ℕ) (P : ℕ → Prop) (Q₀ : List ℕ) (cid : ℕ → ℕ)
    (ρ : HState) (Q : List ℕ) (h : ℕ) (ρ' : HState) : Prop where
  pre : Q₀ <+: Q
  prop : ∀ z ∈ Q.drop f, P z
  closed : ∀ k, f ≤ k → k < h → (hk : k < Q.length) → ∀ z ∈ rowN E Q[k], z ∈ Q
  queue : QAt v d u Q cid ρ'
  hd : ρ'.var (v + 1202) = h
  fh : f ≤ h
  hl : h ≤ Q.length
  flag : ρ'.var (v + 1215) = if h < Q.length then 1 else 0
  fr : Fr (WS v) (BS d) ρ ρ'

/-- **The breadth-first search** from the queue `Q₀`, whose points from the position `f` on
satisfy `P`, expands every point from the position `f` on. -/
theorem loop_wp {w v d f : ℕ} {E : Mat u} {P : ℕ → Prop} {Q₀ : List ℕ} {cid : ℕ → ℕ}
    {ρ : HState} (hC : Ctx w v d u E ρ) (hq : QAt v d u Q₀ cid ρ) (hf : f < Q₀.length)
    (h02 : ρ.var (v + 1202) = f) (h15 : ρ.var (v + 1215) = 1)
    (hck : ∀ z, z ∉ Q₀ → cid z = ρ.var (v + 214))
    (hP : ∀ z ∈ Q₀.drop f, P z) (hPc : ∀ y, P y → ∀ z ∈ rowN E y, P z) :
    WP w (.loop (v + 1215) (step v d)) (fun c ρ' => ∃ Q,
      BInv v d u E f P Q₀ cid ρ Q Q.length ρ' ∧
      c ≤ 12 * (Q.length - f) + 11 * ((Q.drop f).map fun y => (rowN E y).length).sum + 1)
      ρ := by
  refine wp_loop (fun k ρ' => ∃ Q h, BInv v d u E f P Q₀ cid ρ Q h ρ' ∧
      k ≤ 12 * (h - f) + 11 * degSeg (rowN E) Q f h) (fun ρ' => u + 1 - ρ'.var (v + 1202))
    (fun k ρ' hI' hc => ?_) (fun k ρ' hI' hc => ?_) ?_
  · -- one step
    obtain ⟨Q, h, hI, hcost⟩ := hI'
    have hfh := hI.fh
    have hhQ : h < Q.length := by
      by_contra hc'
      exact hc (by rw [hI.flag]; simp [hc'])
    have hQl := hI.queue.length_le
    have hC' := hC.of_fr hI.fr (by simp [WS]) (by simp [WS]) (by simp [BS]) (by simp [BS])
    refine (step_wp hC' hI.queue hhQ hI.hd (fun z hz => ?_)).mono
      fun c ρ'' ⟨hc', hq'', h02'', h15'', hf''⟩ => ?_
    · rw [hI.fr.var _ (by simp [WS])]
      exact hck z fun h' => hz (hI.pre.subset h')
    set y := Q[h] with hy
    set Q' := (rowN E y).foldl (visit (fun _ => 1)) Q with hQ'
    have hpre : Q <+: Q' := prefix_foldl_visit _ (rowN E y) Q
    have hPy : P y := hI.prop y (by
      rw [List.mem_iff_getElem]
      exact ⟨h - f, by rw [List.length_drop]; omega, by simp [hy, Nat.add_sub_cancel' hI.fh]⟩)
    have hmemQ' : ∀ z, z ∈ Q' ↔ z ∈ Q ∨ (z ∈ rowN E y ∧ (1 : ℕ) ≠ 0) :=
      mem_foldl_visit _ (rowN E y) Q
    have hQ'l := hpre.length_le
    have hget : ∀ k (hk : k < Q.length), Q'[k]'(by omega) = Q[k] := fun k hk =>
      (List.IsPrefix.getElem hpre hk).symm
    refine ⟨⟨Q', h + 1, ⟨hI.pre.trans hpre, fun z hz => ?_, fun k h₁ h₂ hk z hz => ?_, hq'',
      h02'', hI.fh.trans (Nat.le_succ h), ?_, by rw [h15''], hI.fr.trans hf''⟩, ?_⟩, ?_⟩
    · obtain ⟨t, ht⟩ := hpre
      rw [← ht, List.drop_append_of_le_length (by have := hI.hl; omega)] at hz
      rcases List.mem_append.1 hz with h' | h'
      · exact hI.prop z h'
      · have hzQ' : z ∈ Q' := by rw [← ht]; exact List.mem_append_right _ h'
        rcases (hmemQ' z).1 hzQ' with h'' | ⟨h'', -⟩
        · have hnd := hq''.nodup
          rw [← ht, List.nodup_append] at hnd
          exact absurd rfl (hnd.2.2 z h'' z h')
        · exact hPc y hPy z h''
    · by_cases hkh : k < h
      · have hk' : k < Q.length := by omega
        rw [hget k hk'] at hz
        exact hpre.subset (hI.closed k h₁ hkh hk' z hz)
      · obtain rfl : k = h := by omega
        rw [hget k hhQ] at hz
        exact (hmemQ' z).2 (Or.inr ⟨hz, one_ne_zero⟩)
    · omega
    · have := degSeg_succ (R := rowN E) hpre hI.fh hhQ
      rw [this, ← hy]
      omega
    · rw [h02'', hI.hd]; omega
  · -- the exit
    obtain ⟨Q, h, hI, hcost⟩ := hI'
    have hhQ : h = Q.length := by
      have := hI.hl
      by_contra hc'
      rw [hI.flag] at hc
      simp [show h < Q.length by omega] at hc
    subst hhQ
    refine ⟨Q, hI, ?_⟩
    have : degSeg (rowN E) Q f Q.length = ((Q.drop f).map fun y => (rowN E y).length).sum := by
      rw [degSeg, List.take_length]
    omega
  · refine ⟨Q₀, f, ⟨List.prefix_refl _, hP, fun k h₁ h₂ => absurd h₁ (by omega),
      hq, h02, le_rfl, hf.le, by rw [h15]; simp [hf], Fr.refl ρ⟩, by simp [degSeg]⟩

end GraphLinear.PhasesMachine.CompSearch
