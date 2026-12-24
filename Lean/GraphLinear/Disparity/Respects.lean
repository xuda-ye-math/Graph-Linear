import GraphLinear.Disparity.Degrees

/-!
# The colourings of the algorithm refine the second partition

`components lem::active`, the first claims of its proof: a round separates degrees and reads the
adjacency to every singleton colour, so two rounds from a colouring that isolates `M₁` refine
`Q₀` (`roundsOn_two_refinesOn_Q₀`) and three rounds from a colouring that isolates `M₁` and `M₂`
refine `Q₁` (`roundsOn_three_refinesOn_Q₁`). For every colouring `c₀` that respects the marks,
the colouring `P` of the preparation (three rounds from `c₀`) therefore refines `Q₁`
(`refinesOn_Q₁_of_respects`), its kept colours `P⁺⁺` refine `Q₁⁺⁺` and `Thin(J, P)` differs
from the reference matrix by block changes on `P⁺⁺` (`blockChange_thin_refMat`). The export
`up_respects` is `lem::up` for the matrix `Thin(J, P)` of the algorithm, simultaneously for all
colourings respecting the marks (`StartBound`), in the shape of the hypothesis of
`anchors prop::transfer`.
-/

namespace GraphLinear.Disparity

open Finset Blocks Samples Scales

variable {n : ℕ}

/-- A round separates different degrees. -/
theorem dg_eq_of_round_eq (J : Graph n) {act : Finset (Fin n)} (c : Fin n → ℕ) {x y : Fin n}
    (hx : x ∈ act) (hy : y ∈ act)
    (h : round (adjMat J) act c x = round (adjMat J) act c y) : dg J act x = dg J act y := by
  have h1 : sigOn (adjMat J) act c x = sigOn (adjMat J) act c y :=
    (Rank.rankIn_inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)).1 h
  unfold sigOn at h1
  simp only [toLex_inj, Prod.mk.injEq] at h1
  exact h1.2.1

/-- A round reads the adjacency to every point that is alone in its colour. -/
theorem adj_eq_of_round_eq (J : Graph n) {act : Finset (Fin n)} (c : Fin n → ℕ) {x y v : Fin n}
    (hx : x ∈ act) (hy : y ∈ act) (hv : v ∈ act) (hiso : ∀ z ∈ act, c z = c v → z = v)
    (h : round (adjMat J) act c x = round (adjMat J) act c y) :
    adjMat J x v = adjMat J y v := by
  have hcnt := card_rowOn_cell_eq (adjMat J) c hx hy h (c v)
  have key : ∀ u ∈ act, #((rowOn (adjMat J) act u).filter (c · = c v)) =
      if adjMat J u v = true then 1 else 0 := by
    intro u _
    by_cases hu : adjMat J u v = true
    · rw [ite_eq_left hu]
      have e : (rowOn (adjMat J) act u).filter (c · = c v) = {v} := by
        ext z
        rw [mem_filter, mem_rowOn, mem_singleton]
        constructor
        · rintro ⟨⟨hz, _⟩, hcz⟩
          exact hiso z hz hcz
        · rintro rfl
          exact ⟨⟨hv, hu⟩, rfl⟩
      rw [e, card_singleton]
    · rw [ite_eq_right hu]
      have e : (rowOn (adjMat J) act u).filter (c · = c v) = ∅ := by
        refine filter_eq_empty_iff.2 fun z hz hcz => ?_
        rw [mem_rowOn] at hz
        rw [hiso z hz.1 hcz] at hz
        exact hu hz.2
      rw [e, card_empty]
  rw [key x hx, key y hy] at hcnt
  revert hcnt
  cases adjMat J x v <;> cases adjMat J y v <;> simp

/-- Two rounds read `|S_x|`: the number of neighbours of no larger degree. -/
theorem card_low_eq_of_rounds_eq (J : Graph n) {act : Finset (Fin n)} (c : Fin n → ℕ)
    {x y : Fin n} (hx : x ∈ act) (hy : y ∈ act)
    (h : roundsOn (adjMat J) act c 2 x = roundsOn (adjMat J) act c 2 y) :
    #(low J act x) = #(low J act y) := by
  set c₁ := round (adjMat J) act c with hc₁
  have h' : round (adjMat J) act c₁ x = round (adjMat J) act c₁ y := h
  have hd : dg J act x = dg J act y := dg_eq_of_round_eq J c₁ hx hy h'
  have hfib : ∀ u ∈ act, #(low J act u) = ∑ q ∈ act.image c₁, #((low J act u).filter
      fun z => c₁ z = q) := fun u _ =>
    card_eq_sum_card_fiberwise (fun z hz => mem_coe.2 (mem_image_of_mem _
      (rowOn_subset _ _ _ (low_subset J act u (mem_coe.1 hz)))))
  rw [hfib x hx, hfib y hy]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨z₀, hz₀, rfl⟩ := mem_image.1 hq
  have key : ∀ u ∈ act, (low J act u).filter (fun z => c₁ z = c₁ z₀) =
      if dg J act z₀ ≤ dg J act u then (rowOn (adjMat J) act u).filter (c₁ · = c₁ z₀)
      else ∅ := by
    intro u _
    have hdz : ∀ z ∈ rowOn (adjMat J) act u, c₁ z = c₁ z₀ → dg J act z = dg J act z₀ :=
      fun z hz hcz => dg_eq_of_round_eq J c (rowOn_subset _ _ _ hz) hz₀ hcz
    by_cases hle : dg J act z₀ ≤ dg J act u
    · rw [ite_eq_left hle]
      ext z
      simp only [mem_filter, mem_low]
      constructor
      · rintro ⟨⟨hz, _⟩, hcz⟩
        exact ⟨hz, hcz⟩
      · rintro ⟨hz, hcz⟩
        exact ⟨⟨hz, by rw [hdz z hz hcz]; exact hle⟩, hcz⟩
    · rw [ite_eq_right hle]
      refine filter_eq_empty_iff.2 fun z hz hcz => hle ?_
      rw [mem_low] at hz
      rw [← hdz z hz.1 hcz]
      exact hz.2
  rw [key x hx, key y hy, hd]
  by_cases hle : dg J act z₀ ≤ dg J act y
  · rw [ite_eq_left hle, ite_eq_left hle]
    exact card_rowOn_cell_eq (adjMat J) c₁ hx hy h' (c₁ z₀)
  · rw [ite_eq_right hle, ite_eq_right hle]

/-- A colouring that isolates the sample separates the tags. -/
theorem markTag_eq_of_isolates {act : Finset (Fin n)} {M : Sample n} {c : Fin n → ℕ}
    (hc : Isolates act M c) {x y : Fin n} (hx : x ∈ act) (hy : y ∈ act) (h : c x = c y) :
    markTag M x = markTag M y := by
  rw [markTag_eq_iff]
  by_cases hMx : M x = true
  · exact Or.inl (hc x hx hMx y hy h.symm).symm
  · by_cases hMy : M y = true
    · exact Or.inl (hc y hy hMy x hx h)
    · exact Or.inr ⟨by simpa using hMx, by simpa using hMy⟩

/-- After one round from a colouring that isolates the sample, equal colours have the same
sampled neighbours. -/
theorem hit_rowOn_eq_of_round_eq (J : Graph n) {act : Finset (Fin n)} {M : Sample n}
    {c : Fin n → ℕ} (hc : Isolates act M c) {x y : Fin n} (hx : x ∈ act) (hy : y ∈ act)
    (h : round (adjMat J) act c x = round (adjMat J) act c y) :
    hit M (rowOn (adjMat J) act x) = hit M (rowOn (adjMat J) act y) := by
  ext v
  unfold hit
  simp only [mem_filter, mem_rowOn]
  constructor
  · rintro ⟨⟨hv, ha⟩, hM⟩
    exact ⟨⟨hv, by rw [← adj_eq_of_round_eq J c hx hy hv (hc v hv hM) h]; exact ha⟩, hM⟩
  · rintro ⟨⟨hv, ha⟩, hM⟩
    exact ⟨⟨hv, by rw [adj_eq_of_round_eq J c hx hy hv (hc v hv hM) h]; exact ha⟩, hM⟩

/-- **Two rounds from a colouring that isolates `M₁` refine `Q₀`** ("degrees after one round,
`|S_x|` after two, marks are singletons"). -/
theorem roundsOn_two_refinesOn_Q₀ (J : Graph n) {act : Finset (Fin n)} {M₁ : Sample n}
    {c : Fin n → ℕ} (hc : Isolates act M₁ c) :
    RefinesOn act (roundsOn (adjMat J) act c 2) (Q₀ J act M₁) := by
  intro x hx y hy h
  have h1 : round (adjMat J) act c x = round (adjMat J) act c y :=
    round_refinesOn (adjMat J) act (round (adjMat J) act c) x hx y hy h
  have h0 : c x = c y := round_refinesOn (adjMat J) act c x hx y hy h1
  exact (Q₀_eq_iff J M₁ hx hy).2 ⟨dg_eq_of_round_eq J c hx hy h1,
    card_low_eq_of_rounds_eq J c hx hy h, markTag_eq_of_isolates hc hx hy h0,
    hit_rowOn_eq_of_round_eq J hc hx hy h1⟩

/-- **Three rounds from a colouring that isolates `M₁` and `M₂` refine `Q₁`.** -/
theorem roundsOn_three_refinesOn_Q₁ (J : Graph n) {act : Finset (Fin n)} {M₁ M₂ : Sample n}
    {c : Fin n → ℕ} (hc₁ : Isolates act M₁ c) (hc₂ : Isolates act M₂ c) :
    RefinesOn act (roundsOn (adjMat J) act c 3) (Q₁ J act M₁ M₂) := by
  intro x hx y hy h
  have h3 : round (adjMat J) act (roundsOn (adjMat J) act c 2) x =
      round (adjMat J) act (roundsOn (adjMat J) act c 2) y := h
  have h1 : round (adjMat J) act c x = round (adjMat J) act c y :=
    roundsOn_refinesOn (adjMat J) act c (show 1 ≤ 3 by norm_num) x hx y hy h
  have h0 : c x = c y := round_refinesOn (adjMat J) act c x hx y hy h1
  exact (Q₁_eq_iff J M₁ M₂ hx hy).2
    ⟨round_mono (adjMat J) (roundsOn_two_refinesOn_Q₀ J hc₁) x hx y hy h3,
      markTag_eq_of_isolates hc₂ hx hy h0, hit_rowOn_eq_of_round_eq J hc₂ hx hy h1⟩

/-- **The link to the algorithm**: for every colouring `c₀` that respects the marks, the
colouring `P` of the preparation (three rounds on `J` from `c₀`) refines `Q₁`. -/
theorem refinesOn_Q₁_of_respects (J : Graph n) {act : Finset (Fin n)} {M : Marks n}
    {c₀ : Fin n → ℕ} (h : Respects act M c₀) :
    RefinesOn act (roundsOn (adjMat J) act c₀ 3) (Q₁ J act (M 0) (M 1)) :=
  roundsOn_three_refinesOn_Q₁ J (h.isolates 0) (h.isolates 1)

/-- For every colouring `c₀` that respects the marks, the kept colours `P⁺⁺` (five rounds from
`c₀`) refine the colours `Q₁⁺⁺` kept with the reference matrix. -/
theorem refinesOn_refCol_of_respects (J : Graph n) {act : Finset (Fin n)} {M : Marks n}
    {c₀ : Fin n → ℕ} (h : Respects act M c₀) :
    RefinesOn act (roundsOn (adjMat J) act c₀ 5) (refCol J act (M 0) (M 1)) := by
  have e : roundsOn (adjMat J) act c₀ 5 =
      roundsOn (adjMat J) act (roundsOn (adjMat J) act c₀ 3) 2 :=
    roundsOn_add (adjMat J) act c₀ 3 2
  rw [e]
  exact roundsOn_mono (adjMat J) (refinesOn_Q₁_of_respects J h) 2

/-- For every colouring `c₀` that respects the marks, the matrix `A = Thin(J, P)` of the
algorithm and the reference matrix `B` differ by block changes on `P⁺⁺` (`components
lem::active`). -/
theorem blockChange_thin_refMat (J : Graph n) {act : Finset (Fin n)} {M : Marks n}
    {c₀ : Fin n → ℕ} (h : Respects act M c₀) :
    BlockChange act (roundsOn (adjMat J) act c₀ 5)
      (thin (adjMat J) act (roundsOn (adjMat J) act c₀ 3)) (refMat J act (M 0) (M 1)) := by
  have e : roundsOn (adjMat J) act c₀ 5 =
      roundsOn (adjMat J) act (roundsOn (adjMat J) act c₀ 3) 2 :=
    roundsOn_add (adjMat J) act c₀ 3 2
  have h1 : BlockChange act (roundsOn (adjMat J) act c₀ 5) (adjMat J)
      (thin (adjMat J) act (roundsOn (adjMat J) act c₀ 3)) := by
    rw [e]
    exact thin_blockChange (adjMat_isSymmOn J act) _
  have h2 : BlockChange act (roundsOn (adjMat J) act c₀ 5) (adjMat J)
      (refMat J act (M 0) (M 1)) :=
    (refMat_blockChange J act (M 0) (M 1)).mono (refinesOn_refCol_of_respects J h)
  exact h1.symm.trans h2

/-- The property of the matrix `A = Thin(J, P)` of the algorithm (`P` = three rounds on `J`
from the initial colouring `c₀`) that `lem::up` gives: maximum degree at most `8L` and
`∑_x f_a(d_A(x)) ≤ K (n + |E(J)|)`. A property of a graph on `[n]` with an active set and a
colouring, in the shape of the hypothesis of `anchors prop::transfer`. -/
def StartBound (a j : ℕ) (K : ℝ) (n : ℕ) (J : Graph n) (act : Finset (Fin n))
    (c₀ : Fin n → ℕ) : Prop :=
  (∀ x ∈ act, mdegOn (thin (adjMat J) act (roundsOn (adjMat J) act c₀ 3)) act x ≤ 8 * L j n) ∧
    (∑ x ∈ act, (f a j (mdegOn (thin (adjMat J) act
      (roundsOn (adjMat J) act c₀ 3)) act x) : ℝ)) ≤ K * ((n : ℝ) + Input.edgeCount J)

/-- **`disparity lem::up` for the colourings of the algorithm** (the form read by `components
lem::active` and by `anchors prop::transfer`): for every coefficient `a` there are `c > 0`,
`K`, `N₀` such that for `n ≥ N₀`, every graph and every active set, except with probability
`exp (-c L)` over the marks, for EVERY colouring `c₀` that respects the marks the matrix
`A = Thin(J, P)`, `P` = three rounds from `c₀`, has maximum degree at most `8L` and
`∑_x f_a(d_A(x)) ≤ K (n + |E(J)|)`. -/
theorem up_respects (a j : ℕ) (hj : 1 ≤ j) : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∀ (J : Graph n) (act : Finset (Fin n)),
      markProb {M : Marks n | ∃ c₀ : Fin n → ℕ, Respects act M c₀ ∧
        ¬ StartBound a j K n J act c₀} ≤ Real.exp (-c * (L j n : ℝ)) := by
  obtain ⟨c, hc, K, N₀, h⟩ := up_degrees a j hj
  refine ⟨c, hc, K, N₀, fun n hn J act => le_trans (markProb_mono fun M hM => ?_) (h n hn J act)⟩
  obtain ⟨c₀, hres, hbad⟩ := hM
  intro hU
  have hP := refinesOn_Q₁_of_respects J hres
  exact hbad ⟨hU.deg_le _ hP, hU.sum_deg_le _ hP⟩

end GraphLinear.Disparity
