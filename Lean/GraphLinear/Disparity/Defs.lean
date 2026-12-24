import GraphLinear.Blocks.Thin
import GraphLinear.Blocks.AdjMat
import GraphLinear.Samples.Respects
import GraphLinear.Scales

/-!
# Row differences within a colour: the two auxiliary partitions

`disparity def::rows`. A fixed graph `J` on `Fin n` is read inside an active set `act`: the
neighbourhood of `x` is `rowOn (adjMat J) act x` and its degree is `dg J act x`. The marks are
samples on all of `Fin n`; the first sample is `M₁`, the second `M₂`.

* `S_x` (`low`) is the set of neighbours of no larger degree.
* `Q₀` records `d_x`, `|S_x|`, a singleton colour for each point of `M₁` and the adjacency to
  each point of `M₁`; `Q₁` records `Q₀⁺` (one round on `J`), a singleton colour for each point
  of `M₂` and the adjacency to each point of `M₂`. Both are ranks of explicit keys among the
  active points, a fixed rule depending on `(J, act, M₁, M₂)` only; their cells are those of
  the outline (`Q₀_eq_iff`, `Q₁_eq_iff`).
* The reference matrix `B = Thin(J, Q₁)` (`refMat`) with its kept colours `Q₁⁺⁺` (`refCol`),
  the row gaps `z_x = max_{y ∈ Q₁(x)} |N_J(x) △ N_J(y)|` (`rowGap`) and the event of
  `disparity lem::up` (`UpEvent`).

Only the marks of the active set matter (`Q₀_congr`, `Q₁_congr`, `upEvent_congr`).
-/

namespace GraphLinear.Disparity

open Finset Blocks Samples Scales

variable {n : ℕ}

/-- The degree of `x` inside the active set, `d_x = d_J(x)` (`disparity def::rows`). -/
noncomputable abbrev dg (J : Graph n) (act : Finset (Fin n)) (x : Fin n) : ℕ :=
  mdegOn (adjMat J) act x

/-- `disparity def::rows`: `S_x = {z ∈ N_J(x) : d_z ≤ d_x}`, the neighbours of no larger
degree. -/
noncomputable def low (J : Graph n) (act : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (rowOn (adjMat J) act x).filter fun z => dg J act z ≤ dg J act x

/-- The sampled part `S ∩ M` of a set. -/
def hit (M : Sample n) (S : Finset (Fin n)) : Finset (Fin n) := S.filter fun v => M v = true

/-- The singleton colour of a sampled point: `x + 1` for `x ∈ M` and `0` otherwise. -/
def markTag (M : Sample n) (x : Fin n) : ℕ := if M x = true then (x : ℕ) + 1 else 0

/-- The key of the first auxiliary partition (`disparity def::rows`): `d_x`, `|S_x|`, a
singleton colour for the points of `M₁`, and the adjacency to each point of `M₁`. -/
noncomputable def key₀ (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) (x : Fin n) :
    ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ List (Fin n))) :=
  toLex (dg J act x, toLex (#(low J act x), toLex (markTag M₁ x,
    (hit M₁ (rowOn (adjMat J) act x)).sort (· ≤ ·))))

/-- `disparity def::rows`: the first auxiliary partition `Q₀`, ordered by the rank of its key
among the points of the active set (an explicit instance of "any fixed rule"). -/
noncomputable def Q₀ (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) (x : Fin n) : ℕ :=
  Rank.rankIn (act.image (key₀ J act M₁)) (key₀ J act M₁ x)

/-- The key of the second auxiliary partition: `Q₀⁺` (one round on `J`), a singleton colour
for the points of `M₂`, and the adjacency to each point of `M₂`. -/
noncomputable def key₁ (J : Graph n) (act : Finset (Fin n)) (M₁ M₂ : Sample n) (x : Fin n) :
    ℕ ×ₗ (ℕ ×ₗ List (Fin n)) :=
  toLex (round (adjMat J) act (Q₀ J act M₁) x, toLex (markTag M₂ x,
    (hit M₂ (rowOn (adjMat J) act x)).sort (· ≤ ·)))

/-- `disparity def::rows`: the second auxiliary partition `Q₁`, a function of `(J, M₁, M₂)`
only. -/
noncomputable def Q₁ (J : Graph n) (act : Finset (Fin n)) (M₁ M₂ : Sample n) (x : Fin n) : ℕ :=
  Rank.rankIn (act.image (key₁ J act M₁ M₂)) (key₁ J act M₁ M₂ x)

/-- `disparity def::rows`: the reference matrix `B = Thin(J, Q₁)`, fixed before the last two
samples are exposed. -/
noncomputable def refMat (J : Graph n) (act : Finset (Fin n)) (M₁ M₂ : Sample n) : Mat n :=
  thin (adjMat J) act (Q₁ J act M₁ M₂)

/-- The colours kept with the reference matrix, `Q₁⁺⁺` (two rounds on `J` from `Q₁`; read by
`isolation def::parts`). -/
noncomputable def refCol (J : Graph n) (act : Finset (Fin n)) (M₁ M₂ : Sample n) : Fin n → ℕ :=
  roundsOn (adjMat J) act (Q₁ J act M₁ M₂) 2

/-- `disparity def::rows`: `z_x = max_{y ∈ Q₁(x)} |N_J(x) △ N_J(y)|`. -/
noncomputable def rowGap (J : Graph n) (act : Finset (Fin n)) (M₁ M₂ : Sample n) (x : Fin n) :
    ℕ :=
  rowDiffOn (adjMat J) act (Q₁ J act M₁ M₂) x

/-- **The event of `disparity lem::up`** for the coefficient `a` and the constant `K`:
`max_x z_x ≤ 2L` and `∑_x f_a(z_x) ≤ K (n + |E(J)|)`. It depends on `(J, M₁, M₂)` only. -/
structure UpEvent (a j : ℕ) (K : ℝ) (J : Graph n) (act : Finset (Fin n)) (M₁ M₂ : Sample n) :
    Prop where
  /-- `max_x z_x ≤ 2L`. -/
  max_le : ∀ x ∈ act, rowGap J act M₁ M₂ x ≤ 2 * L j n
  /-- `∑_x f_a(z_x) ≤ K (n + |E(J)|)`. -/
  sum_le : (∑ x ∈ act, (f a j (rowGap J act M₁ M₂ x) : ℝ)) ≤
    K * ((n : ℝ) + Input.edgeCount J)


/-! ### The cells of `Q₀` and `Q₁` -/

/-- Two points have the same tag iff they are equal or both unsampled. -/
theorem markTag_eq_iff (M : Sample n) (x y : Fin n) :
    markTag M x = markTag M y ↔ x = y ∨ (M x = false ∧ M y = false) := by
  unfold markTag
  constructor
  · intro h
    by_cases hx : M x = true
    · by_cases hy : M y = true
      · left
        simp only [hx, hy, ite_true] at h
        exact Fin.ext (by omega)
      · simp [hx, hy] at h
    · by_cases hy : M y = true
      · simp [hx, hy] at h
      · right
        exact ⟨by simpa using hx, by simpa using hy⟩
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · simp [hx, hy]

/-- The cells of `Q₀` inside the active set (`disparity def::rows`): equal degrees, equal
`|S_x|`, equal singleton tags, equal adjacency to `M₁`. -/
theorem Q₀_eq_iff (J : Graph n) {act : Finset (Fin n)} (M₁ : Sample n) {x y : Fin n}
    (hx : x ∈ act) (hy : y ∈ act) :
    Q₀ J act M₁ x = Q₀ J act M₁ y ↔
      dg J act x = dg J act y ∧ #(low J act x) = #(low J act y) ∧
        markTag M₁ x = markTag M₁ y ∧
          hit M₁ (rowOn (adjMat J) act x) = hit M₁ (rowOn (adjMat J) act y) := by
  unfold Q₀
  rw [Rank.rankIn_inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)]
  unfold key₀
  simp only [toLex_inj, Prod.mk.injEq]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩))
  · have := congrArg List.toFinset h
    simpa using this
  · rw [h]

/-- The cells of `Q₁` inside the active set (`disparity def::rows`): equal colours of `Q₀⁺`,
equal singleton tags, equal adjacency to `M₂`. -/
theorem Q₁_eq_iff (J : Graph n) {act : Finset (Fin n)} (M₁ M₂ : Sample n) {x y : Fin n}
    (hx : x ∈ act) (hy : y ∈ act) :
    Q₁ J act M₁ M₂ x = Q₁ J act M₁ M₂ y ↔
      round (adjMat J) act (Q₀ J act M₁) x = round (adjMat J) act (Q₀ J act M₁) y ∧
        markTag M₂ x = markTag M₂ y ∧
          hit M₂ (rowOn (adjMat J) act x) = hit M₂ (rowOn (adjMat J) act y) := by
  unfold Q₁
  rw [Rank.rankIn_inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)]
  unfold key₁
  simp only [toLex_inj, Prod.mk.injEq]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩)
  · have := congrArg List.toFinset h
    simpa using this
  · rw [h]

/-- `Q₁` refines `Q₀⁺`. -/
theorem Q₁_refinesOn_round (J : Graph n) (act : Finset (Fin n)) (M₁ M₂ : Sample n) :
    RefinesOn act (Q₁ J act M₁ M₂) (round (adjMat J) act (Q₀ J act M₁)) :=
  fun _ hx _ hy h => ((Q₁_eq_iff J M₁ M₂ hx hy).1 h).1

/-- `Q₁` refines `Q₀`. -/
theorem Q₁_refinesOn_Q₀ (J : Graph n) (act : Finset (Fin n)) (M₁ M₂ : Sample n) :
    RefinesOn act (Q₁ J act M₁ M₂) (Q₀ J act M₁) :=
  (Q₁_refinesOn_round J act M₁ M₂).trans (round_refinesOn _ _ _)

/-- The points of `M₁` are singletons of `Q₀`. -/
theorem Q₀_isolates (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) :
    Isolates act M₁ (Q₀ J act M₁) := by
  intro x hx hM y hy h
  have h1 := ((Q₀_eq_iff J M₁ hy hx).1 h).2.2.1
  rcases (markTag_eq_iff M₁ y x).1 h1 with h2 | h2
  · exact h2
  · rw [hM] at h2
    exact absurd h2.2 (by simp)

/-- The points of `M₂` are singletons of `Q₁`. -/
theorem Q₁_isolates (J : Graph n) (act : Finset (Fin n)) (M₁ M₂ : Sample n) :
    Isolates act M₂ (Q₁ J act M₁ M₂) := by
  intro x hx hM y hy h
  have h1 := ((Q₁_eq_iff J M₁ M₂ hy hx).1 h).2.1
  rcases (markTag_eq_iff M₂ y x).1 h1 with h2 | h2
  · exact h2
  · rw [hM] at h2
    exact absurd h2.2 (by simp)

/-- The points of `M₁` are singletons of `Q₁` as well. -/
theorem Q₁_isolates_first (J : Graph n) (act : Finset (Fin n)) (M₁ M₂ : Sample n) :
    Isolates act M₁ (Q₁ J act M₁ M₂) :=
  fun x hx hM y hy h => Q₀_isolates J act M₁ x hx hM y hy (Q₁_refinesOn_Q₀ J act M₁ M₂ y hy x hx h)

/-- **The marks restrict to the active set**: `Q₀` on the active set depends only on the
marks of the active set. -/
theorem Q₀_congr (J : Graph n) {act : Finset (Fin n)} {M₁ M₁' : Sample n}
    (h : ∀ v ∈ act, M₁ v = M₁' v) {x : Fin n} (hx : x ∈ act) :
    Q₀ J act M₁ x = Q₀ J act M₁' x := by
  have hk : ∀ y ∈ act, key₀ J act M₁ y = key₀ J act M₁' y := by
    intro y hy
    unfold key₀ markTag hit
    rw [h y hy, filter_congr fun v hv => by rw [h v (rowOn_subset _ _ _ hv)]]
  unfold Q₀
  rw [image_congr (fun y hy => hk y hy), hk x hx]

/-- `Q₁` on the active set depends only on the marks of the active set. -/
theorem Q₁_congr (J : Graph n) {act : Finset (Fin n)} {M₁ M₁' M₂ M₂' : Sample n}
    (h₁ : ∀ v ∈ act, M₁ v = M₁' v) (h₂ : ∀ v ∈ act, M₂ v = M₂' v) {x : Fin n} (hx : x ∈ act) :
    Q₁ J act M₁ M₂ x = Q₁ J act M₁' M₂' x := by
  have hk : ∀ y ∈ act, key₁ J act M₁ M₂ y = key₁ J act M₁' M₂' y := by
    intro y hy
    unfold key₁ markTag hit
    have hr : round (adjMat J) act (Q₀ J act M₁) y = round (adjMat J) act (Q₀ J act M₁') y :=
      roundsOn_congr (k := 1) (fun _ _ _ _ => rfl) (fun z hz => Q₀_congr J h₁ hz) hy
    rw [hr, h₂ y hy, filter_congr fun v hv => by rw [h₂ v (rowOn_subset _ _ _ hv)]]
  unfold Q₁
  rw [image_congr (fun y hy => hk y hy), hk x hx]

/-- The quantity `z_x` depends only on the marks of the active set. -/
theorem rowGap_congr (J : Graph n) {act : Finset (Fin n)} {M₁ M₁' M₂ M₂' : Sample n}
    (h₁ : ∀ v ∈ act, M₁ v = M₁' v) (h₂ : ∀ v ∈ act, M₂ v = M₂' v) {x : Fin n} (hx : x ∈ act) :
    rowGap J act M₁ M₂ x = rowGap J act M₁' M₂' x := by
  unfold rowGap rowDiffOn
  have hc : cellOn act (Q₁ J act M₁ M₂) x = cellOn act (Q₁ J act M₁' M₂') x := by
    unfold cellOn
    exact filter_congr fun z hz => by rw [Q₁_congr J h₁ h₂ hz, Q₁_congr J h₁ h₂ hx]
  rw [hc]

/-- **The event of `lem::up` depends only on the marks of the active set.** -/
theorem upEvent_congr {a j : ℕ} {K : ℝ} (J : Graph n) {act : Finset (Fin n)}
    {M₁ M₁' M₂ M₂' : Sample n} (h₁ : ∀ v ∈ act, M₁ v = M₁' v) (h₂ : ∀ v ∈ act, M₂ v = M₂' v)
    (h : UpEvent a j K J act M₁ M₂) : UpEvent a j K J act M₁' M₂' := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [← rowGap_congr J h₁ h₂ hx]
    exact h.max_le x hx
  · have e : ∑ x ∈ act, (f a j (rowGap J act M₁' M₂' x) : ℝ) =
        ∑ x ∈ act, (f a j (rowGap J act M₁ M₂ x) : ℝ) :=
      sum_congr rfl fun x hx => by rw [rowGap_congr J h₁ h₂ hx]
    rw [e]
    exact h.sum_le

end GraphLinear.Disparity
