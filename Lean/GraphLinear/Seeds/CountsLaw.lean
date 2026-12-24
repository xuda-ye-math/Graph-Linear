import GraphLinear.Seeds.ExposureLaw
import GraphLinear.Seeds.Occupancy

/-!
# The multinomial law of the attachment counts (`seeds lem::occupancy`, step 1a)

The allowed attachment maps of revealed data are the maps `attachMaps I C` sending each vertex of
a finite set `J = I` to `none` or to a vertex of `C`, and every other vertex to `none`. Among
them, the maps whose fibre over each `v ∈ C` has `y v` elements are
`|J|! / ((|J| - Σ y)! ∏ y_v!)` in number when `Σ y ≤ |J|` (`card_attachMaps_counts`, by
induction on `C`: choose the fibre over one vertex, then a map on the rest of `J`). Each of them
has conditional weight `q₀^(|I| - Σ y) q^(Σ y)`, so the counts are multinomial
(`condProb_counts_eq`), and with `multinomMass_le` their mass is at most the Stirling ratio times
the product of the Poisson masses of mean `μ` (`condProb_counts_le_poisson`).
-/

namespace GraphLinear.Seeds

open Finset Decomp
open scoped Classical

variable {n : ℕ}

/-- The maps sending each vertex of `J` to `none` or to a vertex of `C`, and every other vertex
to `none`. -/
noncomputable def attachMaps (J C : Finset (Fin n)) : Finset (Fin n → Option (Fin n)) :=
  Fintype.piFinset fun i => if i ∈ J then insert none (C.image some) else {none}

/-- The allowed attachment maps of `r` are the maps from `I` to `none` or the core. -/
theorem attachments_eq_attachMaps (r : Graph n) :
    attachments r = attachMaps (isoSet r) (core r) :=
  attachments_eq r

theorem mem_attachMaps {J C : Finset (Fin n)} {g : Fin n → Option (Fin n)} :
    g ∈ attachMaps J C ↔ ∀ i, (i ∉ J → g i = none) ∧ ∀ c, g i = some c → c ∈ C := by
  simp only [attachMaps, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ J
  · simp only [hi, ite_true, mem_insert, mem_image, not_true_eq_false, false_imp_iff, true_and]
    cases g i with
    | none => simp
    | some c => simp
  · simp only [hi, ite_false, mem_singleton, not_false_eq_true, forall_const]
    constructor
    · intro h
      exact ⟨h, fun c hc => by rw [h] at hc; simp at hc⟩
    · exact fun h => h.1

/-- A map of `attachMaps J C` attaches only vertices of `J`. -/
theorem mem_of_mem_attachMaps {J C : Finset (Fin n)} {g : Fin n → Option (Fin n)}
    (hg : g ∈ attachMaps J C) {i c : Fin n} (h : g i = some c) : i ∈ J ∧ c ∈ C := by
  refine ⟨?_, (mem_attachMaps.mp hg i).2 c h⟩
  by_contra hi
  rw [(mem_attachMaps.mp hg i).1 hi] at h
  exact absurd h (by simp)

/-- At most `|J|` vertices are attached to a given vertex. -/
theorem countsOf_le_card {J C : Finset (Fin n)} {g : Fin n → Option (Fin n)}
    (hg : g ∈ attachMaps J C) (v : Fin n) : countsOf g v ≤ #J :=
  card_le_card fun _ hi => (mem_of_mem_attachMaps hg (mem_filter.mp hi).2).1

/-- No vertex is attached to a vertex outside `C`. -/
theorem countsOf_eq_zero {J C : Finset (Fin n)} {g : Fin n → Option (Fin n)}
    (hg : g ∈ attachMaps J C) {v : Fin n} (hv : v ∉ C) : countsOf g v = 0 :=
  card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ _ h => hv (mem_of_mem_attachMaps hg h).2)

/-- The number of attached vertices is the sum of the counts on `C`. -/
theorem card_filter_ne_none {J C : Finset (Fin n)} {g : Fin n → Option (Fin n)}
    (hg : g ∈ attachMaps J C) :
    #(J.filter fun i => g i ≠ none) = ∑ v ∈ C, countsOf g v := by
  have hset : J.filter (fun i => g i ≠ none) =
      C.biUnion fun v => univ.filter fun i => g i = some v := by
    ext i
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨-, hne⟩
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
      exact ⟨c, (mem_of_mem_attachMaps hg hc).2, hc⟩
    · rintro ⟨c, -, h⟩
      exact ⟨(mem_of_mem_attachMaps hg h).1, by simp [h]⟩
  rw [hset, card_biUnion]
  · rfl
  · intro v _ w _ hvw
    refine disjoint_left.mpr fun i hi hi' => hvw ?_
    exact Option.some_injective _ ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hi').2)

/-- The sum of the counts on `C` is at most `|J|`. -/
theorem sum_countsOf_le {J C : Finset (Fin n)} {g : Fin n → Option (Fin n)}
    (hg : g ∈ attachMaps J C) : ∑ v ∈ C, countsOf g v ≤ #J := by
  rw [← card_filter_ne_none hg]
  exact card_filter_le _ _

/-- One step of the count: the maps with prescribed counts on `insert v C` whose fibre over `v`
is `A` correspond to the maps from `J \ A` with the same counts on `C`. -/
theorem card_fibre_attachMaps {J C A : Finset (Fin n)} {v : Fin n} (hv : v ∉ C) (hAJ : A ⊆ J)
    (y : Fin n → ℕ) (hA : #A = y v) :
    #(((attachMaps J (insert v C)).filter fun g => ∀ w ∈ insert v C, countsOf g w = y w).filter
        fun g => (univ.filter fun i => g i = some v) = A) =
      #((attachMaps (J \ A) C).filter fun g => ∀ w ∈ C, countsOf g w = y w) := by
  have hwv : ∀ w ∈ C, w ≠ v := fun w hw h => hv (h ▸ hw)
  refine card_nbij' (fun g x => if x ∈ A then none else g x)
    (fun g x => if x ∈ A then some v else g x) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [mem_coe, mem_filter] at hg ⊢
    obtain ⟨⟨hg, hcnt⟩, hfib⟩ := hg
    have hxA : ∀ x, x ∈ A ↔ g x = some v := fun x => by rw [← hfib]; simp
    have hcnt' : ∀ w ∈ C, countsOf (fun x => if x ∈ A then none else g x) w = countsOf g w := by
      intro w hw
      unfold countsOf
      congr 1
      refine filter_congr fun x _ => ?_
      by_cases hx : x ∈ A
      · simp only [hx, ite_true, reduceCtorEq, false_iff]
        rw [(hxA x).mp hx]
        exact fun h => hwv w hw (Option.some_injective _ h).symm
      · simp [hx]
    refine ⟨mem_attachMaps.mpr fun x => ⟨fun hx => ?_, fun c hc => ?_⟩, fun w hw => ?_⟩
    · by_cases hxA' : x ∈ A
      · simp [hxA']
      · have hxJ : x ∉ J := fun h => hx (mem_sdiff.mpr ⟨h, hxA'⟩)
        simp only [hxA', ite_false]
        exact (mem_attachMaps.mp hg x).1 hxJ
    · by_cases hxA' : x ∈ A
      · simp [hxA'] at hc
      · simp only [hxA', ite_false] at hc
        rcases mem_insert.mp ((mem_attachMaps.mp hg x).2 c hc) with h | h
        · exact absurd ((hxA x).mpr (h ▸ hc)) hxA'
        · exact h
    · rw [hcnt' w hw]
      exact hcnt w (mem_insert_of_mem hw)
  · intro g hg
    simp only [mem_coe, mem_filter] at hg ⊢
    obtain ⟨hg, hcnt⟩ := hg
    have hnv : ∀ x, g x ≠ some v := fun x h => hv (mem_of_mem_attachMaps hg h).2
    have hnA : ∀ x ∈ A, g x = none := fun x hx =>
      (mem_attachMaps.mp hg x).1 fun h => (mem_sdiff.mp h).2 hx
    have hfib : (univ.filter fun i => (if i ∈ A then some v else g i) = some v) = A := by
      ext x
      by_cases hx : x ∈ A
      · simp [hx]
      · simp [hx, hnv x]
    refine ⟨⟨mem_attachMaps.mpr fun x => ⟨fun hx => ?_, fun c hc => ?_⟩, fun w hw => ?_⟩, hfib⟩
    · have hxA : x ∉ A := fun h => hx (hAJ h)
      simp only [hxA, ite_false]
      exact (mem_attachMaps.mp hg x).1 fun h => hx (mem_sdiff.mp h).1
    · by_cases hxA : x ∈ A
      · simp only [hxA, ite_true, Option.some.injEq] at hc
        exact hc ▸ mem_insert_self v C
      · simp only [hxA, ite_false] at hc
        exact mem_insert_of_mem ((mem_attachMaps.mp hg x).2 c hc)
    · rcases mem_insert.mp hw with rfl | hw
      · unfold countsOf
        rw [hfib, hA]
      · rw [← hcnt w hw]
        unfold countsOf
        congr 1
        refine filter_congr fun x _ => ?_
        by_cases hx : x ∈ A
        · simp only [hx, ite_true, Option.some.injEq, hnA x hx, reduceCtorEq, iff_false]
          exact fun h => hwv w hw h.symm
        · simp [hx]
  · intro g hg
    simp only [mem_coe, mem_filter] at hg
    have hxA : ∀ x, x ∈ A ↔ g x = some v := fun x => by rw [← hg.2]; simp
    funext x
    by_cases hx : x ∈ A
    · simp only [hx, ite_true]
      exact ((hxA x).mp hx).symm
    · simp [hx]
  · intro g hg
    simp only [mem_coe, mem_filter] at hg
    funext x
    by_cases hx : x ∈ A
    · simp only [hx, ite_true]
      exact ((mem_attachMaps.mp hg.1 x).1 fun h => (mem_sdiff.mp h).2 hx).symm
    · simp [hx]

/-- The number of maps from `J` to `none` or `C` with `y v` vertices attached to each `v ∈ C` is
the multinomial coefficient `|J|! / ((|J| - Σ y)! ∏ y_v!)`. -/
theorem card_attachMaps_counts (y : Fin n → ℕ) (C : Finset (Fin n)) :
    ∀ J : Finset (Fin n), ∑ v ∈ C, y v ≤ #J →
      #((attachMaps J C).filter fun g => ∀ v ∈ C, countsOf g v = y v) *
        ((#J - ∑ v ∈ C, y v).factorial * ∏ v ∈ C, (y v).factorial) = (#J).factorial := by
  induction C using Finset.induction_on with
  | empty =>
    intro J _
    have h1 : attachMaps J (∅ : Finset (Fin n)) = {fun _ => none} := by
      ext g
      rw [mem_attachMaps, mem_singleton]
      constructor
      · intro h
        funext i
        cases hgi : g i with
        | none => rfl
        | some c => exact absurd ((h i).2 c hgi) (notMem_empty c)
      · rintro rfl i
        simp
    simp [h1]
  | insert v C hv ih =>
    intro J hS
    rw [sum_insert hv] at hS ⊢
    rw [prod_insert hv]
    have hyv : y v ≤ #J := by omega
    have hmaps : Set.MapsTo (fun g : Fin n → Option (Fin n) => univ.filter fun i => g i = some v)
        ((attachMaps J (insert v C)).filter fun g => ∀ w ∈ insert v C, countsOf g w = y w)
        (powersetCard (y v) J) := by
      intro g hg
      simp only [mem_coe, mem_filter] at hg
      simp only [mem_coe, mem_powersetCard]
      refine ⟨fun i hi => (mem_of_mem_attachMaps hg.1 (mem_filter.mp hi).2).1, ?_⟩
      exact hg.2 v (mem_insert_self v C)
    rw [card_eq_sum_card_fiberwise hmaps, sum_mul]
    have hterm : ∀ A ∈ powersetCard (y v) J,
        #({g ∈ (attachMaps J (insert v C)).filter (fun g => ∀ w ∈ insert v C,
            countsOf g w = y w) | (univ.filter fun i => g i = some v) = A}) *
          ((#J - (y v + ∑ w ∈ C, y w)).factorial *
            ((y v).factorial * ∏ w ∈ C, (y w).factorial)) =
          (y v).factorial * (#J - y v).factorial := by
      intro A hA
      obtain ⟨hAJ, hAc⟩ := mem_powersetCard.mp hA
      have hcard : #(J \ A) = #J - y v := by rw [card_sdiff_of_subset hAJ, hAc]
      have h := ih (J \ A) (by rw [hcard]; omega)
      rw [hcard] at h
      rw [card_fibre_attachMaps hv hAJ y hAc, Nat.sub_add_eq, ← h]
      ring
    rw [sum_congr rfl hterm, sum_const, card_powersetCard, smul_eq_mul, ← mul_assoc,
      Nat.choose_mul_factorial_mul_factorial hyv]

/-- The conditional weight of an allowed map with `S` attached vertices is `q₀^(|I| - S) q^S`. -/
theorem attachWeight_eq {r : Graph n} (p : ℝ) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) :
    attachWeight p r f = ((1 - p) / (1 - p + #(core r) * p)) ^
        (#(isoSet r) - ∑ v ∈ core r, countsOf f v) *
      (p / (1 - p + #(core r) * p)) ^ (∑ v ∈ core r, countsOf f v) := by
  rw [attachments_eq_attachMaps] at hf
  rw [← card_filter_ne_none hf, attachWeight,
    ← prod_filter_mul_prod_filter_not (isoSet r) (fun i => f i ≠ none), mul_comm]
  have h := card_filter_add_card_filter_not (s := isoSet r) (fun i => f i ≠ none)
  rw [show #(isoSet r) - #((isoSet r).filter fun i => f i ≠ none) =
    #((isoSet r).filter fun i => ¬ f i ≠ none) by omega]
  congr 1
  · refine (prod_congr rfl fun i hi => ?_).trans (prod_const _)
    rw [not_not.mp (mem_filter.mp hi).2]
    rfl
  · refine (prod_congr rfl fun i hi => ?_).trans (prod_const _)
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hi).2
    rw [hc]
    rfl

/-- `seeds lem::occupancy`, step 1a (the exact multinomial law): the counts of the attachments
on the core vertices are multinomial; the mass of `y` is `0` when `Σ y > |I|`. The identity is
algebraic; the hypotheses `0 ≤ p < 1` are those of the conditional law. -/
theorem condProb_counts_eq {n : ℕ} (r : Graph n) {p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p < 1)
    (y : Fin n → ℕ) :
    condProb p r {f | ∀ v ∈ core r, countsOf f v = y v} =
      if ∑ v ∈ core r, y v ≤ #(isoSet r) then
        multinomMass #(isoSet r) ((1 - p) / (1 - p + #(core r) * p))
          (p / (1 - p + #(core r) * p)) (core r) y
      else 0 := by
  set T := (attachMaps (isoSet r) (core r)).filter fun g => ∀ v ∈ core r, countsOf g v = y v
  have hw : ∀ f ∈ T, attachWeight p r f = ((1 - p) / (1 - p + #(core r) * p)) ^
      (#(isoSet r) - ∑ v ∈ core r, y v) * (p / (1 - p + #(core r) * p)) ^ (∑ v ∈ core r, y v) := by
    intro f hf
    obtain ⟨hf, hcnt⟩ := mem_filter.mp hf
    rw [attachWeight_eq p (by rw [attachments_eq_attachMaps]; exact hf), sum_congr rfl hcnt]
  rw [condProb_eq_sum_filter]
  refine (sum_congr (s₂ := T) ?_ fun _ _ => rfl).trans ?_
  · ext f
    simp only [mem_filter, Set.mem_ofPred_eq, attachments_eq_attachMaps, T]
  rw [sum_congr rfl hw, sum_const, nsmul_eq_mul]
  split_ifs with hS
  · have hc := card_attachMaps_counts y (core r) (isoSet r) hS
    have hpos : (0 : ℝ) < ((#(isoSet r) - ∑ v ∈ core r, y v).factorial : ℝ) *
        ∏ v ∈ core r, ((y v).factorial : ℝ) := by positivity
    have hcR : (#T : ℝ) = (#(isoSet r)).factorial /
        (((#(isoSet r) - ∑ v ∈ core r, y v).factorial : ℝ) *
          ∏ v ∈ core r, ((y v).factorial : ℝ)) := by
      rw [eq_div_iff hpos.ne']
      exact_mod_cast hc
    rw [hcR, multinomMass]
    ring
  · have hT0 : T = ∅ := filter_eq_empty_iff.mpr fun g hg hcnt =>
      hS ((sum_congr rfl hcnt).symm.le.trans (sum_countsOf_le hg))
    rw [hT0, card_empty, Nat.cast_zero, zero_mul]

/-- `seeds lem::occupancy`, step 1: on the core boxes the counts have mass at most the Stirling
ratio times the product of the Poisson masses of mean `μ`. -/
theorem condProb_counts_le_poisson (r : Graph n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (y : Fin n → ℕ) :
    condProb p r {f | ∀ v ∈ core r, countsOf f v = y v} ≤
      stirlingRatio #(isoSet r) * ∏ v ∈ core r, poissonPMF (leafMean p r) (y v) := by
  have hD : 0 < 1 - p + #(core r) * p := by
    have : (0 : ℝ) ≤ #(core r) * p := by positivity
    linarith
  rw [condProb_counts_eq r hp0 hp1 y]
  split_ifs with h
  · have hsum : (1 - p) / (1 - p + #(core r) * p) + #(core r) * (p / (1 - p + #(core r) * p)) =
        1 := by
      field_simp
    have hmean : leafMean p r = #(isoSet r) * (p / (1 - p + #(core r) * p)) := by
      unfold leafMean
      ring
    rw [hmean]
    exact multinomMass_le (core r) #(isoSet r) (div_nonneg (by linarith) hD.le)
      (div_nonneg hp0 hD.le) hsum y h
  · exact mul_nonneg (stirlingRatio_nonneg _)
      (prod_nonneg fun v _ => poissonPMF_nonneg (leafMean_nonneg hp0 hp1) _)

end GraphLinear.Seeds
