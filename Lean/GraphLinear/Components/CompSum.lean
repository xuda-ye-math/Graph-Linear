import GraphLinear.Pieces.Comps

/-!
# The cost of the components of an induced graph

`compSum g G U = ∑_{x ∈ U} g(|K_x|)`, with `K_x` the component of `x` in `G[U]`, counts the cost
`g` of every component of `G[U]` once per point. Removing a vertex `u` from `U` loses the
component of `u` and splits it into at most `Δ` components, one for each neighbour of `u`
(`compSum_le_erase`, `compSum_erase_le`); removing a set `D` changes the cost by at most
`|D| Δ c` upwards and `|D| c` downwards when every component costs at most `c`
(`compSum_sdiff`, `isolation lem::third`, step T7).
-/

namespace GraphLinear

open Finset

namespace Components

variable {n : ℕ}

namespace CompSum

variable {G : Graph n}

theorem inducedOn_mono (G : Graph n) {S T : Finset (Fin n)} (h : S ⊆ T) :
    inducedOn G S ≤ inducedOn G T := fun x y hxy => by
  rw [inducedOn_adj] at hxy ⊢
  exact ⟨hxy.1, h hxy.2.1, h hxy.2.2⟩

theorem compAt_subset {U : Finset (Fin n)} {u : Fin n} (hu : u ∈ U) : compAt G U u ⊆ U :=
  subset_of_mem_comps (compAt_mem_comps G hu)

/-- A component of `G[U]` that does not contain `u` is a component of `G[U - u]`. -/
theorem compAt_erase_of_notMem {U : Finset (Fin n)} {u x : Fin n} (hx : x ∈ U)
    (hu : u ∉ compAt G U x) : compAt G (U.erase u) x = compAt G U x := by
  ext w
  rw [mem_compAt_iff, mem_compAt_iff]
  constructor
  · exact fun h => h.mono (inducedOn_mono G (erase_subset u U))
  · intro h
    obtain ⟨p⟩ := h
    have h1 := reachable_compAt p (mem_compAt_self G U x)
    exact h1.mono (inducedOn_mono G fun z hz =>
      mem_erase.2 ⟨fun e => hu (e ▸ hz), compAt_subset hx hz⟩)

/-- A point `x ≠ u` of the component of `u` in `G[U]` lies, in `G[U - u]`, in the component of
a neighbour of `u`. -/
theorem exists_adj_reachable_erase {U : Finset (Fin n)} :
    ∀ {x u : Fin n} (_ : (inducedOn G U).Walk x u), x ≠ u →
      ∃ w, (inducedOn G U).Adj u w ∧ (inducedOn G (U.erase u)).Reachable w x := by
  intro x u p
  induction p with
  | nil => intro h; exact absurd rfl h
  | @cons a c d hadj p ih =>
    intro hne
    by_cases hc : c = d
    · subst hc
      exact ⟨a, hadj.symm, SimpleGraph.Reachable.refl a⟩
    · obtain ⟨w, hw, hr⟩ := ih hc
      refine ⟨w, hw, hr.trans ?_⟩
      have := (inducedOn_adj G U a c).1 hadj
      exact ((inducedOn_adj G (U.erase d) c a).2
        ⟨this.1.symm, mem_erase.2 ⟨hc, this.2.2⟩, mem_erase.2 ⟨hne, this.2.1⟩⟩).reachable

theorem sum_compAt (g : ℕ → ℕ) (U : Finset (Fin n)) (w : Fin n) :
    ∑ x ∈ compAt G U w, g #(compAt G U x) = #(compAt G U w) * g #(compAt G U w) := by
  rw [sum_congr rfl (fun x hx => by rw [Pieces.compAt_eq_of_mem hx] :
    ∀ x ∈ compAt G U w, g #(compAt G U x) = g #(compAt G U w)), sum_const, smul_eq_mul]

/-- A sum over a set covered by a family of sets is at most the sum of the sums. -/
theorem sum_le_sum_cover {ι : Type*} (S : Finset (Fin n)) (N : Finset ι)
    (T : ι → Finset (Fin n)) (F : Fin n → ℕ) (hcov : ∀ x ∈ S, ∃ w ∈ N, x ∈ T w) :
    ∑ x ∈ S, F x ≤ ∑ w ∈ N, ∑ x ∈ T w, F x := by
  classical
  calc ∑ x ∈ S, F x ≤ ∑ x ∈ S, ∑ w ∈ N, (if x ∈ T w then F x else 0) := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨w, hw, hxw⟩ := hcov x hx
        refine le_trans ?_ (single_le_sum (f := fun w => if x ∈ T w then F x else 0)
          (fun _ _ => Nat.zero_le _) hw)
        simp [hxw]
    _ = ∑ w ∈ N, ∑ x ∈ S, (if x ∈ T w then F x else 0) := sum_comm
    _ ≤ ∑ w ∈ N, ∑ x ∈ T w, F x := by
        refine sum_le_sum fun w _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset fun x hx => (mem_filter.1 hx).2

end CompSum

open CompSum

/-- The cost of the components of `G[U]`, counted point by point: `∑_{x ∈ U} g(|K_x|)` with
`K_x` the component of `x` in `G[U]`. -/
noncomputable def compSum (g : ℕ → ℕ) (G : Graph n) (U : Finset (Fin n)) : ℕ :=
  ∑ x ∈ U, g #(compAt G U x)

variable {G : Graph n}

/-- `lem::third`, step T7 (a vertex leaves `U`, one direction): the component of `u` is lost. -/
theorem compSum_le_erase {g : ℕ → ℕ} {c : ℕ} (hc : ∀ r, r * g r ≤ c) {U : Finset (Fin n)}
    {u : Fin n} (hu : u ∈ U) : compSum g G U ≤ compSum g G (U.erase u) + c := by
  classical
  have hK : compAt G U u ⊆ U := compAt_subset hu
  unfold compSum
  rw [← sum_sdiff hK, sum_compAt]
  refine add_le_add ?_ (hc _)
  have hsub : U \ compAt G U u ⊆ U.erase u := fun x hx => by
    rw [mem_sdiff] at hx
    exact mem_erase.2 ⟨fun e => hx.2 (e ▸ mem_compAt_self G U u), hx.1⟩
  refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_)) (sum_le_sum_of_subset hsub)
  rw [mem_sdiff] at hx
  rw [compAt_erase_of_notMem hx.1 fun hux =>
    hx.2 (mem_compAt_iff.2 (mem_compAt_iff.1 hux).symm)]

/-- `lem::third`, step T7 (a vertex leaves `U`, the other direction): the new components lie
in the old component of `u` and each contains a neighbour of `u`. -/
theorem compSum_erase_le [DecidableRel G.Adj] {g : ℕ → ℕ} {c : ℕ} (hc : ∀ r, r * g r ≤ c)
    {U : Finset (Fin n)} {u : Fin n} (hu : u ∈ U) {Δ : ℕ}
    (hdeg : #(U.filter fun w => G.Adj u w) ≤ Δ) :
    compSum g G (U.erase u) ≤ compSum g G U + Δ * c := by
  classical
  have hK : compAt G U u ⊆ U := compAt_subset hu
  have hK' : (compAt G U u).erase u ⊆ U.erase u := erase_subset_erase u hK
  have hsd : U.erase u \ (compAt G U u).erase u = U \ compAt G U u := by
    ext x
    simp only [mem_sdiff, mem_erase]
    constructor
    · rintro ⟨⟨hxu, hxU⟩, hn⟩
      exact ⟨hxU, fun hxK => hn ⟨hxu, hxK⟩⟩
    · rintro ⟨hxU, hxK⟩
      exact ⟨⟨fun e => hxK (e ▸ mem_compAt_self G U u), hxU⟩, fun h => hxK h.2⟩
  unfold compSum
  rw [← sum_sdiff hK', hsd]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_))
      (sum_le_sum_of_subset (sdiff_subset : U \ compAt G U u ⊆ U))
    rw [mem_sdiff] at hx
    rw [compAt_erase_of_notMem hx.1 fun hux =>
      hx.2 (mem_compAt_iff.2 (mem_compAt_iff.1 hux).symm)]
  · have hcov : ∀ x ∈ (compAt G U u).erase u, ∃ w ∈ U.filter fun w => G.Adj u w,
        x ∈ compAt G (U.erase u) w := by
      intro x hx
      rw [mem_erase] at hx
      obtain ⟨p⟩ := (mem_compAt_iff.1 hx.2).symm
      obtain ⟨w, hw, hr⟩ := exists_adj_reachable_erase p hx.1
      have hw' := (inducedOn_adj G U u w).1 hw
      exact ⟨w, mem_filter.2 ⟨hw'.2.2, hw'.1⟩, mem_compAt_iff.2 hr⟩
    refine (sum_le_sum_cover _ _ _ _ hcov).trans ?_
    calc ∑ w ∈ U.filter fun w => G.Adj u w,
          ∑ x ∈ compAt G (U.erase u) w, g #(compAt G (U.erase u) x)
        ≤ ∑ _w ∈ U.filter fun w => G.Adj u w, c :=
          sum_le_sum fun w _ => by rw [sum_compAt]; exact hc _
      _ = #(U.filter fun w => G.Adj u w) * c := by rw [sum_const, smul_eq_mul]
      _ ≤ Δ * c := Nat.mul_le_mul_right _ hdeg

/-- `lem::third`, step T7 (a set `D` leaves `U`): the component cost changes by at most
`|D| Δ c` upwards and `|D| c` downwards, if every component costs at most `c` and every vertex
has at most `Δ` neighbours in `U`. -/
theorem compSum_sdiff [DecidableRel G.Adj] {g : ℕ → ℕ} {c : ℕ} (hc : ∀ r, r * g r ≤ c)
    {U : Finset (Fin n)} {Δ : ℕ} (hdeg : ∀ u ∈ U, #(U.filter fun w => G.Adj u w) ≤ Δ)
    (D : Finset (Fin n)) :
    compSum g G (U \ D) ≤ compSum g G U + #D * (Δ * c) ∧
      compSum g G U ≤ compSum g G (U \ D) + #D * c := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert u D hu ih =>
    rw [sdiff_insert, card_insert_of_notMem hu]
    by_cases huU : u ∈ U \ D
    · have hdeg' : #((U \ D).filter fun w => G.Adj u w) ≤ Δ :=
        (card_le_card (filter_subset_filter _ sdiff_subset)).trans
          (hdeg u (mem_sdiff.1 huU).1)
      have h1 := compSum_erase_le (G := G) hc huU hdeg'
      have h2 := compSum_le_erase (G := G) hc huU
      constructor
      · have := ih.1
        rw [Nat.add_mul, one_mul]
        omega
      · have := ih.2
        rw [Nat.add_mul, one_mul]
        omega
    · rw [erase_eq_of_notMem huU]
      constructor
      · exact ih.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)
      · exact ih.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)

end Components

end GraphLinear
