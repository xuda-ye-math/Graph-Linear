import GraphLinear.KernelMachine.CycWalk

/-!
# Finding the pure cycles

The machine scans the vertices in increasing order and reads the cycle of every vertex of a pure
cycle (kind `4`) that no earlier cycle contains (`cycScan`). Every pure cycle is read exactly
once, as a cyclic sequence whose consecutive pairs are the core edges at its vertices
(`cycScan_spec`): after the vertices below `s`, the cycles read are the components of the core
graph of the pure cycle vertices below `s`.
-/

namespace GraphLinear.KernelMachine

open Finset Decomp Necklace

/-- One step of the scan: the vertex `s` starts a new cycle when it has kind `4` and lies on no
cycle read so far. -/
def scanStep (R : ℕ → List ℕ) (cd kd : ℕ → ℕ) (N : ℕ) (acc : List (List ℕ)) (s : ℕ) :
    List (List ℕ) :=
  if kd s = 4 ∧ s ∉ acc.flatten then acc ++ [cread R cd N s] else acc

/-- The readings of the pure cycles, in the order of their least vertices. -/
def cycScan (R : ℕ → List ℕ) (cd kd : ℕ → ℕ) (N : ℕ) : List (List ℕ) :=
  (List.range N).foldl (scanStep R cd kd N) []

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- The vertices of kind `4` are the vertices of the pure cycles. -/
theorem kind_eq_four_iff (v : Fin n) : kind G v = 4 ↔ IsCycleVertex G v := by
  unfold kind
  by_cases hb : v ∈ branchSet G
  · have h3 := (mem_branchSet_iff G).1 hb
    simp only [hb, ↓reduceIte]
    exact ⟨fun h => absurd h (by decide), fun hc => by have := hc.coreDeg_eq; omega⟩
  · simp only [hb, ↓reduceIte]
    by_cases hp : IsPathVertex G v
    · simp only [hp, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun hc => absurd hc hp.2.2⟩
    · simp only [hp, ↓reduceIte]
      by_cases hc : IsCycleVertex G v
      · simp [hc]
      · simp only [hc, ↓reduceIte, iff_false]
        split_ifs <;> decide

theorem isCycleVertex_of_coreReachable {u v : Fin n}
    (hu : IsCycleVertex G u) (hr : (coreGraph G).Reachable u v) : IsCycleVertex G v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hu
  | cons hab _ ih => exact ih (CycWalk.isCycleVertex_of_adj G hu hab)

theorem ext0_kind_eq_four_iff {s : ℕ} (hs : s < n) :
    ext0 (kind G) s = 4 ↔ IsCycleVertex G ⟨s, hs⟩ := by
  simp only [ext0, hs, ↓reduceDIte]
  exact kind_eq_four_iff _

/-- The invariant of the scan after the vertices below `s`. -/
def ScanInv (G : Graph n) [DecidableRel G.Adj] (s : ℕ) (acc : List (List ℕ)) : Prop :=
  ∃ accF : List (List (Fin n)), acc = accF.map (List.map Fin.val) ∧ accF.flatten.Nodup ∧
    (∀ v, v ∈ accF.flatten ↔ ∃ u : Fin n, u.val < s ∧ IsCycleVertex G u ∧
      (coreGraph G).Reachable u v) ∧
    ∀ c ∈ accF, c.Nodup ∧ 3 ≤ c.length ∧ ∀ a ∈ c, ∀ b, CycAdj c a b ↔ (coreGraph G).Adj a b

theorem scanInv_step (hR : Routines.Peel.IsRowsOf G R) {s : ℕ} (hs : s < n)
    {acc : List (List ℕ)} (h : ScanInv G s acc) :
    ScanInv G (s + 1) (scanStep R (ext0 (coreDeg G)) (ext0 (kind G)) n acc s) := by
  obtain ⟨accF, rfl, hnd, hmem, hc⟩ := h
  set sF : Fin n := ⟨s, hs⟩
  have hflat : ∀ x : Fin n, x.val ∈ (accF.map (List.map Fin.val)).flatten ↔ x ∈ accF.flatten :=
    fun x => by
      rw [← List.map_flatten, List.mem_map]
      exact ⟨fun ⟨y, hy, e⟩ => Fin.ext e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  unfold scanStep
  by_cases hcyc : IsCycleVertex G sF
  · by_cases hin : sF ∈ accF.flatten
    · rw [ite_eq_right (by rintro ⟨-, h⟩; exact h ((hflat sF).2 hin))]
      refine ⟨accF, rfl, hnd, fun v => ⟨fun hv => ?_, fun ⟨u, hu, huc, hr⟩ => ?_⟩, hc⟩
      · obtain ⟨u, hu, huc, hr⟩ := (hmem v).1 hv
        exact ⟨u, by omega, huc, hr⟩
      · by_cases hus : u.val < s
        · exact (hmem v).2 ⟨u, hus, huc, hr⟩
        · obtain rfl : u = sF := Fin.ext (by simp [sF]; omega)
          obtain ⟨u', hu', hu'c, hr'⟩ := (hmem sF).1 hin
          exact (hmem v).2 ⟨u', hu', hu'c, hr'.trans hr⟩
    · obtain ⟨d, hdn, hd3, -, hdadj, hdmem, -, hrd⟩ := cread_spec hR sF hcyc
      rw [ite_eq_left ⟨(ext0_kind_eq_four_iff hs).2 hcyc, fun h => hin ((hflat sF).1 h)⟩]
      refine ⟨accF ++ [d], by rw [List.map_append, List.map_singleton, ← hrd], ?_, fun v => ?_, ?_⟩
      · rw [List.flatten_append, List.flatten_singleton, List.nodup_append]
        refine ⟨hnd, hdn, fun x hx y hy e => ?_⟩
        subst e
        obtain ⟨u, hu, huc, hr⟩ := (hmem x).1 hx
        exact hin ((hmem sF).2 ⟨u, hu, huc, hr.trans ((hdmem x).1 hy).symm⟩)
      · rw [List.flatten_append, List.flatten_singleton, List.mem_append, hmem, hdmem]
        constructor
        · rintro (⟨u, hu, huc, hr⟩ | hr)
          · exact ⟨u, by omega, huc, hr⟩
          · exact ⟨sF, by simp [sF], hcyc, hr⟩
        · rintro ⟨u, hu, huc, hr⟩
          by_cases hus : u.val < s
          · exact Or.inl ⟨u, hus, huc, hr⟩
          · obtain rfl : u = sF := Fin.ext (by simp [sF]; omega)
            exact Or.inr hr
      · intro c hc'
        rcases List.mem_append.1 hc' with hc' | hc'
        · exact hc c hc'
        · rw [List.mem_singleton] at hc'
          subst hc'
          exact ⟨hdn, hd3, hdadj⟩
  · rw [ite_eq_right (by rintro ⟨h, -⟩; exact hcyc ((ext0_kind_eq_four_iff hs).1 h))]
    refine ⟨accF, rfl, hnd, fun v => ⟨fun hv => ?_, fun ⟨u, hu, huc, hr⟩ => ?_⟩, hc⟩
    · obtain ⟨u, hu, huc, hr⟩ := (hmem v).1 hv
      exact ⟨u, by omega, huc, hr⟩
    · have hus : u.val < s := by
        by_contra hus
        exact hcyc (by convert huc; exact Fin.ext (by simp [sF]; omega))
      exact (hmem v).2 ⟨u, hus, huc, hr⟩

theorem scanInv_foldl (hR : Routines.Peel.IsRowsOf G R) :
    ∀ s ≤ n, ScanInv G s
      ((List.range s).foldl (scanStep R (ext0 (coreDeg G)) (ext0 (kind G)) n) []) := by
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨[], rfl, List.nodup_nil, fun v => ?_, fun c hc => by simp at hc⟩
    simp
  | succ s ih =>
    intro hs
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact scanInv_step hR (by omega) (ih (by omega))

/-- **The scan reads every pure cycle once.** -/
theorem cycScan_spec (hR : Routines.Peel.IsRowsOf G R) :
    ∃ csF : List (List (Fin n)),
      cycScan R (ext0 (coreDeg G)) (ext0 (kind G)) n = csF.map (List.map Fin.val) ∧
      csF.flatten.Nodup ∧ (∀ v, v ∈ csF.flatten ↔ IsCycleVertex G v) ∧
      ∀ c ∈ csF, c.Nodup ∧ 3 ≤ c.length ∧
        ∀ a ∈ c, ∀ b, CycAdj c a b ↔ (coreGraph G).Adj a b := by
  obtain ⟨csF, h1, h2, h3, h4⟩ := scanInv_foldl hR n le_rfl
  refine ⟨csF, h1, h2, fun v => ?_, h4⟩
  rw [h3]
  constructor
  · rintro ⟨u, -, hu, hr⟩
    exact isCycleVertex_of_coreReachable hu hr
  · exact fun hv => ⟨v, v.2, hv, SimpleGraph.Reachable.refl v⟩

end GraphLinear.KernelMachine
