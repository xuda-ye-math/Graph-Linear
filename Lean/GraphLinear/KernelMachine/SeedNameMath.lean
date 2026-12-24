import GraphLinear.Forest.Ranks
import GraphLinear.KernelMachine.SeedKernel

/-!
# The seeds and their names from the level ranks

The roots of the forest of the unfoldings (`SeedKernel.kmodel`) are the retained candidates, in
the order of a list `L`; they lie at depth `0`, so their level ranks `rk` order them as their
types `ballCode` (`rk_lt_iff`, `rk_eq_iff`). Hence a retained candidate is a seed exactly when
its rank is taken by one root only (`seed_iff`: the count `cnt` of the rank is one), and the
name of a seed is the number of the ranks below its own that are taken once (`seedName_eq`:
`pre`). The table written by the machine (`outF`: the name plus one at the seeds, zero
elsewhere) is the table `1013` of the kernel branch (`out_eq`), and the number of roots whose
rank is taken once is the number of seeds (`card_seeds`).
-/

namespace GraphLinear.KernelMachine.SeedNameMath

open Finset Decomp HEGraph Kernel SeedForest SeedKernel Routines Structured

/-- The number of the roots `0, …, m - 1` whose rank is `u`. -/
def cnt (rk : ℕ → ℕ) (m u : ℕ) : ℕ := ((List.range m).filter fun i => rk i = u).length

/-- The number of the values below `u` that are taken exactly once. -/
def pre (c : ℕ → ℕ) (u : ℕ) : ℕ := ((List.range u).filter fun u' => c u' = 1).length

/-- The table of the names plus one after the roots `0, …, k - 1` of the list `xs`: at a root
whose rank is taken once, the number of the ranks below its own taken once, plus one. -/
def outF (xs : List ℕ) (rk c : ℕ → ℕ) (k v : ℕ) : ℕ :=
  if v ∈ xs.take k ∧ c (rk (xs.idxOf v)) = 1 then pre c (rk (xs.idxOf v)) + 1 else 0

theorem length_filter_range (m : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range m).filter fun i => decide (p i)).length = #((Finset.range m).filter p) := by
  rw [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card]

theorem length_filter_eq_one {m i : ℕ} {p : ℕ → Prop} [DecidablePred p] (hi : i < m) (hp : p i) :
    ((List.range m).filter fun j => decide (p j)).length = 1 ↔ ∀ j < m, p j → j = i := by
  rw [length_filter_range, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩ j hj hpj
    have hi' : i ∈ (Finset.range m).filter p := mem_filter.2 ⟨mem_range.2 hi, hp⟩
    have hj' : j ∈ (Finset.range m).filter p := mem_filter.2 ⟨mem_range.2 hj, hpj⟩
    rw [ha, mem_singleton] at hi' hj'
    rw [hi', hj']
  · intro h
    refine ⟨i, ext fun j => ?_⟩
    simp only [mem_filter, mem_range, mem_singleton]
    exact ⟨fun ⟨hj, hpj⟩ => h j hj hpj, fun e => e ▸ ⟨hi, hp⟩⟩

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ} {ℓ : ℕ}
  {L : List (KVert G)}

/-- The hypotheses on the roots: rows of `G`, the retained candidates listed once each in `L`,
and a forest that fits into `n` cells. -/
structure Setup (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) (ℓ : ℕ) (L : List (KVert G)) :
    Prop where
  rows : Peel.IsRowsOf G R
  nodup : L.Nodup
  mem : ∀ x, x ∈ L ↔ x ∈ retained G ℓ
  size : ((kmodel G R ℓ).full (L.map (vnum G))).length ≤ n

/-- The forest of the unfoldings of the retained candidates on `n` cells. -/
noncomputable def forestL (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) (ℓ : ℕ)
    (L : List (KVert G)) : Forest.RForest n :=
  (kmodel G R ℓ).forest (L.map (vnum G)) n

/-- The level ranks of the forest, as a function on the numbers. -/
noncomputable def rkL (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) (ℓ : ℕ)
    (L : List (KVert G)) : ℕ → ℕ :=
  ext0 (forestL G R ℓ L).levelRank

namespace Setup

variable (hS : Setup G R ℓ L)
include hS

theorem length_le : L.length ≤ n := by
  have := hS.size
  rw [(kmodel G R ℓ).full_eq, List.length_append, List.length_map, List.length_map] at this
  omega

omit hS in
theorem rk_lt {i : ℕ} (hi : i < n) : rkL G R ℓ L i < n := by
  rw [rkL, show ext0 (forestL G R ℓ L).levelRank i = _ from ext0_val _ ⟨i, hi⟩]
  exact (Forest.RForest.levelRank_lt_card _).trans_le
    ((card_le_univ _).trans_eq (Fintype.card_fin n))

theorem code_eq {i : ℕ} (hi : i < L.length) :
    (forestL G R ℓ L).code ⟨i, by have := hS.length_le; omega⟩ = ballCode G ℓ L[i] := by
  rw [forestL, Model.code_root hS.size (by simpa using hi)]
  simp only [Fin.getElem_fin, List.getElem_map]
  exact codeT_ballCode hS.rows ℓ L[i]

omit hS in
theorem forestL_acyclic : (forestL G R ℓ L).Acyclic := Model.forest_acyclic

omit hS in
theorem depth_eq_zero {i : ℕ} (hi : i < L.length) (h : i < n) :
    (forestL G R ℓ L).depth ⟨i, h⟩ = 0 :=
  Model.forest_depth_root (by simpa using hi)

theorem rk_lt_iff {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    rkL G R ℓ L i < rkL G R ℓ L j ↔ ballCode G ℓ L[i] < ballCode G ℓ L[j] := by
  have hn := hS.length_le
  rw [rkL, show ext0 (forestL G R ℓ L).levelRank i = _ from ext0_val _ ⟨i, by omega⟩,
    show ext0 (forestL G R ℓ L).levelRank j = _ from ext0_val _ ⟨j, by omega⟩,
    Forest.RForest.levelRank_lt_iff forestL_acyclic
      (by rw [depth_eq_zero hi, depth_eq_zero hj]), hS.code_eq hi, hS.code_eq hj]

theorem rk_eq_iff {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    rkL G R ℓ L i = rkL G R ℓ L j ↔ ballCode G ℓ L[i] = ballCode G ℓ L[j] := by
  have hn := hS.length_le
  rw [rkL, show ext0 (forestL G R ℓ L).levelRank i = _ from ext0_val _ ⟨i, by omega⟩,
    show ext0 (forestL G R ℓ L).levelRank j = _ from ext0_val _ ⟨j, by omega⟩,
    Forest.RForest.levelRank_eq_iff forestL_acyclic
      (by rw [depth_eq_zero hi, depth_eq_zero hj]), hS.code_eq hi, hS.code_eq hj]

theorem mem_retained {i : ℕ} (hi : i < L.length) : L[i] ∈ retained G ℓ :=
  (hS.mem _).1 (List.getElem_mem hi)

/-- **A retained candidate is a seed exactly when its rank is taken by one root only.** -/
theorem seed_iff {i : ℕ} (hi : i < L.length) :
    L[i] ∈ seeds G ℓ ↔ cnt (rkL G R ℓ L) L.length (rkL G R ℓ L i) = 1 := by
  rw [cnt, length_filter_eq_one (p := fun j => rkL G R ℓ L j = rkL G R ℓ L i) hi rfl]
  change L[i] ∈ (kernel G).seedsOf (kLeafCount G) ℓ ↔ _
  rw [(kernel G).mem_seedsOf]
  constructor
  · rintro ⟨-, h⟩ j hj e
    have hb := (hS.rk_eq_iff hj hi).1 e
    have hiso := (ballCode_eq_iff G (hS.mem_retained hi) (hS.mem_retained hj)).1 hb.symm
    exact (hS.nodup.getElem_inj_iff).1 (h _ (hS.mem_retained hj) hiso)
  · intro h
    refine ⟨hS.mem_retained hi, fun w hw hiso => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hS.mem w).2 hw)
    have hb := (ballCode_eq_iff G (hS.mem_retained hi) hw).2 hiso
    obtain rfl := h j hj ((hS.rk_eq_iff hj hi).2 hb.symm)
    rfl

theorem idxOf_getElem {i : ℕ} (hi : i < L.length) : L.idxOf L[i] = i :=
  hS.nodup.idxOf_getElem i hi

/-- **The name of a seed** is the number of the ranks below its own that are taken once. -/
theorem seedName_eq {i : ℕ} (hi : i < L.length) (hs : L[i] ∈ seeds G ℓ) :
    seedName G ℓ L[i] =
      pre (cnt (rkL G R ℓ L) L.length) (rkL G R ℓ L i) := by
  have hmemL : ∀ y ∈ seeds G ℓ, ∃ h : L.idxOf y < L.length, L[L.idxOf y] = y :=
    fun y hy => ⟨List.idxOf_lt_length_of_mem ((hS.mem y).2 (seeds_subset_retained G ℓ hy)),
      List.getElem_idxOf _⟩
  have key := Rank.rankIn_image_eq_of_lt_iff (S := seeds G ℓ) (f := ballCode G ℓ)
    (g := fun y => rkL G R ℓ L (L.idxOf y)) (fun v hv w hw => by
      obtain ⟨h1, h2⟩ := hmemL v hv
      obtain ⟨h3, h4⟩ := hmemL w hw
      rw [hS.rk_lt_iff h1 h3, h2, h4]) hs
  have key' : seedName G ℓ L[i] =
      Rank.rankIn ((seeds G ℓ).image fun y => rkL G R ℓ L (L.idxOf y))
        (rkL G R ℓ L (L.idxOf L[i])) := by
    unfold seedName
    convert key using 2
    ext
    simp only [mem_image]
  rw [key']
  simp only [hS.idxOf_getElem hi]
  rw [Rank.rankIn, pre, length_filter_range]
  congr 1
  ext u
  simp only [mem_filter, mem_image, mem_range]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hu⟩
    obtain ⟨h1, h2⟩ := hmemL y hy
    refine ⟨hu, ?_⟩
    have := (hS.seed_iff h1).1 (by rw [h2]; exact hy)
    exact this
  · rintro ⟨hu, hc⟩
    have hpos : 0 < ((List.range L.length).filter fun i => rkL G R ℓ L i = u).length := by
      change 0 < cnt (rkL G R ℓ L) L.length u
      omega
    obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos hpos
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
    refine ⟨⟨L[j], (hS.seed_iff hj.1).2 (by rw [hj.2]; exact hc), ?_⟩, hu⟩
    rw [hS.idxOf_getElem hj.1, hj.2]

/-- **The number of seeds** is the number of roots whose rank is taken once. -/
theorem card_seeds :
    ((List.range L.length).filter fun i =>
      cnt (rkL G R ℓ L) L.length (rkL G R ℓ L i) = 1).length = #(seeds G ℓ) := by
  rw [length_filter_range]
  refine Finset.card_bij (fun i hi => L[i]'(by simp at hi; omega)) (fun i hi => ?_)
    (fun i hi j hj e => (hS.nodup.getElem_inj_iff).1 e) (fun y hy => ?_)
  · simp only [mem_filter, mem_range] at hi
    exact (hS.seed_iff hi.1).2 hi.2
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hS.mem y).2 (seeds_subset_retained G ℓ hy))
    exact ⟨j, mem_filter.2 ⟨mem_range.2 hj, (hS.seed_iff hj).1 hy⟩, rfl⟩

/-- **The table of the names**: the table written by the machine is the table `1013` of the
kernel branch. -/
theorem out_eq :
    tab n (outF (L.map (vnum G)) (rkL G R ℓ L) (cnt (rkL G R ℓ L) L.length) L.length) =
      ktab G fun x => bit (x ∈ seeds G ℓ) * (seedName G ℓ x + 1) := by
  have hxs : (L.map (vnum G)).Nodup := hS.nodup.map fun x y e => (vnum_inj).1 e
  refine List.ext_getElem (by simp [ktab]) fun v h₁ h₂ => ?_
  simp only [length_tab] at h₁
  simp only [tab, List.getElem_map, List.getElem_range, ktab, List.getElem_ofFn]
  rw [outF, List.take_of_length_le (by simp)]
  by_cases hv : v ∈ L.map (vnum G)
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hv
    have hi' : i < L.length := by simpa using hi
    have hx : (L.map (vnum G))[i] = vnum G L[i] := List.getElem_map _
    have hidx : (L.map (vnum G)).idxOf v = i := by rw [← e]; exact hxs.idxOf_getElem i hi
    have hvx : (⟨v, h₁⟩ : Fin n) = L[i].1 := Fin.ext (by show v = _; rw [← e, hx]; rfl)
    have hk : onKernel G (fun x => bit (x ∈ seeds G ℓ) * (seedName G ℓ x + 1)) ⟨v, h₁⟩ =
        some (bit (L[i] ∈ seeds G ℓ) * (seedName G ℓ L[i] + 1)) := by
      rw [hvx, onKernel]
      simp [L[i].2]
    rw [hk, Option.getD_some, hidx]
    by_cases hs : L[i] ∈ seeds G ℓ
    · have hc := (hS.seed_iff hi').1 hs
      simp only [hv, hc, and_self, ↓reduceIte, hS.seedName_eq hi' hs]
      simp [bit, hs]
    · have hc : ¬ cnt (rkL G R ℓ L) L.length (rkL G R ℓ L i) = 1 :=
        fun h => hs ((hS.seed_iff hi').2 h)
      simp only [hc, and_false, ↓reduceIte]
      simp [bit, hs]
  · simp only [hv, false_and, ↓reduceIte]
    unfold onKernel
    split_ifs with hk
    · have hnot : (⟨⟨v, h₁⟩, hk⟩ : KVert G) ∉ seeds G ℓ := fun hs =>
        hv (List.mem_map.2 ⟨_, (hS.mem _).2 (seeds_subset_retained G ℓ hs), rfl⟩)
      simp [bit, hnot]
    · rfl

end Setup

end GraphLinear.KernelMachine.SeedNameMath
