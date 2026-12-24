import GraphLinear.KernelMachine.SeedPasses
import GraphLinear.KernelMachine.SeedSetup

/-!
# The two phases of the stage `seedNames`

The stage `seedNames` runs in two phases inside eight scratch arrays of `n` cells
(`1100, …, 1107` from the array base `a`).

* `seedBuild t a` builds the forest of the unfoldings of depth `r = ℓ²` of the retained
  candidates (`rootsP`, `bfsLoop`; `seedBuild_wp`): the five arrays of nodes hold the forest
  `SeedSetup.retList`'s `Model.full`, and the variable `t + 1404` the number of roots.
* `seedRank FR t a` ranks the forest with the routine `FR` of the contract `ForestRankSpec`
  (`records lem::forest`, variables `t + 1600, …, t + 1679`, scratch arrays
  `1200, …, 1259`), counts the ranks of the roots, and writes the table of the names into the
  array `1013` and the number of seeds into `t + 1400` (`seedRank_wp`).

`ForestRankSpec FR` is the contract of the ranking of a rooted forest of the kernel branch
(`forestRank_wp`): the array `RK` receives the level ranks in at most `4000 (N + 1)` operations.
-/

namespace GraphLinear.KernelMachine.SeedPhases

open Finset Decomp HEGraph Kernel SeedForest SeedKernel SeedBuild SeedNameMath SeedPasses
  SeedSetup Routines Structured Machine

variable {w : ℕ}

/-- **The contract of the ranking of a rooted forest**: started with `N` in the variable `nv`,
the tables of the parents (plus one) and of the marks of an acyclic forest in `PAR` and `MK` and
an array `RK` of `N` cells, the routine `FR t a nv PAR MK RK` writes the level ranks into `RK`
in at most `4000 (N + 1)` operations, with the variables `t, …, t + 79` and the scratch arrays
`a, …, a + 59`. -/
def ForestRankSpec (FR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ {w t a nv PAR MK RK N : ℕ} {par mark : ℕ → ℕ} {σ : HState},
    (forestOf N par mark).Acyclic → (∀ v < N, mark v ≤ N) → ¬ win t 0 80 nv →
    σ.var nv = N → σ.arr PAR = tab N par → σ.arr MK = tab N mark → (σ.arr RK).length = N →
    (∀ B ∈ [PAR, MK, RK], ¬ (a ≤ B ∧ B < a + 60)) → (RK ≠ PAR ∧ RK ≠ MK) →
    (∀ i < 60, a + i ∉ σ.live) → σ.used + 256 * (N + 1) < 2 ^ w → 4096 * (N + 1) < 2 ^ w →
    WP w (FR t a nv PAR MK RK) (fun c σ' => c ≤ 4000 * (N + 1) ∧
      σ'.arr RK = tab N (ext0 (forestOf N par mark).levelRank) ∧
      Keeps (win t 0 80) (fun B => B = RK ∨ a ≤ B ∧ B < a + 60) σ σ' ∧
      σ'.live = σ.live ∧ σ'.used = σ.used) σ

/-! ### The build phase -/

/-- The build phase: the roots, their number in `t + 1404`, and the queue. -/
def seedBuild (t a : ℕ) : Stmt :=
  .seq (rootsP t a) <| .seq (.alu .add (t + 1404) (t + 1403) (t + 1402)) (bfsLoop t a)

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ} {ℓ : ℕ}

/-- **The build phase.** -/
theorem seedBuild_wp {t a : ℕ} {ρ : HState} (hG : Peel.IsRowsOf G R) (hF : FirstTest G ℓ)
    (hE : Env t a n (arcs G R).length (kmodel G R ℓ) (koff G R) ρ) (hN : Nodes a n [] ρ)
    (hcnt : ρ.var (t + 1403) = 0) (hC : ρ.arr (a + 1011) = klist G (candidates G ℓ))
    (hFl : ρ.arr (a + 1012) = kflags G (retained G ℓ))
    (hNc : ρ.var (t + 1220) = (klist G (candidates G ℓ)).length)
    (hw : 2 * (n + (arcs G R).length + 1) < 2 ^ w) (hrw : seedRadius ℓ < 2 ^ w) :
    WP w (seedBuild t a) (fun c ρ' => c ≤ 40 * (n + 1) ∧
      Nodes a n ((kmodel G R ℓ).full ((retList G ℓ).map (vnum G))) ρ' ∧
      ρ'.var (t + 1404) = (retList G ℓ).length ∧
      Keeps (fun x => t + 1403 ≤ x ∧ x < t + 1442) (ba a) ρ ρ' ∧ ρ'.live = ρ.live ∧
      ρ'.used = ρ.used) ρ := by
  have hroots := roots_klist (G := G) (ℓ := ℓ)
  have hsz2 := length_full_mul_le_of_firstTest hG hF (R := R)
  set xs := (retList G ℓ).map (vnum G) with hxs
  have hcl : ∀ x ∈ klist G (candidates G ℓ), x < n := by
    intro x hx
    simp only [klist, List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.1.2
  have hcln : (klist G (candidates G ℓ)).length ≤ n := by
    rw [klist, List.length_map, Finset.length_sort]
    exact (card_le_univ _).trans ((Fintype.card_subtype_le _).trans (by simp))
  have hfl : (kflags G (retained G ℓ)).length = n := by simp [kflags, ktab]
  have hsz : ((kmodel G R ℓ).full xs).length ≤ n :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans hsz2
  have hxsl : xs.length ≤ n := by
    have := hsz
    rw [(kmodel G R ℓ).full_eq, List.length_append, List.length_map] at this
    omega
  have hxn : ∀ x ∈ xs, x < n := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact y.1.2
  have hVb : ∀ x, bv t 1410 x → t + 1403 ≤ x := fun x h => by
    simp only [bv] at h; omega
  have hWb : ∀ B, ba a B → a + 1100 ≤ B := fun B h => h.1
  rw [seedBuild, wp_seq]
  refine ((rootsP_wp hE hN hcnt hC hFl hNc hcl hcln hfl (by rw [hroots]; exact hxsl)
    hw).frame'.used_frame (fun A _ => by
      simp [rootsP, forLoop, rootBody, appendNode, Stmt.Pushes])).mono
    fun c₁ ρ₁ ⟨⟨⟨hc₁, hN₁, hcnt₁, hK₁⟩, hf₁⟩, hu₁⟩ => ?_
  rw [hroots] at hN₁ hcnt₁
  have hE₁ := hE.keeps hK₁ hVb hWb
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, hcnt₁, hE₁.var_zero]
  refine ⟨by omega, ?_⟩
  refine ((bfsLoop_wp (fits_kmodel hG ℓ) (length_out_le hG ℓ) (hE₁.setVar (by omega) _)
    (hN₁.setVar _ _) (by simp [hcnt₁]) hsz (vx_lt hG hxn) hw hrw).frame'.used_frame
      (fun A _ => by
        simp [bfsLoop, SeedBuild.round, expand, forLoop, arcBody, appendNode, Stmt.Pushes])).mono
    fun c₂ ρ₃ ⟨⟨⟨hc₂, hN₃, hcnt₃, hK₃⟩, hf₃⟩, hu₃⟩ => ?_
  have hΔ : ((kmodel G R ℓ).full xs).length * (17 + 23 * kernelMaxDegree G) ≤ 23 * n :=
    calc ((kmodel G R ℓ).full xs).length * (17 + 23 * kernelMaxDegree G)
        ≤ ((kmodel G R ℓ).full xs).length * (23 * (1 + kernelMaxDegree G)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 23 * (((kmodel G R ℓ).full xs).length * (1 + kernelMaxDegree G)) := by ring
      _ ≤ 23 * n := Nat.mul_le_mul_left _ hsz2
  refine ⟨by omega, hN₃, ?_, ?_, ?_, ?_⟩
  · rw [hK₃.var _ fun h => by simp only [bv] at h; omega]
    simp [hxs]
  · exact (hK₁.mono (fun x h => by simp only [bv] at h; omega) fun B h => h).trans
      (((Keeps.refl ρ₁).setVar (V := fun x => t + 1403 ≤ x ∧ x < t + 1442) (A := ba a)
        (by omega) _).trans (hK₃.mono (fun x h => by simp only [bv] at h; omega) fun B h => h))
  · rw [hf₃.live]; simp [hf₁.live]
  · rw [hu₃]; simp [hu₁]

/-! ### The ranking phase -/

/-- The ranking phase: rank the forest, count the ranks of the roots, the prefix counts and the
names. -/
def seedRank (FR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) (t a : ℕ) : Stmt :=
  .seq (FR (t + 1600) (a + 1200) t (a + 1100) (a + 1101) (a + 1105)) <|
    .seq (countPass t a) <| .seq (prefixPass t a) (namePass t a)

/-- The variables written by the ranking phase. -/
def rankV (t x : ℕ) : Prop :=
  x = t + 1400 ∨ t + 1450 ≤ x ∧ x < t + 1477 ∨ t + 1600 ≤ x ∧ x < t + 1680

/-- The arrays written by the ranking phase. -/
def rankW (a B : ℕ) : Prop :=
  B = a + 1013 ∨ a + 1105 ≤ B ∧ B < a + 1108 ∨ a + 1200 ≤ B ∧ B < a + 1260

theorem mark_le_one (xs : List ℕ) (c : ℕ) :
    (((kmodel G R ℓ).full xs).getD c z).mark ≤ 1 := by
  rcases Nat.lt_or_ge c ((kmodel G R ℓ).full xs).length with hc | hc
  · rw [((kmodel G R ℓ).mem_full xs ((kmodel G R ℓ).getD_mem_full xs hc)).2]
    simp only [kmodel]
    split_ifs <;> omega
  · have : ((kmodel G R ℓ).full xs).getD c z = z := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hc]
    rw [this]
    simp [z]

/-- **The ranking phase.** -/
theorem seedRank_wp {FR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt} (hFR : ForestRankSpec FR) {t a : ℕ}
    {ρ : HState} (hG : Peel.IsRowsOf G R) (hF : FirstTest G ℓ)
    (hN : Nodes a n ((kmodel G R ℓ).full ((retList G ℓ).map (vnum G))) ρ)
    (hn : ρ.var t = n) (h1 : ρ.var (t + 4) = 1) (hm : ρ.var (t + 1404) = (retList G ℓ).length)
    (hRK : ρ.arr (a + 1105) = tab n fun _ => 0) (hC : ρ.arr (a + 1106) = tab n fun _ => 0)
    (hP : ρ.arr (a + 1107) = tab n fun _ => 0) (hO : ρ.arr (a + 1013) = tab n fun _ => 0)
    (hl : ∀ i < 60, a + 1200 + i ∉ ρ.live) (hcap : ρ.used + 256 * (n + 1) < 2 ^ w)
    (hw : 4096 * (n + 1) < 2 ^ w) :
    WP w (seedRank FR t a) (fun c ρ' => c ≤ 4000 * (n + 1) + 26 * n + 11 ∧
      ρ'.arr (a + 1013) = ktab G (fun x => bit (x ∈ seeds G ℓ) * (seedName G ℓ x + 1)) ∧
      ρ'.var (t + 1400) = #(seeds G ℓ) ∧ (ρ'.arr (a + 1105)).length = n ∧
      (ρ'.arr (a + 1106)).length = n ∧ (ρ'.arr (a + 1107)).length = n ∧
      Keeps (rankV t) (rankW a) ρ ρ' ∧ ρ'.live = ρ.live ∧ ρ'.used = ρ.used) ρ := by
  have hS := setup hG hF (R := R)
  set L := retList G ℓ with hLdef
  set xs := L.map (vnum G) with hxs
  have hLn := hS.length_le
  have hxsl : xs.length = L.length := List.length_map _
  have hnd : xs.Nodup := hS.nodup.map fun x y e => (vnum_inj).1 e
  have hxn : ∀ x ∈ xs, x < n := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact y.1.2
  have hrk : ∀ i < L.length, rkL G R ℓ L i < n := fun i hi => Setup.rk_lt (by omega)
  rw [seedRank, wp_seq]
  refine (hFR (w := w) (t := t + 1600) (a := a + 1200) (nv := t) (PAR := a + 1100)
    (MK := a + 1101) (RK := a + 1105) (σ := ρ) (N := n)
    (par := fun c => (((kmodel G R ℓ).full xs).getD c z).par)
    (mark := fun c => (((kmodel G R ℓ).full xs).getD c z).mark) Model.forest_acyclic
    (fun v hv => (mark_le_one xs v).trans (by omega)) (by simp only [win]; omega) hn hN.par
    hN.mark (by rw [hRK, length_tab]) (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB; omega)
    ⟨by omega, by omega⟩ hl hcap hw).mono
    fun c₁ ρ₁ ⟨hc₁, hRK₁, hK₁, hl₁, hu₁⟩ => ?_
  have hRK₁' : ρ₁.arr (a + 1105) = tab n (rkL G R ℓ L) := hRK₁
  have hv₁ : ∀ x, x < t + 1600 → ρ₁.var x = ρ.var x := fun x hx =>
    hK₁.var x fun h => by simp only [win] at h; omega
  have ha₁ : ∀ i, i < 1105 ∨ 1105 < i ∧ i < 1200 → ρ₁.arr (a + i) = ρ.arr (a + i) :=
    fun i hi => hK₁.arr _ fun h => by omega
  rw [wp_seq]
  refine ((countPass_wp hRK₁' ((ha₁ 1106 (by omega)).trans hC)
    (by rw [hv₁ (t + 1404) (by simp), hm]) (by rw [hv₁ (t + 4) (by simp), h1]) hLn hrk
    (by omega))).mono
    fun c₂ ρ₂ ⟨hc₂, hC₂, hK₂, hl₂, hu₂⟩ => ?_
  have hv₂ : ∀ x, x < t + 1450 ∨ t + 1454 ≤ x → ρ₂.var x = ρ₁.var x := fun x hx =>
    hK₂.var x fun h => by simp only [win] at h; omega
  rw [wp_seq]
  refine ((prefixPass_wp hC₂ (by rw [hK₂.arr (a + 1107) (by omega), ha₁ 1107 (by omega), hP])
    (by rw [hv₂ t (by omega), hv₁ t (by omega), hn])
    (by rw [hv₂ (t + 4) (by omega), hv₁ (t + 4) (by omega), h1]) (by omega))).mono
    fun c₃ ρ₃ ⟨hc₃, hP₃, hK₃, hl₃, hu₃⟩ => ?_
  have hv₃ : ∀ x, x < t + 1460 ∨ t + 1465 ≤ x → ρ₃.var x = ρ₂.var x := fun x hx =>
    hK₃.var x fun h => by simp only [win] at h; omega
  have hVx : ∀ i (h : i < xs.length), (ρ₃.arr (a + 1103))[i]?.getD 0 = xs[i] := by
    intro i hi
    rw [hK₃.arr _ (by simp), hK₂.arr _ (by simp), ha₁ 1103 (by simp), hN.vx, nodeTab,
      getD_tab _ (by omega), (kmodel G R ℓ).full_eq, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa using hi), List.getElem?_map,
      List.getElem?_eq_getElem hi]
    rfl
  have hVl : n ≤ (ρ₃.arr (a + 1103)).length := by
    rw [hK₃.arr _ (by simp), hK₂.arr _ (by simp), ha₁ 1103 (by simp), hN.vx, nodeTab, length_tab]
  have hO₃ : ρ₃.arr (a + 1013) = tab n fun _ => 0 := by
    rw [hK₃.arr _ (by simp), hK₂.arr _ (by simp), ha₁ 1013 (by simp), hO]
  have hm₃ : ρ₃.var (t + 1404) = xs.length := by
    rw [hv₃ _ (by simp), hv₂ _ (by simp), hv₁ _ (by simp), hm, hxsl]
  have h1₃ : ρ₃.var (t + 4) = 1 := by
    rw [hv₃ _ (by simp), hv₂ _ (by simp), hv₁ _ (by simp), h1]
  have hRK₃ : ρ₃.arr (a + 1105) = tab n (rkL G R ℓ L) := by
    rw [hK₃.arr _ (by simp), hK₂.arr _ (by simp), hRK₁']
  have hC₃ : ρ₃.arr (a + 1106) = tab n (cnt (rkL G R ℓ L) L.length) := by
    rw [hK₃.arr _ (by simp), hC₂]
  refine (namePass_wp hRK₃ hC₃ hP₃ hVx hVl hO₃ hm₃ h1₃ hnd hxn (by rw [hxsl]; exact hLn)
    (fun i hi => hrk i (by rw [← hxsl]; exact hi)) (by omega)).mono
    fun c₄ ρ₄ ⟨hc₄, hO₄, hS₄, hK₄, hl₄, hu₄⟩ => ?_
  have hc₄' : c₄ ≤ 12 * n + 4 := by rw [hxsl] at hc₄; omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hO₄, hxsl]
    exact hS.out_eq
  · rw [hS₄, nseed, hxsl]
    exact hS.card_seeds
  · rw [hK₄.arr _ (by simp), hRK₃, length_tab]
  · rw [hK₄.arr _ (by simp), hC₃, length_tab]
  · rw [hK₄.arr _ (by simp), hP₃, length_tab]
  · refine (((hK₁.mono (fun x h => ?_) fun B h => ?_).trans
      (hK₂.mono (fun x h => ?_) fun B h => ?_)).trans
      (hK₃.mono (fun x h => ?_) fun B h => ?_)).trans
      (hK₄.mono (fun x h => ?_) fun B h => ?_)
    all_goals simp only [win, rankV, rankW] at h ⊢
    all_goals omega
  · rw [hl₄, hl₃, hl₂, hl₁]
  · rw [hu₄, hu₃, hu₂, hu₁]

end GraphLinear.KernelMachine.SeedPhases
