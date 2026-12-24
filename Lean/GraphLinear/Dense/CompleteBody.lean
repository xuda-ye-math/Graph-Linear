import GraphLinear.Dense.CompleteFacts

/-!
# One component of the completion

`compBody_wp`: from the state after `j` components (`LoopInv j`), the body `compBody` handles
the component `j`: its local index, the vertex colours and the table of its local instance, one
call of the local canonization routine, the labels of its vertices and its record; it reaches
`LoopInv (j + 1)` and keeps the loop variable `v + 23`, in at most
`Fl k + 15 k² + 53 k + 37 + 10 ∑_{x ∈ T} deg x` operations.
-/

namespace GraphLinear.Dense.Complete

open Finset Input Residual Routines Routines.Tape Structured Structured.Incidence Pilot
open scoped Classical

variable {w : ℕ}

/-- The cost of the body for the component `j`. -/
noncomputable def bodyCost {n : ℕ} (Fl : ℕ → ℕ) (es : List (Fin n × Fin n))
    (Ts : List (List (Fin n))) (j : ℕ) : ℕ :=
  Fl (Ts.getD j []).length + 15 * ((Ts.getD j []).length * (Ts.getD j []).length) +
    53 * (Ts.getD j []).length + 37 + 10 * (((valsOf Ts).getD j []).map (deg (half (vals es)))).sum

theorem alloc_arr_ne {σ : HState} {A B e : ℕ} (h : A ≠ B) : (σ.alloc B e).arr A = σ.arr A := by
  simp [h]

theorem free_arr_ne {σ : HState} {A B : ℕ} (h : A ≠ B) : (σ.free B).arr A = σ.arr A := by
  simp [h]

/-- The incidence lists of an edge list have `2 m` entries. -/
theorem off_half_vals {n : ℕ} (es : List (Fin n × Fin n)) :
    off (half (vals es)) n = 2 * es.length := by
  have hv : ∀ e ∈ vals es, e.1 < n ∧ e.2 < n := by
    intro e he
    simp only [vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  rw [off_eq_length (fst_mem_half hv), length_half]
  simp [vals]

/-- The global colours are below `n`. -/
theorem sigRank_lt {n : ℕ} (X : Graph n) (I : Input n) {x : Fin n} (hx : x ∈ rest I) :
    sigRank X I x < n := by
  calc sigRank X I x < #((rest I).image (sig X I)) :=
        Rank.rankIn_lt_card (mem_image_of_mem _ hx)
    _ ≤ #(rest I) := card_image_le
    _ ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- The table that `adjLoop` fills is the table of the pair colours of the local instance. -/
theorem adjCell_eq_pcN {n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (I : Input n) (T : List (Fin n)) {c : ℕ} (hc : c < T.length * T.length) :
    adjCell (T.map (·.val)) (row (half (vals es))) c =
      Relations.pcN (instOf X I T) (c / T.length) (c % T.length) := by
  have hk : 0 < T.length := by
    rcases Nat.eq_zero_or_pos T.length with h | h
    · rw [h] at hc; omega
    · exact h
  have h1 : c / T.length < T.length := Nat.div_lt_of_lt_mul hc
  have h2 : c % T.length < T.length := Nat.mod_lt _ hk
  rw [pcN_instOf X I T h1 h2, adjCell, List.length_map,
    List.getD_eq_getElem _ _ (by simpa using h1), List.getD_eq_getElem _ _ (by simpa using h2),
    List.getElem_map, List.getElem_map]
  congr 1
  rw [mem_row_half_iff_adj hes]
  exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩

/-- The entries of the array of the offsets of a family of lists are at most its total length. -/
theorem offs_le_length (ls : List (List ℕ)) (i : ℕ) : offs ls i ≤ ls.flatten.length := by
  rw [offs, List.length_flatten]
  exact (List.take_sublist i (ls.map List.length)).sum_le_sum fun _ _ => Nat.zero_le _

theorem compBody_wp {M t a v d n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} {I : Input n}
    {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ} {loc : ℕ → ℕ → Stmt}
    {Ts : List (List (Fin n))} {σ₀ ρ : HState} {j : ℕ}
    (hL : LocalSpec w n C Fl M loc) (hes : IsEdgeList X es) (hTs : Listing X I Ts)
    (hc : Ctx w M t a v d n X es I Ts σ₀) (hj : j < Ts.length)
    (hP : LoopInv v d n X I C Ts (3 * n + 2 * es.length) σ₀ ρ j) (hjv : ρ.var (v + 23) = j) :
    WP w (compBody loc t a v d) (fun c ρ' => c ≤ bodyCost Fl es Ts j ∧
      LoopInv v d n X I C Ts (3 * n + 2 * es.length) σ₀ ρ' (j + 1) ∧ ρ'.var (v + 23) = j) ρ := by
  obtain ⟨hs1, hs2⟩ := hc.sep
  set B := 3 * n + 2 * es.length with hBdef
  set T := Ts.getD j [] with hTdef
  set k := T.length with hkdef
  set o := offs (valsOf Ts) j with hodef
  have hTmem : T ∈ Ts := Listing.getD_mem hj
  have hTnd : T.Nodup := hTs.nodup _ hTmem
  have hkn : k ≤ n := by simpa using hTnd.length_le_card
  have hvj : (valsOf Ts).getD j [] = T.map (·.val) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      ← List.getD_eq_getElem _ [] hj]
  have hok : offs (valsOf Ts) (j + 1) = o + k := by
    rw [offs_succ (by simpa using hj), len, hvj, List.length_map]
  have hokn : o + k ≤ n := by
    have := offs_le_length (valsOf Ts) (j + 1)
    rw [hok, ← List.map_flatten, List.length_map] at this
    exact this.trans hTs.flatten_le
  have hW : 100 * (n + es.length + 1) + n * n < 2 ^ w := by have := hc.cap; omega
  have hm := Parse.IsEdgeList.two_mul_length_add_le hes
  have hkk : k * k ≤ n * n := Nat.mul_le_mul hkn hkn
  have hnn : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by ring
  have hv : ∀ x, ¬ win v 22 200 x → ρ.var x = σ₀.var x := hP.keeps.var
  have ha : ∀ A, ¬ LoopArrs d A → ρ.arr A = σ₀.arr A := hP.keeps.arr
  have hR : HasRows t a n (vals es) ρ :=
    hc.rows.congr (hv _ (by simp only [win]; omega)) (hv _ (by simp only [win]; omega))
      (hv _ (by simp only [win]; omega)) (ha _ (by simp only [LoopArrs]; omega))
      (ha _ (by simp only [LoopArrs]; omega)) (ha _ (by simp only [LoopArrs]; omega))
  have h1 : ρ.var (t + 4) = 1 := hR.var_one
  have h12 : ρ.arr (d + 12) = σ₀.arr (d + 12) := ha _ (by simp only [LoopArrs]; omega)
  have h13 : ρ.arr (d + 13) = σ₀.arr (d + 13) := ha _ (by simp only [LoopArrs]; omega)
  have h10 : ρ.arr (d + 10) = σ₀.arr (d + 10) := ha _ (by simp only [LoopArrs]; omega)
  have h4 : ρ.arr (d + 4) = σ₀.arr (d + 4) := ha _ (by simp only [LoopArrs]; omega)
  have hoc0 := hc.oc j hj.le
  have hoc1 := hc.oc (j + 1) hj
  rw [← h13, ← hodef] at hoc0
  rw [← h13, hok] at hoc1
  have hF : ∀ i (hi : i < k), (ρ.arr (d + 12))[o + i]? = some (T[i] : ℕ) := by
    intro i hi
    rw [h12]
    exact hc.fa j hj i hi
  obtain ⟨L, hlive0, hL0⟩ := hc.live
  have hcap := hc.cap
  have hu0 := hP.used
  have hl0 := hP.live
  rw [compBody, wp_seq]
  wp_simp [compHead, hjv, getD_of_getElem? hoc0, h1, getD_of_getElem? hoc1,
    show t ≠ v + 23 by omega, show t ≠ v + 24 by omega, show t ≠ v + 25 by omega,
    show t ≠ v + 115 by omega, Nat.add_sub_cancel_left]
  have hjn : Ts.length ≤ n := hTs.length_le
  refine ⟨lt_of_getElem? hoc0, by omega, lt_of_getElem? hoc1, by omega, by omega, ?_⟩
  refine (idxLoop_wp (T := T) (o := o) (d := d) hTnd hs1 (by simp) (by simp [hkdef])
    (by simp [h1, show t ≠ v + 23 by omega, show t ≠ v + 24 by omega,
      show t ≠ v + 25 by omega, show t ≠ v + 115 by omega])
    (fun i hi => by simp; exact hF i hi) (by simp; exact hP.locLen) (by omega)).mono
    fun c₁ σ₁ ⟨⟨hc₁, hLOC, hLOClen⟩, hK₁, hl₁, hu₁⟩ => ?_
  simp only [HState.setVar_live, HState.used_setVar] at hl₁ hu₁
  have hl60 : ∀ i, 22 ≤ i → i < 100 → d + i ∉ σ₁.live := by
    intro i h₁ h₂
    rw [hl₁, hl0, hlive0]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, hL0 i (by omega) h₂⟩
  have hk₁ : σ₁.var (v + 119) = k := by
    rw [hK₁.var _ (by simp only [win]; omega)]; simp
  refine ⟨hl60 60 (by omega) (by omega), by rw [hu₁, hu0, hk₁]; omega, ?_⟩
  rw [hk₁]
  -- the scalar facts after the head
  have hv₁ : ∀ x, ¬ win v 30 34 x → x ≠ v + 27 → x ≠ v + 28 → x ≠ v + 29 → x ≠ v + 119 →
      σ₁.var x = ρ.var x := by
    intro x hx h27 h28 h29 h119
    rw [hK₁.var x hx]
    simp [h27, h28, h29, h119]
  have ha₁ : ∀ A, A ≠ d + 11 → σ₁.arr A = ρ.arr A := fun A hA => by
    rw [hK₁.arr A hA]; simp
  have h27₁ : σ₁.var (v + 27) = o := by rw [hK₁.var _ (by simp only [win]; omega)]; simp
  have h1₁ : σ₁.var (t + 4) = 1 := by
    rw [hv₁ _ (by simp only [win]; omega) (by omega) (by omega) (by omega) (by omega), h1]
  set Y := instOf X I T with hY
  have hS : ∀ i (hi : i < k), ((σ₁.alloc (d + 60) k).arr (d + 10))[(T[i] : ℕ)]? =
      some (Relations.vcN Y i) := by
    intro i hi
    rw [alloc_arr_ne (show d + 10 ≠ d + 60 by omega), ha₁ _ (by omega), h10, vcN_instOf X I T hi]
    exact hc.sr _ (hTs.mem_rest hTmem (List.getElem_mem hi))
  refine (vcLoop_wp (T := T) (o := o) (d := d) (g := Relations.vcN Y) hs1 (by simp [h27₁])
    (by simp [hk₁, hkdef]) (by simp [h1₁])
    (fun i hi => by
      rw [alloc_arr_ne (show d + 12 ≠ d + 60 by omega), ha₁ _ (by omega)]
      exact hF i hi)
    hS (by simp [replicate_eq_tab]; rfl) (by omega)).mono
    fun c₂ σ₂ ⟨⟨hc₂, hE₂⟩, hK₂, hl₂, hu₂⟩ => ?_
  have hlα : (σ₁.alloc (d + 60) k).live = (d + 60) :: σ₁.live := rfl
  have huα : (σ₁.alloc (d + 60) k).used = σ₁.used + k :=
    HState.used_alloc _ (hl60 60 (by omega) (by omega)) _
  have hv₂ : ∀ x, ¬ win v 30 35 x → σ₂.var x = σ₁.var x := fun x hx => by
    rw [hK₂.var x hx]; rfl
  have ha₂ : ∀ A, A ≠ d + 60 → σ₂.arr A = σ₁.arr A := fun A hA => by
    rw [hK₂.arr A hA, alloc_arr_ne hA]
  have h29₂ : σ₂.var (v + 29) = k * k := by
    rw [hv₂ _ (by simp only [win]; omega), hK₁.var _ (by simp only [win]; omega)]; simp
  refine ⟨by rw [hl₂, hlα]; simp only [List.mem_cons, not_or]; exact ⟨by omega,
    hl60 61 (by omega) (by omega)⟩, by rw [hu₂, huα, hu₁, hu0, h29₂]; omega, ?_⟩
  rw [h29₂]
  -- the table of the pair colours
  set H := half (vals es) with hH
  set Tv := T.map (·.val) with hTv
  have hTvl : Tv.length = k := List.length_map _
  have hTvnd : Tv.Nodup := hTnd.map Fin.val_injective
  have hrowlt : ∀ (y : Fin n) z, z ∈ row H y → z < n := fun y z hz =>
    ((mem_row_half_iff_adj hes y z).1 hz).1
  have hmemTv : ∀ x ∈ Tv, ∃ y ∈ T, (y : ℕ) = x := fun x hx => List.mem_map.1 hx
  have hv₂' : ∀ x, ¬ win v 30 35 x → ¬ win v 30 34 x → x ≠ v + 27 → x ≠ v + 28 →
      x ≠ v + 29 → x ≠ v + 119 → σ₂.var x = ρ.var x := fun x h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [hv₂ x h₁, hv₁ x h₂ h₃ h₄ h₅ h₆]
  have ha₂' : ∀ A, A ≠ d + 61 → A ≠ d + 60 → A ≠ d + 11 →
      (σ₂.alloc (d + 61) (k * k)).arr A = ρ.arr A := fun A h₁ h₂ h₃ => by
    rw [alloc_arr_ne h₁, ha₂ A h₂, ha₁ A h₃]
  have hoffa : ∀ x < n + 1, (ρ.arr (a + 3))[x]? = some (off H x) := fun x hx => by
    rw [hR.offs]; exact getElem?_tab _ hx
  set mkF : ℕ → ℕ := fun z => if h : z < n then (if (⟨z, h⟩ : Fin n) ∈ rest I then 1 else 0)
    else 0 with hmkF
  have hMK : ∀ z < n, (ρ.arr (d + 4))[z]? = some (mkF z) := fun z hz => by
    rw [h4, hc.marks]
    simp [hmkF, hz]
  refine (adjLoop_wp (T := Tv) (R := row H) (st := off H) (mk := mkF) (o := o) hTvnd hs1 hs2
    (by rw [HState.alloc_var, hv₂ _ (by simp only [win]; omega), h27₁])
    (by rw [HState.alloc_var, hv₂ _ (by simp only [win]; omega), hk₁, hTvl])
    (by rw [HState.alloc_var, hv₂ _ (by simp only [win]; omega), h1₁])
    (fun i hi => by
      rw [ha₂' _ (by omega) (by omega) (by omega), hF i (by omega), List.getElem_map])
    (fun x hx => by
      obtain ⟨y, -, rfl⟩ := hmemTv x hx
      rw [ha₂' _ (by omega) (by omega) (by omega), hoffa _ (by omega),
        hoffa _ (by omega), off_succ]
      exact ⟨rfl, rfl⟩)
    (fun x hx r hr => by
      obtain ⟨y, -, rfl⟩ := hmemTv x hx
      rw [ha₂' _ (by omega) (by omega) (by omega), hR.placed.2.2 _ y.isLt r hr,
        List.getElem?_eq_getElem hr])
    (fun x hx z hz => by
      obtain ⟨y, -, rfl⟩ := hmemTv x hx
      rw [ha₂' _ (by omega) (by omega) (by omega)]
      exact hMK z (hrowlt y z hz))
    (fun x hx z hz => by
      obtain ⟨y, hy, rfl⟩ := hmemTv x hx
      have hzn := hrowlt y z hz
      constructor
      · intro hm
        have hzr : (⟨z, hzn⟩ : Fin n) ∈ rest I := by
          by_contra hn
          simp [hmkF, hzn, hn] at hm
        obtain ⟨hzn', hadj⟩ := (mem_row_half_iff_adj hes y z).1 hz
        exact List.mem_map.2 ⟨_, hTs.mem_of_adj hTmem hy hzr hadj, rfl⟩
      · intro hzT
        obtain ⟨u, hu, rfl⟩ := hmemTv _ hzT
        simp [hmkF, hTs.mem_rest hTmem hu])
    (fun l hl => by
      rw [alloc_arr_ne (by omega), ha₂ _ (by omega), List.getElem_map]
      exact hLOC l (by omega))
    (by rw [hTvl]; simp [replicate_eq_tab]) (by omega)
    (fun x hx => by
      obtain ⟨y, -, rfl⟩ := hmemTv x hx
      have h1' := off_mono H (show (y : ℕ) + 1 ≤ n from y.isLt)
      rw [off_succ, off_half_vals] at h1'
      exact ⟨by omega, by rw [deg] at h1'; omega⟩)
    (by rw [hTvl]; omega)).mono
    fun c₃ σ₃ ⟨⟨hc₃, hE₃⟩, hK₃, hl₃, hu₃⟩ => ?_
  rw [hTvl] at hE₃ hc₃
  have hE₃' : σ₃.arr (d + 61) = tab (k * k) fun c => Relations.pcN Y (c / k) (c % k) := by
    rw [hE₃]
    exact tab_congr fun c hc => adjCell_eq_pcN hes I T hc
  have hl₃' : σ₃.live = (d + 61) :: (d + 60) :: σ₁.live := by
    rw [hl₃, HState.alloc_live, hl₂]; rfl
  have hl61 : d + 61 ∉ σ₂.live := by
    rw [hl₂, hlα]; simp only [List.mem_cons, not_or]
    exact ⟨by omega, hl60 61 (by omega) (by omega)⟩
  have hu₃' : σ₃.used = σ₁.used + k + k * k := by
    rw [hu₃, HState.used_alloc _ hl61, hu₂, huα]
  have h119₃ : σ₃.var (v + 119) = k := by
    rw [hK₃.var _ (by simp only [win]; omega), HState.alloc_var,
      hv₂ _ (by simp only [win]; omega), hk₁]
  have hv₃ : ∀ x, ¬ win v 30 41 x → σ₃.var x = σ₂.var x := fun x hx => by
    rw [hK₃.var x hx]; rfl
  have ha₃ : ∀ A, A ≠ d + 61 → σ₃.arr A = σ₂.arr A := fun A hA => by
    rw [hK₃.arr A hA, alloc_arr_ne hA]
  have hl62 : d + 62 ∉ σ₃.live := by
    rw [hl₃']; simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, hl60 62 (by omega) (by omega)⟩
  refine ⟨hl62, by rw [hu₃', hu₁, hu0, h119₃]; omega, ?_⟩
  rw [h119₃]
  -- the local call
  have hdead₃ : ∀ i, 22 ≤ i → i < 100 → i ≠ 60 → i ≠ 61 → σ₃.arr (d + i) = [] := by
    intro i h₁ h₂ h₃ h₄
    rw [ha₃ _ (by omega), ha₂ _ (by omega), ha₁ _ (by omega)]
    exact hP.dead i h₁ h₂
  have htape₃ : σ₃.tape = fun _ => false := by
    rw [hK₃.tape, HState.alloc_tape, hK₂.tape, HState.alloc_tape, hK₁.tape]
    simp only [HState.setVar_tape]
    rw [hP.keeps.tape]; exact hc.tape
  have hhead₃ : σ₃.head = 0 := by
    rw [hK₃.head, HState.alloc_head, hK₂.head, HState.alloc_head, hK₁.head]
    simp only [HState.setVar_head]
    rw [hP.keeps.head]; exact hc.head
  have hcall := (hL (v + 119) (d + 60) k Y (σ₃.alloc (d + 62) k) hkn
    (fun i => by
      show sigRank X I (enumOf T i) < n
      exact sigRank_lt X I (hTs.mem_rest hTmem (List.getElem_mem _)))
    (fun i j => by simp only [hY, instOf, localInstance]; split_ifs <;> omega)
    (by rw [HState.alloc_var, h119₃])
    (by rw [alloc_arr_ne (by omega), ha₃ _ (by omega), hE₂])
    (by rw [alloc_arr_ne (by omega), hE₃'])
    (by simp)
    (fun i h₁ h₂ => ⟨by
      simp only [HState.alloc_live, hl₃', List.mem_cons, not_or]
      have := hl60 (60 + i) (by omega) (by omega)
      rw [← Nat.add_assoc] at this
      exact ⟨by omega, by omega, by omega, this⟩,
      by rw [alloc_arr_ne (by omega), show d + 60 + i = d + (60 + i) by omega]
         exact hdead₃ _ (by omega) (by omega) (by omega) (by omega)⟩)
    (by rw [HState.alloc_tape, htape₃]) (by rw [HState.alloc_head, hhead₃])
    (by rw [HState.used_alloc _ hl62, hu₃', hu₁, hu0]; omega)).dead_nil
  refine hcall.mono fun c₄ σ₄ ⟨⟨hc₄, hE₄, hi₄, hX₄⟩, hD₄⟩ => ?_
  have hv₄ : ∀ x, ¬ win (v + 119) 1 80 x → σ₄.var x = σ₃.var x := fun x hx => by
    rw [hX₄.var x hx]; rfl
  have ha₄ : ∀ A, A < d + 62 ∨ d + 100 ≤ A → σ₄.arr A = σ₃.arr A := fun A hA => by
    rw [hX₄.arr A (by omega), alloc_arr_ne (by omega)]
  have hl₄ : σ₄.live = (d + 62) :: σ₃.live := by rw [hX₄.live]; rfl
  have hu₄ : σ₄.used = σ₃.used + k := by
    rw [hX₄.used, HState.used_alloc _ hl62]; rfl
  have h119₄ : σ₄.var (v + 119) = k := by rw [hv₄ _ (by simp only [win]; omega), h119₃]
  have hl26 : d + 26 ∉ σ₄.live := by
    rw [hl₄, hl₃']; simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, hl60 26 (by omega) (by omega)⟩
  refine ⟨hl26, by rw [hu₄, hu₃', hu₁, hu0, h119₄]; omega, ?_⟩
  rw [h119₄]
  -- the scalars and arrays read by the last two loops
  have hσv : ∀ x, ¬ win (v + 119) 1 80 x → ¬ win v 30 41 x → ¬ win v 30 34 x →
      x ≠ v + 27 → x ≠ v + 28 → x ≠ v + 29 → x ≠ v + 119 → σ₄.var x = ρ.var x := by
    intro x h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [hv₄ x h₁, hv₃ x h₂, hv₂ x (by simp only [win] at h₂ ⊢; omega), hv₁ x h₃ h₄ h₅ h₆ h₇]
  have h27₄ : σ₄.var (v + 27) = o := by
    rw [hv₄ _ (by simp only [win]; omega), hv₃ _ (by simp only [win]; omega),
      hv₂ _ (by simp only [win]; omega), h27₁]
  have h1₄ : σ₄.var (t + 4) = 1 := by
    rw [hσv _ (by simp only [win]; omega) (by simp only [win]; omega)
      (by simp only [win]; omega) (by omega) (by omega) (by omega) (by omega), h1]
  have hσa : ∀ A, A < d + 60 ∨ d + 100 ≤ A → A ≠ d + 11 → σ₄.arr A = ρ.arr A := by
    intro A h₁ h₂
    rw [ha₄ A (by omega), ha₃ A (by omega), ha₂ A (by omega), ha₁ A h₂]
  set ρl := labOf X I C T with hρl
  refine (labLoop_wp (T := T) (o := o) (d := d) (ρ := ρl) hTnd hs1
    (by rw [HState.alloc_var, h27₄]) (by rw [HState.alloc_var, h119₄])
    (by rw [HState.alloc_var, h1₄])
    (fun i hi => by rw [alloc_arr_ne (by omega), hσa _ (by omega) (by omega)]; exact hF i hi)
    (by rw [alloc_arr_ne (by omega), hE₄, permWords_eq_tab]; rfl)
    (by simp [replicate_eq_tab]; rfl)
    (by rw [alloc_arr_ne (by omega), hσa _ (by omega) (by omega)]; exact hP.labLen)
    (by omega)).mono
    fun c₅ σ₅ ⟨⟨hc₅, hINV₅, hLAB₅, hLABo₅, hLABl₅⟩, hK₅, hl₅, hu₅⟩ => ?_
  have hv₅ : ∀ x, ¬ win v 30 35 x → σ₅.var x = σ₄.var x := fun x hx => by
    rw [hK₅.var x hx]; rfl
  have ha₅ : ∀ A, A ≠ d + 26 → A ≠ d + 5 → σ₅.arr A = σ₄.arr A := fun A h₁ h₂ => by
    rw [hK₅.arr A (by omega), alloc_arr_ne h₁]
  have hrecEq : recOf k (fun a => Relations.vcN Y (permTab ρl⁻¹ a))
      (fun a b => Relations.pcN Y (permTab ρl⁻¹ a) (permTab ρl⁻¹ b)) = recList X I C T := rfl
  have hB₁ : recLen X I C Ts (j + 1) ≤ B := recLen_le hTs hes (by omega)
  rw [recLen_succ] at hB₁
  refine (recWrite_wp (j := j) (k := k) (B := B) (W := recFlat X I C Ts j)
    (vc := Relations.vcN Y) (inv := permTab ρl⁻¹) (adj := Relations.pcN Y) hs1
    (by rw [hv₅ _ (by simp only [win]; omega), hσv _ (by simp only [win]; omega)
      (by simp only [win]; omega) (by simp only [win]; omega) (by omega) (by omega) (by omega)
      (by omega), hP.p, length_recFlat])
    (by rw [hv₅ _ (by simp only [win]; omega), hσv _ (by simp only [win]; omega)
      (by simp only [win]; omega) (by simp only [win]; omega) (by omega) (by omega) (by omega)
      (by omega), hjv])
    (by rw [hv₅ _ (by simp only [win]; omega), h119₄])
    (by rw [hv₅ _ (by simp only [win]; omega), h1₄])
    (by rw [ha₅ _ (by omega) (by omega), hσa _ (by omega) (by omega)]; exact hP.recs)
    (by rw [ha₅ _ (by omega) (by omega), ha₄ _ (by omega), ha₃ _ (by omega)]; exact hE₂)
    hINV₅
    (by rw [ha₅ _ (by omega) (by omega), ha₄ _ (by omega)]; exact hE₃')
    (by rw [ha₅ _ (by omega) (by omega), hσa _ (by omega) (by omega), hP.roff, length_tab]
        omega)
    (fun a ha => permTab_lt _ ha)
    (fun i j => by
      simp only [Relations.pcN]
      split_ifs
      · simp only [hY, instOf, localInstance]; split_ifs <;> omega
      · omega)
    (by rw [hrecEq, length_recFlat]; exact hB₁) (by omega)).mono
    fun c₆ σ₆ ⟨⟨hc₆, hREC₆, hROFF₆, hp₆⟩, hK₆, hl₆, hu₆⟩ => ?_
  rw [hrecEq] at hREC₆ hp₆
  have hdeg : (((valsOf Ts).getD j []).map (deg H)).sum =
      (Tv.map fun x => (row H x).length).sum := by rw [hvj]; rfl
  rw [hH] at hdeg
  have hcost : bodyCost Fl es Ts j = Fl k + 15 * (k * k) + 53 * k + 37 +
      10 * (Tv.map fun x => (row H x).length).sum := by
    simp only [bodyCost, ← hTdef, ← hkdef, hdeg, hH]
  rw [← hkdef] at hc₁ hc₂ hc₅
  refine ⟨by rw [hcost]; omega, ?_⟩
  set ρ' := (((σ₆.free (d + 26)).free (d + 62)).free (d + 61)).free (d + 60) with hρ'
  have hfa : ∀ A, A ≠ d + 26 → A ≠ d + 62 → A ≠ d + 61 → A ≠ d + 60 → ρ'.arr A = σ₆.arr A :=
    fun A h₁ h₂ h₃ h₄ => by simp [hρ', h₁, h₂, h₃, h₄]
  have hfv : ρ'.var = σ₆.var := rfl
  have hv₆ : ∀ x, x ≠ v + 22 → ¬ win v 38 49 x → σ₆.var x = σ₅.var x := fun x h₁ h₂ =>
    hK₆.var x (by rintro (h | h) <;> contradiction)
  have ha₆ : ∀ A, A ≠ d + 20 → A ≠ d + 21 → σ₆.arr A = σ₅.arr A := fun A h₁ h₂ =>
    hK₆.arr A (by rintro (h | h) <;> contradiction)
  -- the frame of the whole body
  have hKρ : Keeps (win v 22 200) (LoopArrs d) ρ ρ' := by
    refine ⟨fun x hx => ?_, fun A hA => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [win, not_and_or, not_le, not_lt] at hx
      rw [hfv, hv₆ x (by omega) (by simp only [win]; omega), hv₅ x (by simp only [win]; omega),
        hσv x (by simp only [win]; omega) (by simp only [win]; omega) (by simp only [win]; omega)
        (by omega) (by omega) (by omega) (by omega)]
    · simp only [LoopArrs, not_or, not_and_or, not_le, not_lt] at hA
      rw [hfa A (by omega) (by omega) (by omega) (by omega), ha₆ A (by omega) (by omega),
        ha₅ A (by omega) (by omega), hσa A (by omega) (by omega)]
    · simp only [hρ', HState.free_inp]
      rw [hK₆.inp, hK₅.inp, HState.alloc_inp, hi₄, HState.alloc_inp, hK₃.inp, HState.alloc_inp,
        hK₂.inp, HState.alloc_inp, hK₁.inp]
      simp
    · simp only [hρ', HState.free_out]
      rw [hK₆.out, hK₅.out, HState.alloc_out, hX₄.out, HState.alloc_out, hK₃.out,
        HState.alloc_out, hK₂.out, HState.alloc_out, hK₁.out]
      simp
    · simp only [hρ', HState.free_tape]
      rw [hK₆.tape, hK₅.tape, HState.alloc_tape, hX₄.tape, HState.alloc_tape, hK₃.tape,
        HState.alloc_tape, hK₂.tape, HState.alloc_tape, hK₁.tape]
      simp
    · simp only [hρ', HState.free_head]
      rw [hK₆.head, hK₅.head, HState.alloc_head, hX₄.head, HState.alloc_head, hK₃.head,
        HState.alloc_head, hK₂.head, HState.alloc_head, hK₁.head]
      simp
  have hlρ' : ρ'.live = ρ.live := by
    simp only [hρ', HState.free_live, hl₆, hl₅, HState.alloc_live, hl₄, hl₃', hl₁,
      List.tail_cons]
  have h21 : ρ'.arr (d + 21) = tab (Ts.length + 2)
      fun i => if i < j + 1 then recLen X I C Ts i else 0 := by
    rw [hfa _ (by omega) (by omega) (by omega) (by omega), hROFF₆, ha₅ _ (by omega) (by omega),
      hσa _ (by omega) (by omega), hP.roff, set_tab, length_recFlat]
    refine tab_congr fun i _ => ?_
    rw [Function.update_apply]
    by_cases h : i = j
    · subst h; simp
    · simp only [h, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  have h20 : ρ'.arr (d + 20) = padArr (recFlat X I C Ts (j + 1)) B := by
    rw [hfa _ (by omega) (by omega) (by omega) (by omega), hREC₆, recFlat_succ]
  have h5 : ρ'.arr (d + 5) = σ₅.arr (d + 5) := by
    rw [hfa _ (by omega) (by omega) (by omega) (by omega), ha₆ _ (by omega) (by omega)]
  have h11 : ρ'.arr (d + 11) = σ₁.arr (d + 11) := by
    rw [hfa _ (by omega) (by omega) (by omega) (by omega), ha₆ _ (by omega) (by omega),
      ha₅ _ (by omega) (by omega), ha₄ _ (by omega), ha₃ _ (by omega), ha₂ _ (by omega)]
  have hlenB : ∀ i ≤ Ts.length, (recFlat X I C Ts i).length ≤ B := fun i hi => by
    rw [length_recFlat]; exact recLen_le hTs hes hi
  refine ⟨⟨?_, h20, h21, ?_, by rw [h5]; exact hLABl₅, by rw [h11]; exact hLOClen,
    hP.keeps.trans hKρ, by rw [hlρ', hl0], ?_, ?_⟩, ?_⟩
  · rw [hfv, hp₆, length_recFlat, recLen_succ]
  · intro j' hj' i hi
    rw [h5]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | rfl
    · have hx : ∀ i' (hi' : i' < T.length), ((Ts.getD j' [])[i] : ℕ) ≠ T[i'] := by
        intro i' hi' he
        have := hTs.eq_of_mem (by omega) hj (List.getElem_mem hi)
          (by rw [Fin.ext he]; exact List.getElem_mem hi')
        omega
      rw [hLABo₅ _ hx, alloc_arr_ne (by omega), hσa _ (by omega) (by omega)]
      exact hP.lab j' hlt i hi
    · exact hLAB₅ i hi
  · rw [← hP.used]
    simp only [HState.used]
    rw [hlρ']
    refine usedOf_congr fun A hA => ?_
    rw [hl0, hlive0] at hA
    rcases List.mem_cons.1 hA with rfl | hA
    · rw [h21, hP.roff, length_tab, length_tab]
    rcases List.mem_cons.1 hA with rfl | hA
    · rw [h20, hP.recs, length_padArr (hlenB _ (by omega)), length_padArr (hlenB _ hj.le)]
    by_cases h5' : A = d + 5
    · subst h5'; rw [h5, hLABl₅, hP.labLen]
    by_cases h11' : A = d + 11
    · subst h11'; rw [h11, hLOClen, hP.locLen]
    have hA' : ¬ LoopArrs d A := by
      simp only [LoopArrs, not_or, not_and_or, not_le, not_lt]
      refine ⟨h5', h11', ?_, ?_, ?_⟩
      · rintro rfl; exact hL0 20 (by omega) (by omega) hA
      · rintro rfl; exact hL0 21 (by omega) (by omega) hA
      · by_contra hc'
        push Not at hc'
        have := hL0 (A - d) (by omega) (by omega)
        rw [show d + (A - d) = A by omega] at this
        exact this hA
    rw [hKρ.arr A hA']
  · intro i h₁ h₂
    by_cases h26 : i = 26
    · subst h26; simp [hρ']
    by_cases h60 : 60 ≤ i ∧ i ≤ 62
    · rcases (show i = 60 ∨ i = 61 ∨ i = 62 by omega) with rfl | rfl | rfl <;> simp [hρ']
    rw [hfa _ (by omega) (by omega) (by omega) (by omega), ha₆ _ (by omega) (by omega),
      ha₅ _ (by omega) (by omega)]
    by_cases h63 : 63 ≤ i
    · refine hD₄ _ ?_ ?_
      · simp only [HState.alloc_live, hl₃', List.mem_cons, not_or]
        exact ⟨by omega, by omega, by omega, hl60 i h₁ h₂⟩
      · rw [alloc_arr_ne (by omega)]
        exact hdead₃ i h₁ h₂ (by omega) (by omega)
    · rw [ha₄ _ (by omega)]
      exact hdead₃ i h₁ h₂ (by omega) (by omega)
  · rw [hv₆ _ (by omega) (by simp only [win]; omega), hv₅ _ (by simp only [win]; omega),
      hσv _ (by simp only [win]; omega) (by simp only [win]; omega) (by simp only [win]; omega)
      (by omega) (by omega) (by omega) (by omega), hjv]

end GraphLinear.Dense.Complete
