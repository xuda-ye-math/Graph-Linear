import GraphLinear.KernelMachine.DecomposeArcs

/-!
# The decomposition on the machine: the tails and the first vertices of the kernel arcs

`tails t a` lists the kernel arcs in their order: for every branch vertex `v` (flag in the array
`a + 1001`) it scans the row of `v` and, for every entry `y` in the core (core degree in the
array `a + 1000` not zero), writes `v` into the array of tails `a + 1005` and `y` into the array
`a + 1006` at the next index (variable `t + 1032`). The arcs with tail below `v` are the first
`koff v` arcs, and the arcs with tail `v` follow in the order of the row (`arcs_getElem?_koff`),
so the arrays receive the tails and the first vertices of all arcs (`tails_wp`), in at most
`12 n + 10 · 2 m + 4` operations. Variables `t + 1020, …, t + 1032`.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Machine Decomp HEGraph Kernel Routines

namespace Decompose

variable {w : ℕ}

/-- One round of the scan of the row of the branch vertex `v` (variable `t + 1020`): the entry
`y` at the position `s + i`, if it lies in the core, gives the next arc `(v, y)`. -/
def tailsRound (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 1029) (t + 1023) (t + 1027)) <|
    .seq (.load (t + 1030) (a + 2) (t + 1029)) <|
    .seq (.load (t + 1031) (a + 1000) (t + 1030)) <|
    .ite (t + 1031)
      (.seq (.store (a + 1005) (t + 1032) (t + 1020)) <|
        .seq (.store (a + 1006) (t + 1032) (t + 1030)) (.alu .add (t + 1032) (t + 1032) (t + 4)))
      .skip

/-- The work at the vertex `v`: the scan of its row when it is a branch vertex. -/
def tailsVertex (t a : ℕ) : Stmt :=
  .seq (.load (t + 1022) (a + 1001) (t + 1020)) <|
    .ite (t + 1022)
      (.seq (.load (t + 1023) (a + 3) (t + 1020)) <|
        .seq (.alu .add (t + 1024) (t + 1020) (t + 4)) <|
        .seq (.load (t + 1025) (a + 3) (t + 1024)) <|
        .seq (.alu .sub (t + 1026) (t + 1025) (t + 1023)) <|
        forLoop (t + 1027) (t + 1026) (t + 1028) (t + 4) (tailsRound t a))
      .skip

/-- **The tails and the first vertices of the kernel arcs.** -/
def tails (t a : ℕ) : Stmt :=
  .seq (.const (t + 1032) 0) (forLoop (t + 1020) t (t + 1021) (t + 4) (tailsVertex t a))

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- The values of a function on a list as a table, extended by zero. -/
theorem getD_concat {α : Type*} (L : List α) (x : α) (f : α → ℕ) :
    (fun q => ((L ++ [x]).map f)[q]?.getD 0) =
      Function.update (fun q => (L.map f)[q]?.getD 0) L.length (f x) := by
  funext q
  rw [Function.update_apply]
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h' | h'
    · rw [List.map_append, List.getElem?_append_left (by simpa using h')]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none
        (show (L.map f).length ≤ q by simp; omega)]

variable (G) in
/-- The arcs listed after the first `k` entries of the row of `v`. -/
noncomputable def curArcs (R : ℕ → List ℕ) (v k : ℕ) : List (KHalf G) :=
  arcsBelow G R v ++ ((R v).take k).filterMap (arc? G v)

theorem curArcs_prefix {v k : ℕ} (hv : v < n) : curArcs G R v k <+: arcs G R := by
  refine List.IsPrefix.trans ?_ (arcsBelow_prefix (show v + 1 ≤ n from hv))
  rw [arcsBelow_succ, curArcs]
  exact (List.prefix_append_right_inj _).2 ((List.take_prefix k (R v)).filterMap _)

theorem curArcs_succ {v k : ℕ} (hk : k < (R v).length) :
    curArcs G R v (k + 1) = curArcs G R v k ++ (arc? G v (R v)[k]).toList := by
  rw [curArcs, curArcs, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.filterMap_append, List.append_assoc]
  cases e : arc? G v (R v)[k] <;> simp [e]

theorem curArcs_length (v : ℕ) : curArcs G R v (R v).length = arcsBelow G R (v + 1) := by
  rw [curArcs, List.take_length, arcsBelow_succ]

/-- **One round of the scan of the row of a branch vertex.** -/
theorem tailsRound_wp {t a k : ℕ} (hG : Peel.IsRowsOf G R)
    (hw : n + Peel.ofs R n + 2 < 2 ^ w) {ρ : HState} (hE : WEnv t a n G R ρ) {v : Fin n}
    (hbv : v ∈ branchSet G) (hv : ρ.var (t + 1020) = v.val)
    (hs : ρ.var (t + 1023) = Peel.ofs R v.val) (hk : k < (R v.val).length)
    (hi : ρ.var (t + 1027) = k) (hj : ρ.var (t + 1032) = (curArcs G R v.val k).length)
    (hTL : ρ.arr (a + 1005) = tab (arcs G R).length
      (fun q => ((curArcs G R v.val k).map fun h => h.1.fst.val)[q]?.getD 0))
    (hHD : ρ.arr (a + 1006) = tab (arcs G R).length
      (fun q => ((curArcs G R v.val k).map fun h => h.1.snd.val)[q]?.getD 0)) :
    WP w (tailsRound t a) (fun c ρ' => c ≤ 7 ∧
      ρ'.var (t + 1032) = (curArcs G R v.val (k + 1)).length ∧
      ρ'.arr (a + 1005) = tab (arcs G R).length
        (fun q => ((curArcs G R v.val (k + 1)).map fun h => h.1.fst.val)[q]?.getD 0) ∧
      ρ'.arr (a + 1006) = tab (arcs G R).length
        (fun q => ((curArcs G R v.val (k + 1)).map fun h => h.1.snd.val)[q]?.getD 0)) ρ := by
  obtain ⟨hNlt, hNx⟩ := rows_getD hE v.2 hk
  have hxR : (R v.val)[k] ∈ R v.val := List.getElem_mem hk
  obtain ⟨x, hx⟩ : ∃ x, (R v.val)[k] = x := ⟨_, rfl⟩
  rw [hx] at hNx hxR
  obtain ⟨hxn, -⟩ := ((hG v).2 x).1 hxR
  have hcd : (ρ.arr (a + 1000))[x]?.getD 0 = ext0 (coreDeg G) x := by
    rw [hE.cd]
    simp only [ext0, hxn, ↓reduceDIte]
    exact getD_ofFn_coreDeg ⟨x, hxn⟩
  have hcdlen : x < (ρ.arr (a + 1000)).length := by rw [hE.cd, List.length_ofFn]; exact hxn
  have hofs : Peel.ofs R v.val + k < Peel.ofs R n := Peel.ofs_add_lt hk v.2
  have hsucc := curArcs_succ (G := G) hk
  rw [hx] at hsucc
  have hpre := (curArcs_prefix (G := G) (R := R) (k := k + 1) v.2).length_le
  by_cases hc : ext0 (coreDeg G) x = 0
  · have hnone : arc? G v.val x = none := by
      cases e : arc? G v.val x with
      | none => rfl
      | some h => exact absurd ((arc?_isSome_iff hG hbv hxR).1 (by rw [e]; rfl)) (by simp [hc])
    rw [hnone, Option.toList_none, List.append_nil] at hsucc
    wp_simp [tailsRound, hs, hi, hNx, hcd, hNlt, hcdlen, hc]
    exact ⟨by omega, by omega, by rw [hsucc, hj], by rw [hsucc, hTL], by rw [hsucc, hHD]⟩
  · obtain ⟨h, e⟩ := Option.isSome_iff_exists.1 ((arc?_isSome_iff hG hbv hxR).2 hc)
    obtain ⟨hf, hsn⟩ := (arc?_eq_some_iff G).1 e
    rw [e, Option.toList_some] at hsucc
    rw [hsucc, List.length_append, List.length_singleton] at hpre
    have hjl : (ρ.arr (a + 1005)).length = (arcs G R).length := by rw [hTL, length_tab]
    have hjl' : (ρ.arr (a + 1006)).length = (arcs G R).length := by rw [hHD, length_tab]
    wp_simp [tailsRound, hs, hi, hNx, hcd, hNlt, hcdlen, hc, hj, hjl, hjl', hv, hE.one]
    have hA : (arcs G R).length ≤ Peel.ofs R n := length_arcsBelow_le R n
    refine ⟨by omega, by omega, by omega, by omega, le_rfl,
      by rw [hsucc, List.length_append, List.length_singleton], ?_, ?_⟩
    · rw [hsucc, hTL, set_tab, getD_concat, hf]
    · rw [hsucc, hHD, set_tab, getD_concat, hsn]

/-- The flags of the branch vertices, read from their table. -/
theorem getD_ofFn_bit (v : Fin n) :
    (List.ofFn fun u => bit (u ∈ branchSet G))[v.val]?.getD 0 =
      if v ∈ branchSet G then 1 else 0 := by
  simp [bit]

/-- **The work at one vertex**: the arcs with tail `v` are appended to the tables. -/
theorem tailsVertex_wp {t a : ℕ} (hG : Peel.IsRowsOf G R)
    (hw : n + Peel.ofs R n + 2 < 2 ^ w) {ρ : HState} (hE : WEnv t a n G R ρ)
    (hBR : ρ.arr (a + 1001) = List.ofFn fun u => bit (u ∈ branchSet G)) {v : Fin n}
    (hv : ρ.var (t + 1020) = v.val) (hj : ρ.var (t + 1032) = (arcsBelow G R v.val).length)
    (hTL : ρ.arr (a + 1005) = tab (arcs G R).length
      (fun q => ((arcsBelow G R v.val).map fun h => h.1.fst.val)[q]?.getD 0))
    (hHD : ρ.arr (a + 1006) = tab (arcs G R).length
      (fun q => ((arcsBelow G R v.val).map fun h => h.1.snd.val)[q]?.getD 0)) :
    WP w (tailsVertex t a) (fun c ρ' => c ≤ 10 * (R v.val).length + 9 ∧
      ρ'.var (t + 1032) = (arcsBelow G R (v.val + 1)).length ∧
      ρ'.arr (a + 1005) = tab (arcs G R).length
        (fun q => ((arcsBelow G R (v.val + 1)).map fun h => h.1.fst.val)[q]?.getD 0) ∧
      ρ'.arr (a + 1006) = tab (arcs G R).length
        (fun q => ((arcsBelow G R (v.val + 1)).map fun h => h.1.snd.val)[q]?.getD 0) ∧
      (∀ x, ¬ (t + 1022 ≤ x ∧ x < t + 1033) → ρ'.var x = ρ.var x) ∧
      (∀ B, B ≠ a + 1005 → B ≠ a + 1006 → ρ'.arr B = ρ.arr B) ∧
      ρ'.live = ρ.live ∧ ρ'.inp = ρ.inp ∧ ρ'.out = ρ.out ∧ ρ'.tape = ρ.tape ∧
      ρ'.head = ρ.head) ρ := by
  have hBRv : (ρ.arr (a + 1001))[v.val]?.getD 0 = if v ∈ branchSet G then 1 else 0 := by
    rw [hBR, getD_ofFn_bit]
  have hBRl : (ρ.arr (a + 1001)).length = n := by rw [hBR, List.length_ofFn]
  by_cases hb : v ∈ branchSet G
  · set W := v.val with hW
    have hO1 : (ρ.arr (a + 3))[W]?.getD 0 = Peel.ofs R W := by
      rw [hE.offs, getD_tab _ (by omega)]
    have hO2 : (ρ.arr (a + 3))[W + 1]?.getD 0 = Peel.ofs R (W + 1) := by
      rw [hE.offs, getD_tab _ (by omega)]
    have hOlen : (ρ.arr (a + 3)).length = n + 1 := by rw [hE.offs, length_tab]
    have hd : Peel.ofs R (W + 1) - Peel.ofs R W = (R W).length := by rw [Peel.ofs_succ]; omega
    have hle : (R W).length ≤ Peel.ofs R n := Peel.length_le_ofs v.2
    have hpn : Peel.ofs R (W + 1) ≤ Peel.ofs R n := Peel.ofs_mono R v.2
    rw [tailsVertex]
    wp_simp [hv, hBRv, hBRl, hb, hE.one, hO1, hO2, hOlen, hd]
    refine ⟨v.2, by omega, by omega, by omega, by omega, ?_⟩
    set ρ₁ := ((((ρ.setVar (t + 1022) 1).setVar (t + 1023) (Peel.ofs R W)).setVar (t + 1024)
      (W + 1)).setVar (t + 1025) (Peel.ofs R (W + 1))).setVar (t + 1026) (R W).length with hρ₁
    have hE₁ : WEnv t a n G R ρ₁ := ⟨by simp [hρ₁, hE.one], by simp [hρ₁, hE.zero],
      by simp [hρ₁, hE.two], by simp [hρ₁, hE.offs], by simpa [hρ₁] using hE.rows,
      by simp [hρ₁, hE.cd]⟩
    refine forLoop_wp_const (R W).length (fun k ρ' =>
        (∀ x, ¬ (t + 1027 ≤ x ∧ x < t + 1033) → ρ'.var x = ρ₁.var x) ∧
        (∀ B, B ≠ a + 1005 → B ≠ a + 1006 → ρ'.arr B = ρ₁.arr B) ∧
        ρ'.live = ρ₁.live ∧ ρ'.inp = ρ₁.inp ∧ ρ'.out = ρ₁.out ∧
        ρ'.tape = ρ₁.tape ∧ ρ'.head = ρ₁.head ∧
        ρ'.var (t + 1032) = (curArcs G R W k).length ∧
        ρ'.arr (a + 1005) = tab (arcs G R).length
          (fun q => ((curArcs G R W k).map fun h => h.1.fst.val)[q]?.getD 0) ∧
        ρ'.arr (a + 1006) = tab (arcs G R).length
          (fun q => ((curArcs G R W k).map fun h => h.1.snd.val)[q]?.getD 0)) 7
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [tailsRound, Stmt.Assigns]) (by simp [tailsRound, Stmt.Assigns])
      (by simp [tailsRound, Stmt.Assigns]) (by simp [hρ₁]) (by simp [hρ₁, hE.one]) (by omega)
      (fun k ρ' u ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ => ⟨fun x hx => by
        simp only [HState.setVar_apply]; split_ifs <;> first | omega | exact q1 x hx,
        q2, q3, q4, q5, q6, q7, by simpa using q8, by simpa using q9, by simpa using q10⟩)
      (fun k ρ' u ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ => ⟨fun x hx => by
        simp only [HState.setVar_apply]; split_ifs <;> first | omega | exact q1 x hx,
        q2, q3, q4, q5, q6, q7, by simpa using q8, by simpa using q9, by simpa using q10⟩)
      ⟨fun x _ => rfl, fun B _ _ => rfl, rfl, rfl, rfl, rfl, rfl,
        by simp [hρ₁, hj, curArcs], by simp [hρ₁, hTL, curArcs], by simp [hρ₁, hHD, curArcs]⟩
      (fun k ρ' hk ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ hi _ _ => ?_)
      (fun c ρ' hc hP _ _ _ _ => ?_)
    · have hE' : WEnv t a n G R ρ' :=
        ⟨by rw [q1 _ (by omega), hE₁.one], by rw [q1 _ (by omega), hE₁.zero],
          by rw [q1 _ (by omega), hE₁.two], by rw [q2 _ (by omega) (by omega), hE₁.offs],
          by rw [q2 _ (by omega) (by omega)]; exact hE₁.rows,
          by rw [q2 _ (by omega) (by omega), hE₁.cd]⟩
      refine ((tailsRound_wp hG hw hE' hb (by rw [q1 _ (by omega)]; simp [hρ₁, hv, hW])
        (by rw [q1 _ (by omega)]; simp [hρ₁, hW]) hk hi q8 q9 q10).frame').mono
        fun c ρ'' ⟨⟨hc, h8, h9, h10⟩, hf⟩ => ⟨hc, ?_⟩
      refine ⟨fun x hx => ?_, fun B h1 h2 => ?_, by rw [hf.live, q3],
        by rw [hf.inp (by simp [tailsRound, Stmt.Reads]), q4],
        by rw [hf.out (by simp [tailsRound, Stmt.Prints]), q5],
        by rw [(hf.tape (by simp [tailsRound, Stmt.Moves])).1, q6],
        by rw [(hf.tape (by simp [tailsRound, Stmt.Moves])).2, q7], h8, h9, h10⟩
      · have hna : ¬ (tailsRound t a).Assigns x := by
          simp only [tailsRound, Stmt.Assigns, or_false, false_or]
          omega
        rw [hf.var x hna, q1 x hx]
      · rw [hf.arr B (by simp only [tailsRound, Stmt.Writes]; tauto), q2 B h1 h2]
    · obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hP
      rw [curArcs_length] at q8 q9 q10
      refine ⟨by omega, q8, q9, q10, fun x hx => ?_, fun B h1 h2 => ?_, by rw [q3, hρ₁]; simp,
        by rw [q4, hρ₁]; simp, by rw [q5, hρ₁]; simp, by rw [q6, hρ₁]; simp,
        by rw [q7, hρ₁]; simp⟩
      · rw [q1 x (by omega), hρ₁]
        simp only [HState.setVar_apply]
        split_ifs <;> omega
      · rw [q2 B h1 h2, hρ₁]; simp
  · have hnil : (R v.val).filterMap (arc? G v.val) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro w' _
      exact arc?_eq_none fun hv' => by simpa using hb
    have hsucc : arcsBelow G R (v.val + 1) = arcsBelow G R v.val := by
      rw [arcsBelow_succ, hnil, List.append_nil]
    rw [tailsVertex]
    wp_simp [hv, hBRv, hBRl, hb, hsucc]
    refine ⟨v.2, by omega, hj, hTL, hHD, fun x hx => ?_, fun _ _ _ => trivial⟩
    split_ifs <;> omega

/-- The table of a function on the kernel arcs. -/
theorem atab_eq_tab (f : KHalf G → ℕ) :
    atab G R f = tab (arcs G R).length fun q => ((arcs G R).map f)[q]?.getD 0 :=
  eq_tab (by simp [atab])

/-- The bound on the work of all vertices. -/
theorem sum_tails_cost (n : ℕ) :
    ∑ v ∈ range n, (10 * (R v).length + 9 + 3) = 10 * Peel.ofs R n + 12 * n := by
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, Peel.ofs]
  simp only [sum_const, card_range, smul_eq_mul]
  omega

/-- **The tails and the first vertices of the kernel arcs**, in at most
`12 n + 10 · 2 m + 4` operations. -/
theorem tails_wp {t a : ℕ} (hG : Peel.IsRowsOf G R) (hw : n + Peel.ofs R n + 2 < 2 ^ w)
    {ρ : HState} (hE : WEnv t a n G R ρ)
    (hBR : ρ.arr (a + 1001) = List.ofFn fun u => bit (u ∈ branchSet G)) (hn : ρ.var t = n)
    (hTL : ρ.arr (a + 1005) = tab (arcs G R).length fun _ => 0)
    (hHD : ρ.arr (a + 1006) = tab (arcs G R).length fun _ => 0) :
    WP w (tails t a) (fun c ρ' => c ≤ 12 * n + 10 * Peel.ofs R n + 4 ∧
      ρ'.arr (a + 1005) = atab G R (fun h => h.1.fst.val) ∧
      ρ'.arr (a + 1006) = atab G R (fun h => h.1.snd.val) ∧
      (∀ x, ¬ (t + 1020 ≤ x ∧ x < t + 1033) → ρ'.var x = ρ.var x) ∧
      (∀ B, B ≠ a + 1005 → B ≠ a + 1006 → ρ'.arr B = ρ.arr B) ∧
      ρ'.live = ρ.live ∧ ρ'.inp = ρ.inp ∧ ρ'.out = ρ.out ∧ ρ'.tape = ρ.tape ∧
      ρ'.head = ρ.head) ρ := by
  rw [tails]
  wp_simp []
  set ρ₁ := ρ.setVar (t + 1032) 0 with hρ₁
  refine forLoop_wp n (fun v ρ' =>
      (∀ x, ¬ (t + 1020 ≤ x ∧ x < t + 1033) → ρ'.var x = ρ₁.var x) ∧
      (∀ B, B ≠ a + 1005 → B ≠ a + 1006 → ρ'.arr B = ρ₁.arr B) ∧
      ρ'.live = ρ₁.live ∧ ρ'.inp = ρ₁.inp ∧ ρ'.out = ρ₁.out ∧
      ρ'.tape = ρ₁.tape ∧ ρ'.head = ρ₁.head ∧
      ρ'.var (t + 1032) = (arcsBelow G R v).length ∧
      ρ'.arr (a + 1005) = tab (arcs G R).length
        (fun q => ((arcsBelow G R v).map fun h => h.1.fst.val)[q]?.getD 0) ∧
      ρ'.arr (a + 1006) = tab (arcs G R).length
        (fun q => ((arcsBelow G R v).map fun h => h.1.snd.val)[q]?.getD 0))
    (fun v => 10 * (R v).length + 9)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [tailsVertex, tailsRound, forLoop, Stmt.Assigns])
    (by simp [tailsVertex, tailsRound, forLoop, Stmt.Assigns])
    (by simp [tailsVertex, tailsRound, forLoop, Stmt.Assigns]) (by simp [hρ₁, hn])
    (by simp [hρ₁, hE.one]) (by omega)
    (fun k ρ' u ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ => ⟨fun x hx => by
      simp only [HState.setVar_apply]; split_ifs <;> first | omega | exact q1 x hx,
      q2, q3, q4, q5, q6, q7, by simpa using q8, by simpa using q9, by simpa using q10⟩)
    (fun k ρ' u ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ => ⟨fun x hx => by
      simp only [HState.setVar_apply]; split_ifs <;> first | omega | exact q1 x hx,
      q2, q3, q4, q5, q6, q7, by simpa using q8, by simpa using q9, by simpa using q10⟩)
    ⟨fun x _ => rfl, fun B _ _ => rfl, rfl, rfl, rfl, rfl, rfl, by simp [hρ₁, arcsBelow],
      by simp [hρ₁, hTL, arcsBelow], by simp [hρ₁, hHD, arcsBelow]⟩
    (fun v ρ' hv ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ hi _ _ => ?_)
    (fun c ρ' hc hP _ _ _ _ => ?_)
  · have hE' : WEnv t a n G R ρ' :=
      ⟨by rw [q1 _ (by omega)]; simp [hρ₁, hE.one], by rw [q1 _ (by omega)]; simp [hρ₁, hE.zero],
        by rw [q1 _ (by omega)]; simp [hρ₁, hE.two],
        by rw [q2 _ (by omega) (by omega)]; simp [hρ₁, hE.offs],
        by rw [q2 _ (by omega) (by omega)]; simpa [hρ₁] using hE.rows,
        by rw [q2 _ (by omega) (by omega)]; simp [hρ₁, hE.cd]⟩
    refine (tailsVertex_wp (v := ⟨v, hv⟩) hG hw hE'
      (by rw [q2 _ (by omega) (by omega)]; simp [hρ₁, hBR]) hi q8 q9 q10).mono
      fun c ρ'' ⟨hc, h8, h9, h10, hvar, harr, hlive, hinp, hout, htape, hhead⟩ => ⟨hc, ?_⟩
    refine ⟨fun x hx => by rw [hvar x (by omega), q1 x hx],
      fun B h1 h2 => by rw [harr B h1 h2, q2 B h1 h2], by rw [hlive, q3], by rw [hinp, q4],
      by rw [hout, q5], by rw [htape, q6], by rw [hhead, q7], h8, h9, h10⟩
  · obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hP
    have hs := sum_tails_cost (R := R) n
    refine ⟨by omega, by rw [q9, ← arcs_eq_arcsBelow, atab_eq_tab],
      by rw [q10, ← arcs_eq_arcsBelow, atab_eq_tab], fun x hx => ?_,
      fun B h1 h2 => by rw [q2 B h1 h2, hρ₁]; simp, by rw [q3, hρ₁]; simp,
      by rw [q4, hρ₁]; simp, by rw [q5, hρ₁]; simp, by rw [q6, hρ₁]; simp,
      by rw [q7, hρ₁]; simp⟩
    rw [q1 x hx, hρ₁]
    simp only [HState.setVar_apply]
    split_ifs <;> omega

end Decompose

end GraphLinear.KernelMachine
