import GraphLinear.KernelMachine.DecomposeTails
import GraphLinear.Routines.ListFamily

/-!
# The decomposition on the machine: the lengths of the suppressed paths

`countPass t a` walks along every kernel arc (tail and first vertex from the arrays `a + 1005`
and `a + 1006`) and counts its internal vertices: before the walk of the arc `j` it writes the
running total into the array of offsets `a + 1008`, and the action of the walk (`countAct`)
adds one to the total and marks the kind `3` (constant in `t + 1005`) in the array of kinds
`a + 1003`. At the end the offsets are the prefix sums `offs` of the lengths of the lists of
internal vertices, the total length is in the variable `t + 1002`, and the internal vertices of
the suppressed paths are marked (`countPass_wp`). Every internal vertex lies on two suppressed
paths, so the walks cost at most `22 · 2 m + 34 n` operations (`sum_ints_le`). Variables
`t + 1040, …, t + 1042` and those of the walk.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Machine Decomp HEGraph Kernel Routines

namespace Decompose

variable {w : ℕ}

/-- The action of the counting walk: count the internal vertex and mark its kind. -/
def countAct (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 1042) (t + 1042) (t + 4)) (.store (a + 1003) (t + 1071) (t + 1005))

/-- The walk along the arc `j` (variable `t + 1040`), after writing the running total. -/
def countRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 1070) (a + 1005) (t + 1040)) <|
    .seq (.load (t + 1071) (a + 1006) (t + 1040)) <|
    .seq (.store (a + 1008) (t + 1040) (t + 1042)) (walk t a (countAct t a))

/-- **The lengths of the suppressed paths and the marks of their internal vertices.** -/
def countPass (t a : ℕ) : Stmt :=
  .seq (.const (t + 1042) 0) <|
    .seq (forLoop (t + 1040) (t + 1000) (t + 1041) (t + 4) (countRound t a)) <|
    .seq (.store (a + 1008) (t + 1000) (t + 1042)) (.alu .add (t + 1002) (t + 1042) (t + 1003))

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- The offsets of a family of lists are the lengths of the concatenations of its prefixes. -/
theorem offs_eq_length_take (ls : List (List ℕ)) (i : ℕ) :
    offs ls i = (ls.take i).flatten.length := by
  rw [offs, List.length_flatten, List.map_take]

/-- A sum over the indices of a family of lists is the sum over its concatenation. -/
theorem sum_range_getD_flatten (D : ℕ → ℕ) :
    ∀ L : List (List ℕ),
      ∑ j ∈ range L.length, ((L[j]?.getD []).map D).sum = (L.flatten.map D).sum
  | [] => by simp
  | x :: L => by
    rw [List.length_cons, sum_range_succ', List.flatten_cons, List.map_append, List.sum_append]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [sum_range_getD_flatten D L, add_comm]

/-- The list of internal vertices of the arc `j`. -/
theorem ints_getElem? {j : ℕ} (hj : j < (arcs G R).length) :
    (ints G R)[j]? = some ((interior G (arcs G R)[j]).map Fin.val) := by
  simp [ints, List.getElem?_map, List.getElem?_eq_getElem hj]

/-- The prefixes of the list of internal vertices of a kernel arc grow along the walk. -/
theorem take_interior_succ (h : KHalf G) {i : ℕ} (hi : i < (coreHE G).suppressLen h.1) :
    ((interior G h).map Fin.val).take (i + 1) =
      ((interior G h).map Fin.val).take i ++ [((coreHE G).arcSeq h.1 i).snd.val] := by
  rw [(arc_walk_facts h).2.2, List.take_add_one]
  simp [List.getElem?_range hi]

theorem length_interior (h : KHalf G) :
    (interior G h).length = (coreHE G).suppressLen h.1 := by
  have := congrArg List.length (arc_walk_facts h).2.2
  simpa using this

/-- The weight of a vertex in the cost of the counting walk. -/
def cW (R : ℕ → List ℕ) (u : ℕ) : ℕ := 11 * (R u).length + 17

/-- **The walk along one kernel arc**, with the running total `T` and the kinds `F`. -/
theorem countRound_wp {t a j T : ℕ} (hG : Peel.IsRowsOf G R) (hw : n + Peel.ofs R n + 2 < 2 ^ w)
    {F : ℕ → ℕ} {ρ : HState} (hE : WEnv t a n G R ρ) (hj : j < (arcs G R).length)
    (hjv : ρ.var (t + 1040) = j) (h3 : ρ.var (t + 1005) = 3)
    (hTL : ρ.arr (a + 1005) = atab G R (fun h => h.1.fst.val))
    (hFS : ρ.arr (a + 1006) = atab G R (fun h => h.1.snd.val))
    (hIOl : (ρ.arr (a + 1008)).length = (arcs G R).length + 1) (htot : ρ.var (t + 1042) = T)
    (hT : T + n < 2 ^ w) (hKD : ρ.arr (a + 1003) = tab n F) :
    WP w (countRound t a) (fun c ρ' =>
      c ≤ (((interior G (arcs G R)[j]).map Fin.val).map (cW R)).sum + 6 ∧
      ρ'.var (t + 1042) = T + (interior G (arcs G R)[j]).length ∧
      ρ'.arr (a + 1008) = (ρ.arr (a + 1008)).set j T ∧
      ρ'.arr (a + 1003) = tab n (fun u =>
        if u ∈ (interior G (arcs G R)[j]).map Fin.val then 3 else F u) ∧
      (∀ x, ¬ (x = t + 1042 ∨ t + 1070 ≤ x ∧ x < t + 1087) → ρ'.var x = ρ.var x) ∧
      (∀ B, B ≠ a + 1003 → B ≠ a + 1008 → ρ'.arr B = ρ.arr B) ∧
      ρ'.live = ρ.live ∧ ρ'.inp = ρ.inp ∧ ρ'.out = ρ.out ∧ ρ'.tape = ρ.tape ∧
      ρ'.head = ρ.head) ρ := by
  set h := (arcs G R)[j] with hh
  have hTLj : (ρ.arr (a + 1005))[j]?.getD 0 = h.1.fst.val := by
    rw [hTL]; exact anum_of_lt _ hj
  have hFSj : (ρ.arr (a + 1006))[j]?.getD 0 = h.1.snd.val := by
    rw [hFS]; exact anum_of_lt _ hj
  have hTLl : (ρ.arr (a + 1005)).length = (arcs G R).length := by simp [hTL, atab]
  have hFSl : (ρ.arr (a + 1006)).length = (arcs G R).length := by simp [hFS, atab]
  have hA : (arcs G R).length ≤ Peel.ofs R n := length_arcsBelow_le R n
  rw [countRound]
  wp_simp [hjv, hTLj, hFSj, hTLl, hFSl, hIOl, htot]
  refine ⟨hj, hj, by omega, ?_⟩
  set ρ₂ := ((ρ.setVar (t + 1070) h.1.fst.val).setVar (t + 1071) h.1.snd.val).setArr (a + 1008)
    ((ρ.arr (a + 1008)).set j T) with hρ₂
  obtain ⟨hN1, hN2, hint⟩ := arc_walk_facts h
  set N := (coreHE G).suppressLen h.1 with hN
  have hNn : N ≤ n := by
    rw [hN, ← length_interior h]
    simpa using (interior_spec G h).1.length_le_card
  have hE₂ : WEnv t a n G R ρ₂ := ⟨by simp [hρ₂, hE.one], by simp [hρ₂, hE.zero],
    by simp [hρ₂, hE.two], by simp [hρ₂, hE.offs], by simpa [hρ₂] using hE.rows,
    by simp [hρ₂, hE.cd]⟩
  refine (walk_wp hG hw 2 (fun i ρ' =>
      (∀ x, ¬ (x = t + 1042 ∨ t + 1070 ≤ x ∧ x < t + 1087) → ρ'.var x = ρ₂.var x) ∧
      (∀ B, B ≠ a + 1003 → ρ'.arr B = ρ₂.arr B) ∧ ρ'.live = ρ₂.live ∧ ρ'.inp = ρ₂.inp ∧
      ρ'.out = ρ₂.out ∧ ρ'.tape = ρ₂.tape ∧ ρ'.head = ρ₂.head ∧ ρ'.var (t + 1042) = T + i ∧
      ρ'.arr (a + 1003) = tab n (fun u =>
        if u ∈ ((interior G h).map Fin.val).take i then 3 else F u)) h.1 N hN1 hN2
    (fun x hx => by simp only [countAct, Stmt.Assigns, or_false] at hx; omega)
    (fun B hB => by simp only [countAct, Stmt.Writes, false_or] at hB; omega)
    (fun i ρ' ρ'' ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ hv ha hl hi ho htp hhd =>
      ⟨fun x hx => by rw [hv x (by omega), q1 x hx], fun B hB => by rw [ha, q2 B hB],
        by rw [hl, q3], by rw [hi, q4], by rw [ho, q5], by rw [htp, q6], by rw [hhd, q7],
        by rw [hv _ (by omega), q8], by rw [ha, q9]⟩)
    (fun i hi ρ' ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ hE' _ hw' => ?_) hE₂
    (by simp [hρ₂]) (by simp [hρ₂])
    ⟨fun x _ => rfl, fun B _ => rfl, rfl, rfl, rfl, rfl, rfl, by simp [hρ₂, htot],
      by simp [hρ₂, hKD]⟩).mono fun c ρ' ⟨hc, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩, _⟩ => ?_
  · -- the action
    have hwn : ((coreHE G).arcSeq h.1 i).snd.val < n := ((coreHE G).arcSeq h.1 i).snd.2
    have hKl : (ρ'.arr (a + 1003)).length = n := by rw [q9, length_tab]
    have h3' : ρ'.var (t + 1005) = 3 := by rw [q1 _ (by omega)]; simp [hρ₂, h3]
    rw [countAct]
    wp_simp [hw', hE'.one, q8, hKl, h3', hwn]
    refine ⟨by omega, le_rfl, fun x hx => ?_, fun B hB => ?_, q3, q4, q5, q6, q7,
      by ring, ?_⟩
    · split_ifs <;> first | omega | exact q1 x hx
    · simp only [hB, ↓reduceIte]; exact q2 B hB
    · rw [q9, set_tab, take_interior_succ h hi]
      refine tab_congr fun u _ => ?_
      rw [Function.update_apply]
      split_ifs <;> simp_all
  · -- the result
    have hlen := length_interior h
    have hsum := sum_walk_eq h fun u => 2 + 11 * (R u).length + 15
    rw [← hN] at hsum
    refine ⟨?_, by rw [q8, hlen], ?_, ?_, fun x hx => ?_, fun B h1 h2 => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (((interior G h).map Fin.val).map (fun u => 2 + 11 * (R u).length + 15)).sum =
          (((interior G h).map Fin.val).map (cW R)).sum := by
        congr 1; exact List.map_congr_left fun u _ => by simp only [cW]; omega
      omega
    · rw [q2 _ (by omega)]; simp [hρ₂]
    · rw [q9, List.take_of_length_le (by rw [List.length_map, hlen])]
    · rw [q1 x hx, hρ₂]
      simp only [HState.setArr_var, HState.setVar_apply]
      split_ifs <;> omega
    · rw [q2 B h1, hρ₂]; simp [h2]
    · rw [q3, hρ₂]; simp
    · rw [q4, hρ₂]; simp
    · rw [q5, hρ₂]; simp
    · rw [q6, hρ₂]; simp
    · rw [q7, hρ₂]; simp

theorem length_ints : (ints G R).length = (arcs G R).length := by simp [ints]

/-- The lists of internal vertices have total length at most `2 n`. -/
theorem length_flatten_ints_le (hG : Peel.IsRowsOf G R) : (ints G R).flatten.length ≤ 2 * n := by
  have := sum_ints_le hG (fun _ => 1)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, sum_const,
    card_range] at this
  exact this

/-- The offsets are at most the total length. -/
theorem offs_le_total {j : ℕ} : offs (ints G R) j ≤ (ints G R).flatten.length := by
  rw [offs_eq_length_take]
  exact (List.take_sublist j _).flatten.length_le

/-- **The lengths of the suppressed paths and the marks of their internal vertices**, in at
most `22 · 2 m + 34 n + 9 A + 6` operations for `A` arcs. -/
theorem countPass_wp {t a : ℕ} (hG : Peel.IsRowsOf G R) (hw : 4 * n + Peel.ofs R n + 2 < 2 ^ w)
    {K0 : ℕ → ℕ} {ρ : HState} (hE : WEnv t a n G R ρ)
    (hA : ρ.var (t + 1000) = (arcs G R).length) (h3 : ρ.var (t + 1005) = 3)
    (hTL : ρ.arr (a + 1005) = atab G R (fun h => h.1.fst.val))
    (hFS : ρ.arr (a + 1006) = atab G R (fun h => h.1.snd.val))
    (hIO : ρ.arr (a + 1008) = tab ((arcs G R).length + 1) fun _ => 0)
    (hKD : ρ.arr (a + 1003) = tab n K0) :
    WP w (countPass t a) (fun c ρ' =>
      c ≤ 22 * Peel.ofs R n + 34 * n + 9 * (arcs G R).length + 6 ∧
      ρ'.arr (a + 1008) = tab ((arcs G R).length + 1) (offs (ints G R)) ∧
      ρ'.arr (a + 1003) = tab n (fun u => if u ∈ (ints G R).flatten then 3 else K0 u) ∧
      ρ'.var (t + 1002) = (ints G R).flatten.length ∧
      (∀ x, ¬ (x = t + 1002 ∨ t + 1040 ≤ x ∧ x < t + 1087) → ρ'.var x = ρ.var x) ∧
      (∀ B, B ≠ a + 1003 → B ≠ a + 1008 → ρ'.arr B = ρ.arr B) ∧
      ρ'.live = ρ.live ∧ ρ'.inp = ρ.inp ∧ ρ'.out = ρ.out ∧ ρ'.tape = ρ.tape ∧
      ρ'.head = ρ.head) ρ := by
  have hAo : (arcs G R).length ≤ Peel.ofs R n := length_arcsBelow_le R n
  have hI := length_flatten_ints_le hG
  rw [countPass]
  wp_simp []
  set ρ₁ := ρ.setVar (t + 1042) 0 with hρ₁
  refine forLoop_wp (arcs G R).length (fun j ρ' =>
      (∀ x, ¬ (t + 1040 ≤ x ∧ x < t + 1087) → ρ'.var x = ρ₁.var x) ∧
      (∀ B, B ≠ a + 1003 → B ≠ a + 1008 → ρ'.arr B = ρ₁.arr B) ∧
      ρ'.live = ρ₁.live ∧ ρ'.inp = ρ₁.inp ∧ ρ'.out = ρ₁.out ∧
      ρ'.tape = ρ₁.tape ∧ ρ'.head = ρ₁.head ∧
      ρ'.var (t + 1042) = offs (ints G R) j ∧
      ρ'.arr (a + 1008) = tab ((arcs G R).length + 1)
        (fun q => if q < j then offs (ints G R) q else 0) ∧
      ρ'.arr (a + 1003) = tab n (fun u => if u ∈ ((ints G R).take j).flatten then 3 else K0 u))
    (fun j => (((ints G R)[j]?.getD []).map (cW R)).sum + 6)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [countRound, walk, walkStep, scan, scanRound, countAct, forLoop, Stmt.Assigns])
    (by simp [countRound, walk, walkStep, scan, scanRound, countAct, forLoop, Stmt.Assigns])
    (by simp [countRound, walk, walkStep, scan, scanRound, countAct, forLoop, Stmt.Assigns])
    (by simp [hρ₁, hA]) (by simp [hρ₁, hE.one]) (by omega)
    (fun k ρ' u ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ => ⟨fun x hx => by
      simp only [HState.setVar_apply]; split_ifs <;> first | omega | exact q1 x hx,
      q2, q3, q4, q5, q6, q7, by simpa using q8, by simpa using q9, by simpa using q10⟩)
    (fun k ρ' u ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ => ⟨fun x hx => by
      simp only [HState.setVar_apply]; split_ifs <;> first | omega | exact q1 x hx,
      q2, q3, q4, q5, q6, q7, by simpa using q8, by simpa using q9, by simpa using q10⟩)
    ⟨fun x _ => rfl, fun B _ _ => rfl, rfl, rfl, rfl, rfl, rfl, by simp [hρ₁, offs],
      by simp [hρ₁, hIO], by simp [hρ₁, hKD]⟩
    (fun j ρ' hj ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ hjv _ _ => ?_)
    (fun c ρ' hc hP hjv _ _ _ => ?_)
  · have hE' : WEnv t a n G R ρ' :=
      ⟨by rw [q1 _ (by omega)]; simp [hρ₁, hE.one], by rw [q1 _ (by omega)]; simp [hρ₁, hE.zero],
        by rw [q1 _ (by omega)]; simp [hρ₁, hE.two],
        by rw [q2 _ (by omega) (by omega)]; simp [hρ₁, hE.offs],
        by rw [q2 _ (by omega) (by omega)]; simpa [hρ₁] using hE.rows,
        by rw [q2 _ (by omega) (by omega)]; simp [hρ₁, hE.cd]⟩
    have hT : offs (ints G R) j ≤ 2 * n := offs_le_total.trans hI
    refine (countRound_wp (T := offs (ints G R) j) hG (by omega) hE' hj hjv
      (by rw [q1 _ (by omega)]; simp [hρ₁, h3])
      (by rw [q2 _ (by omega) (by omega)]; simp [hρ₁, hTL])
      (by rw [q2 _ (by omega) (by omega)]; simp [hρ₁, hFS])
      (by rw [q9, length_tab]) q8 (by omega) q10).mono
      fun c ρ'' ⟨hc, h8, h9, h10, hvar, harr, hlive, hinp, hout, htape, hhead⟩ => ⟨?_, ?_⟩
    · rw [ints_getElem? hj, Option.getD_some]; exact hc
    have hlen : len (ints G R) j = (interior G (arcs G R)[j]).length := by
      simp [len, List.getD_eq_getElem?_getD, ints_getElem? hj]
    refine ⟨fun x hx => by rw [hvar x (by omega), q1 x hx],
      fun B h1 h2 => by rw [harr B h1 h2, q2 B h1 h2], by rw [hlive, q3], by rw [hinp, q4],
      by rw [hout, q5], by rw [htape, q6], by rw [hhead, q7], ?_, ?_, ?_⟩
    · rw [h8, offs_succ (by rw [length_ints]; exact hj), hlen]
    · rw [h9, q9, set_tab]
      refine tab_congr fun q _ => ?_
      rw [Function.update_apply]
      split_ifs <;> first | rfl | omega | (subst_vars; rfl)
    · rw [h10]
      refine tab_congr fun u _ => ?_
      have htk : ((ints G R).take (j + 1)).flatten =
          ((ints G R).take j).flatten ++ (interior G (arcs G R)[j]).map Fin.val := by
        rw [List.take_add_one, ints_getElem? hj, Option.toList_some, List.flatten_append]
        simp
      simp only [htk, List.mem_append]
      by_cases h1 : u ∈ (interior G (arcs G R)[j]).map Fin.val <;> simp [h1]
  · obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hP
    have hs := sum_range_getD_flatten (cW R) (ints G R)
    rw [length_ints] at hs
    have hsl := sum_ints_le hG (cW R)
    have hsW : ∑ v ∈ range n, cW R v = 11 * Peel.ofs R n + 17 * n := by
      rw [show (fun v => cW R v) = fun v => 11 * (R v).length + 17 from rfl, sum_add_distrib,
        ← mul_sum, Peel.ofs]
      simp [mul_comm]
    have hs3 : ∑ j ∈ range (arcs G R).length,
        ((((ints G R)[j]?.getD []).map (cW R)).sum + 6 + 3) =
          ((ints G R).flatten.map (cW R)).sum + 9 * (arcs G R).length := by
      rw [sum_add_distrib, sum_add_distrib, hs]
      simp
      ring
    have hIOl : (ρ'.arr (a + 1008)).length = (arcs G R).length + 1 := by rw [q9, length_tab]
    have hAv : ρ'.var (t + 1000) = (arcs G R).length := by
      rw [q1 _ (by omega)]; simp [hρ₁, hA]
    have hz : ρ'.var (t + 1003) = 0 := by rw [q1 _ (by omega)]; simp [hρ₁, hE.zero]
    have hoA : offs (ints G R) (arcs G R).length = (ints G R).flatten.length := by
      rw [← length_ints, offs_length]
    simp only [hAv, hIOl, q8, hz, Nat.add_zero]
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, fun x hx => ?_, fun B h1 h2 => ?_, ?_⟩
    · rw [q9, set_tab]
      refine tab_congr fun q hq => ?_
      rw [Function.update_apply]
      split_ifs <;> first | rfl | omega | (subst_vars; rfl)
    · rw [q10, List.take_of_length_le (by rw [length_ints])]
    · rw [hoA]
    · split_ifs
      · omega
      · rw [q1 x (by omega), hρ₁]
        simp only [HState.setVar_apply]
        split_ifs <;> omega
    · simp only [h2, ↓reduceIte]
      rw [q2 B h1 h2, hρ₁]; simp
    · refine ⟨by rw [q3, hρ₁]; simp, by rw [q4, hρ₁]; simp, by rw [q5, hρ₁]; simp,
        by rw [q6, hρ₁]; simp, by rw [q7, hρ₁]; simp⟩

end Decompose

end GraphLinear.KernelMachine
