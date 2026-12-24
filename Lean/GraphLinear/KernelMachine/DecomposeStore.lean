import GraphLinear.KernelMachine.DecomposeCount

/-!
# The decomposition on the machine: the lists of internal vertices and the buckets of heads

`storePass t a` walks along every kernel arc again. The action of the walk (`storeAct`) writes
every internal vertex at the next position (variable `t + 1052`) of the array `a + 1009`, so that
it receives the concatenation of the lists of internal vertices. After the walk of the arc `j`
the walk stands on its last dart `(pv, hd)`, and the pair `(pv, j)` is put into the bucket of
the head `hd`: the bucket of `x` occupies the positions `off x, …` of the arrays `a + 1106`
(last vertices) and `a + 1107` (arc indices), its fill is in the array `a + 1105`. The arcs with
head `x` are at most as many as the entries of the row of `x` (`length_heads_le`), so the
buckets fit. The head of the arc `j` goes to the entry `j` of the array `a + 1108`.
Variables `t + 1050, …, t + 1055` and those of the walk.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Machine Decomp HEGraph Kernel Routines

namespace Decompose

variable {w : ℕ}

/-- The action of the storing walk: write the internal vertex at the next position. -/
def storeAct (t a : ℕ) : Stmt :=
  .seq (.store (a + 1009) (t + 1052) (t + 1071)) (.alu .add (t + 1052) (t + 1052) (t + 4))

/-- The walk along the arc `j` (variable `t + 1050`) and the entry of the bucket of its head. -/
def storeRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 1070) (a + 1005) (t + 1050)) <|
    .seq (.load (t + 1071) (a + 1006) (t + 1050)) <|
    .seq (walk t a (storeAct t a)) <|
    .seq (.load (t + 1053) (a + 3) (t + 1071)) <|
    .seq (.load (t + 1054) (a + 1105) (t + 1071)) <|
    .seq (.alu .add (t + 1055) (t + 1053) (t + 1054)) <|
    .seq (.store (a + 1106) (t + 1055) (t + 1070)) <|
    .seq (.store (a + 1107) (t + 1055) (t + 1050)) <|
    .seq (.alu .add (t + 1054) (t + 1054) (t + 4)) <|
    .seq (.store (a + 1105) (t + 1071) (t + 1054)) (.store (a + 1108) (t + 1050) (t + 1071))

/-- **The lists of internal vertices and the buckets of the heads.** -/
def storePass (t a : ℕ) : Stmt :=
  .seq (.const (t + 1052) 0) (forLoop (t + 1050) (t + 1000) (t + 1051) (t + 4) (storeRound t a))

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

variable (G) in
/-- The bucket of `x` after the first `j` arcs: the indices of the arcs with head `x`. -/
noncomputable def bk (R : ℕ → List ℕ) (j x : ℕ) : List ℕ :=
  (List.range j).filter fun j' => anum G R hdf j' = x

theorem bk_succ (j x : ℕ) :
    bk G R (j + 1) x = bk G R j x ++ if anum G R hdf j = x then [j] else [] := by
  rw [bk, bk, List.range_succ, List.filter_append]
  congr 1
  split_ifs with h <;> simp [h]

/-- Positions in the segments of two different rows differ. -/
theorem ofs_add_ne {x x' q q' : ℕ} (hxx : x ≠ x') (hq : q < (R x).length)
    (hq' : q' < (R x').length) : Peel.ofs R x + q ≠ Peel.ofs R x' + q' := by
  rcases Nat.lt_or_gt_of_ne hxx with h | h
  · have := Peel.ofs_mono R (show x + 1 ≤ x' by omega)
    rw [Peel.ofs_succ] at this
    omega
  · have := Peel.ofs_mono R (show x' + 1 ≤ x by omega)
    rw [Peel.ofs_succ] at this
    omega

variable (G) in
/-- The buckets after the first `j` arcs, in the arrays `P` (last vertices) and `J` (arc
indices). -/
def Buckets (R : ℕ → List ℕ) (j : ℕ) (P J : List ℕ) : Prop :=
  ∀ x < n, ∀ q (hq : q < (bk G R j x).length),
    P[Peel.ofs R x + q]? = some (anum G R pvf (bk G R j x)[q]) ∧
      J[Peel.ofs R x + q]? = some (bk G R j x)[q]

theorem buckets_zero (P J : List ℕ) : Buckets G R 0 P J := by
  intro x _ q hq
  simp [bk] at hq

theorem hdA_lt {j : ℕ} (hj : j < (arcs G R).length) : anum G R hdf j < n := by
  rw [anum_of_lt _ hj]; exact ((kernel G).head _).1.2

theorem length_bk_le (hG : Peel.IsRowsOf G R) {j : ℕ} (hj : j ≤ (arcs G R).length) (x : ℕ) :
    (bk G R j x).length ≤ (R x).length :=
  length_heads_le hG hj x

/-- **Adding the arc `j` to the bucket of its head.** -/
theorem buckets_succ (hG : Peel.IsRowsOf G R) {j : ℕ} (hj : j < (arcs G R).length)
    {P J : List ℕ} (hB : Buckets G R j P J) (hP : P.length = Peel.ofs R n)
    (hJ : J.length = Peel.ofs R n) :
    Buckets G R (j + 1)
      (P.set (Peel.ofs R (anum G R hdf j) + (bk G R j (anum G R hdf j)).length) (anum G R pvf j))
      (J.set (Peel.ofs R (anum G R hdf j) + (bk G R j (anum G R hdf j)).length) j) := by
  set x₀ := anum G R hdf j with hx₀
  have hx₀n : x₀ < n := hdA_lt hj
  have hlt : (bk G R j x₀).length < (R x₀).length := by
    have := length_bk_le hG (show j + 1 ≤ (arcs G R).length by omega) x₀
    rw [bk_succ] at this
    simp only [hx₀, ↓reduceIte, List.length_append, List.length_singleton] at this
    simp only [hx₀]
    omega
  have he : Peel.ofs R x₀ + (bk G R j x₀).length < Peel.ofs R n := Peel.ofs_add_lt hlt hx₀n
  intro x hx q hq
  by_cases hxx : x = x₀ ∧ q = (bk G R j x₀).length
  · obtain ⟨rfl, rfl⟩ := hxx
    have hb1 : bk G R (j + 1) x₀ = bk G R j x₀ ++ [j] := by
      rw [bk_succ]; simp [hx₀]
    have hget : ∀ h' : (bk G R j x₀).length < (bk G R (j + 1) x₀).length,
        (bk G R (j + 1) x₀)[(bk G R j x₀).length] = j := by
      intro h'; simp [hb1]
    rw [hget hq, List.getElem?_set_self (by omega), List.getElem?_set_self (by omega)]
    exact ⟨rfl, rfl⟩
  · have hq' : q < (bk G R j x).length := by
      rw [bk_succ] at hq
      split_ifs at hq with h
      · simp only [List.length_append, List.length_singleton] at hq
        by_contra hc
        obtain rfl : x = x₀ := h.symm.trans hx₀.symm
        exact hxx ⟨rfl, by omega⟩
      · simpa using hq
    have hget : (bk G R (j + 1) x)[q] = (bk G R j x)[q] := by
      simp only [bk_succ]
      rw [List.getElem_append_left hq']
    have hne : Peel.ofs R x + q ≠ Peel.ofs R x₀ + (bk G R j x₀).length := by
      by_cases hxe : x = x₀
      · subst hxe; intro e; exact hxx ⟨rfl, by omega⟩
      · exact ofs_add_ne hxe (lt_of_lt_of_le hq' (length_bk_le hG hj.le x)) hlt
    rw [hget, List.getElem?_set_ne (Ne.symm hne), List.getElem?_set_ne (Ne.symm hne)]
    exact hB x hx q hq'

/-- **The walk along one kernel arc, storing.** -/
theorem storeRound_wp {t a j T I : ℕ} (hG : Peel.IsRowsOf G R)
    (hw : n + Peel.ofs R n + 2 < 2 ^ w) {F : ℕ → ℕ} {P J : List ℕ} {ρ : HState}
    (hE : WEnv t a n G R ρ) (hj : j < (arcs G R).length) (hjv : ρ.var (t + 1050) = j)
    (hTL : ρ.arr (a + 1005) = atab G R (fun h => h.1.fst.val))
    (hFS : ρ.arr (a + 1006) = atab G R (fun h => h.1.snd.val))
    (hpos : ρ.var (t + 1052) = T) (hTI : T + (interior G (arcs G R)[j]).length ≤ I)
    (hIw : I < 2 ^ w) (hV : ρ.arr (a + 1009) = tab I F)
    (hfill : ρ.arr (a + 1105) = tab n fun x => (bk G R j x).length)
    (hB : Buckets G R j P J) (hP : ρ.arr (a + 1106) = P) (hJ : ρ.arr (a + 1107) = J)
    (hPl : P.length = Peel.ofs R n) (hJl : J.length = Peel.ofs R n)
    (hH : (ρ.arr (a + 1108)).length = (arcs G R).length) :
    WP w (storeRound t a) (fun c ρ' =>
      c ≤ (((interior G (arcs G R)[j]).map Fin.val).map (cW R)).sum + 13 ∧
      ρ'.var (t + 1052) = T + (interior G (arcs G R)[j]).length ∧
      ρ'.arr (a + 1009) = tab I (fun p =>
        if T ≤ p ∧ p < T + (interior G (arcs G R)[j]).length then
          ((interior G (arcs G R)[j]).map Fin.val).getD (p - T) 0 else F p) ∧
      ρ'.arr (a + 1105) = tab n (fun x => (bk G R (j + 1) x).length) ∧
      Buckets G R (j + 1) (ρ'.arr (a + 1106)) (ρ'.arr (a + 1107)) ∧
      (ρ'.arr (a + 1106)).length = Peel.ofs R n ∧ (ρ'.arr (a + 1107)).length = Peel.ofs R n ∧
      ρ'.arr (a + 1108) = (ρ.arr (a + 1108)).set j (anum G R hdf j) ∧
      (∀ x, ¬ (t + 1052 ≤ x ∧ x < t + 1087) → ρ'.var x = ρ.var x) ∧
      (∀ B, B ≠ a + 1009 → B ≠ a + 1105 → B ≠ a + 1106 → B ≠ a + 1107 → B ≠ a + 1108 →
        ρ'.arr B = ρ.arr B) ∧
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
  rw [storeRound]
  wp_simp [hjv, hTLj, hFSj, hTLl, hFSl]
  refine ⟨hj, hj, ?_⟩
  set ρ₂ := (ρ.setVar (t + 1070) h.1.fst.val).setVar (t + 1071) h.1.snd.val with hρ₂
  obtain ⟨hN1, hN2, hint⟩ := arc_walk_facts h
  set N := (coreHE G).suppressLen h.1 with hN
  have hlen := length_interior h
  have hE₂ : WEnv t a n G R ρ₂ := ⟨by simp [hρ₂, hE.one], by simp [hρ₂, hE.zero],
    by simp [hρ₂, hE.two], by simp [hρ₂, hE.offs], by simpa [hρ₂] using hE.rows,
    by simp [hρ₂, hE.cd]⟩
  refine (walk_wp hG hw 2 (fun i ρ' =>
      (∀ x, ¬ (x = t + 1052 ∨ t + 1070 ≤ x ∧ x < t + 1087) → ρ'.var x = ρ₂.var x) ∧
      (∀ B, B ≠ a + 1009 → ρ'.arr B = ρ₂.arr B) ∧ ρ'.live = ρ₂.live ∧ ρ'.inp = ρ₂.inp ∧
      ρ'.out = ρ₂.out ∧ ρ'.tape = ρ₂.tape ∧ ρ'.head = ρ₂.head ∧ ρ'.var (t + 1052) = T + i ∧
      ρ'.arr (a + 1009) = tab I (fun p => if T ≤ p ∧ p < T + i then
        ((interior G h).map Fin.val).getD (p - T) 0 else F p)) h.1 N hN1 hN2
    (fun x hx => by simp only [storeAct, Stmt.Assigns, false_or] at hx; omega)
    (fun B hB => by simp only [storeAct, Stmt.Writes, or_false] at hB; omega)
    (fun i ρ' ρ'' ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ hv ha hl hi ho htp hhd =>
      ⟨fun x hx => by rw [hv x (by omega), q1 x hx], fun B hB => by rw [ha, q2 B hB],
        by rw [hl, q3], by rw [hi, q4], by rw [ho, q5], by rw [htp, q6], by rw [hhd, q7],
        by rw [hv _ (by omega), q8], by rw [ha, q9]⟩)
    (fun i hi ρ' ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ hE' _ hw' => ?_) hE₂
    (by simp [hρ₂]) (by simp [hρ₂])
    ⟨fun x _ => rfl, fun B _ => rfl, rfl, rfl, rfl, rfl, rfl, by simp [hρ₂, hpos],
      by simp only [hρ₂, HState.setVar_arr, hV]
         exact tab_congr fun p _ => by split_ifs <;> first | rfl | omega⟩).mono
      fun c ρ' ⟨hc, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩, hE', hpv, hhd⟩ => ?_
  · -- the action
    have hVl : (ρ'.arr (a + 1009)).length = I := by rw [q9, length_tab]
    rw [storeAct]
    wp_simp [hw', hE'.one, q8, hVl]
    refine ⟨by omega, by omega, le_rfl, fun x hx => ?_, fun B hB => ?_, q3, q4, q5, q6, q7,
      by ring, ?_⟩
    · split_ifs <;> first | omega | exact q1 x hx
    · simp only [hB, ↓reduceIte]; exact q2 B hB
    · rw [q9, set_tab]
      refine tab_congr fun p _ => ?_
      rw [Function.update_apply]
      have hgi : ((interior G h).map Fin.val).getD i 0 = ((coreHE G).arcSeq h.1 i).snd.val := by
        rw [hint]; simp [List.getElem?_range hi]
      split_ifs with e1 e2 e3 e3 <;> try omega
      · subst e1; rw [Nat.add_sub_cancel_left, hgi]
  · -- the bucket of the head
    have hpvf : ρ'.var (t + 1070) = anum G R pvf j := by rw [hpv, anum_of_lt _ hj]; rfl
    have hhdf : ρ'.var (t + 1071) = anum G R hdf j := by rw [hhd, anum_of_lt _ hj, hdf_eq]
    have hx₀ : anum G R hdf j < n := hdA_lt hj
    have hlt : (bk G R j (anum G R hdf j)).length < (R (anum G R hdf j)).length := by
      have := length_bk_le hG (show j + 1 ≤ (arcs G R).length by omega) (anum G R hdf j)
      rw [bk_succ] at this
      simpa using this
    have hpos' : Peel.ofs R (anum G R hdf j) + (bk G R j (anum G R hdf j)).length <
        Peel.ofs R n := Peel.ofs_add_lt hlt hx₀
    have a3 : ρ'.arr (a + 3) = tab (n + 1) (Peel.ofs R) := hE'.offs
    have a05 : ρ'.arr (a + 1105) = tab n fun x => (bk G R j x).length := by
      rw [q2 _ (by omega)]; simp [hρ₂, hfill]
    have a06 : ρ'.arr (a + 1106) = P := by rw [q2 _ (by omega)]; simp [hρ₂, hP]
    have a07 : ρ'.arr (a + 1107) = J := by rw [q2 _ (by omega)]; simp [hρ₂, hJ]
    have a08 : (ρ'.arr (a + 1108)).length = (arcs G R).length := by
      rw [q2 _ (by omega)]; simp [hρ₂, hH]
    have hjv' : ρ'.var (t + 1050) = j := by rw [q1 _ (by omega)]; simp [hρ₂, hjv]
    have hRl : (R (anum G R hdf j)).length ≤ Peel.ofs R n := by
      have := Peel.ofs_mono R (show anum G R hdf j + 1 ≤ n by omega)
      rw [Peel.ofs_succ] at this
      omega
    wp_simp [hpvf, hhdf, a3, a05, a06, a07, a08, hjv', hE'.one, getD_tab _ hx₀,
      getD_tab _ (show anum G R hdf j < n + 1 by omega), hPl, hJl]
    have hsum := sum_walk_eq h fun u => 2 + 11 * (R u).length + 15
    rw [← hN] at hsum
    have hcw : (((interior G h).map Fin.val).map (fun u => 2 + 11 * (R u).length + 15)).sum =
        (((interior G h).map Fin.val).map (cW R)).sum := by
      congr 1; exact List.map_congr_left fun u _ => by simp only [cW]; omega
    refine ⟨by simp; omega, by simpa using hx₀, by omega, hpos', hpos', by omega,
      by simpa using hx₀, hj, by omega, by rw [q8, hlen], ?_, ?_,
      buckets_succ hG hj hB hPl hJl, ?_, fun x hx => ?_, fun B b1 b2 b3 b4 b5 => ?_, ?_⟩
    · rw [q9, hlen]
    · rw [set_tab]
      refine tab_congr fun x _ => ?_
      rw [Function.update_apply, bk_succ]
      by_cases e : x = anum G R hdf j
      · subst e; simp
      · simp [e, Ne.symm e]
    · rw [q2 _ (by omega)]; simp [hρ₂]
    · simp only [show x ≠ t + 1054 by omega, show x ≠ t + 1055 by omega,
        show x ≠ t + 1053 by omega, ↓reduceIte]
      rw [q1 x (by omega), hρ₂]
      simp only [HState.setVar_apply]
      split_ifs <;> omega
    · simp only [b2, b3, b4, b5, ↓reduceIte]
      rw [q2 B b1, hρ₂]; simp
    · refine ⟨by rw [q3, hρ₂]; simp, by rw [q4, hρ₂]; simp, by rw [q5, hρ₂]; simp,
        by rw [q6, hρ₂]; simp, by rw [q7, hρ₂]; simp⟩

/-- The entries of the concatenation of the lists of internal vertices at the positions of the
list of the arc `j`. -/
theorem getD_flatten_ints {j p : ℕ} (hj : j < (arcs G R).length) (h1 : offs (ints G R) j ≤ p)
    (h2 : p < offs (ints G R) j + (interior G (arcs G R)[j]).length) :
    (ints G R).flatten.getD p 0 =
      ((interior G (arcs G R)[j]).map Fin.val).getD (p - offs (ints G R) j) 0 := by
  have hjl : j < (ints G R).length := by rw [length_ints]; exact hj
  have hget : (ints G R)[j] = (interior G (arcs G R)[j]).map Fin.val := by
    have := ints_getElem? (G := G) (R := R) hj
    rw [List.getElem?_eq_getElem hjl] at this
    exact Option.some.inj this
  have hk : p - offs (ints G R) j < ((ints G R)[j]).length := by rw [hget]; simp; omega
  have e := getElem?_flatten_offs (ints G R) hjl hk
  rw [show ((ints G R).map List.length).take j = ((ints G R).map List.length).take j from rfl,
    ← offs, show offs (ints G R) j + (p - offs (ints G R) j) = p by omega] at e
  rw [List.getD_eq_getElem?_getD, e, List.getD_eq_getElem?_getD, ← hget,
    List.getElem?_eq_getElem hk]

/-- **The lists of internal vertices, the buckets of the heads and the heads**, in at most
`22 · 2 m + 34 n + 16 A + 4` operations for `A` arcs. -/
theorem storePass_wp {t a : ℕ} (hG : Peel.IsRowsOf G R) (hw : 4 * n + Peel.ofs R n + 2 < 2 ^ w)
    {ρ : HState} (hE : WEnv t a n G R ρ) (hA : ρ.var (t + 1000) = (arcs G R).length)
    (hTL : ρ.arr (a + 1005) = atab G R (fun h => h.1.fst.val))
    (hFS : ρ.arr (a + 1006) = atab G R (fun h => h.1.snd.val))
    (hV : ρ.arr (a + 1009) = tab (ints G R).flatten.length fun _ => 0)
    (hfill : ρ.arr (a + 1105) = tab n fun _ => 0)
    (hP : ρ.arr (a + 1106) = tab (Peel.ofs R n) fun _ => 0)
    (hJ : ρ.arr (a + 1107) = tab (Peel.ofs R n) fun _ => 0)
    (hH : ρ.arr (a + 1108) = tab (arcs G R).length fun _ => 0) :
    WP w (storePass t a) (fun c ρ' =>
      c ≤ 22 * Peel.ofs R n + 34 * n + 16 * (arcs G R).length + 4 ∧
      ρ'.arr (a + 1009) = (ints G R).flatten ∧
      ρ'.arr (a + 1105) = tab n (fun x => (bk G R (arcs G R).length x).length) ∧
      Buckets G R (arcs G R).length (ρ'.arr (a + 1106)) (ρ'.arr (a + 1107)) ∧
      (ρ'.arr (a + 1106)).length = Peel.ofs R n ∧ (ρ'.arr (a + 1107)).length = Peel.ofs R n ∧
      ρ'.arr (a + 1108) = atab G R hdf) ρ := by
  have hAo : (arcs G R).length ≤ Peel.ofs R n := length_arcsBelow_le R n
  have hI := length_flatten_ints_le hG
  set I := (ints G R).flatten.length with hIdef
  rw [storePass]
  wp_simp []
  set ρ₁ := ρ.setVar (t + 1052) 0 with hρ₁
  refine forLoop_wp (arcs G R).length (fun j ρ' =>
      (∀ x, ¬ (t + 1050 ≤ x ∧ x < t + 1087) → ρ'.var x = ρ₁.var x) ∧
      (∀ B, B ≠ a + 1009 → B ≠ a + 1105 → B ≠ a + 1106 → B ≠ a + 1107 → B ≠ a + 1108 →
        ρ'.arr B = ρ₁.arr B) ∧
      ρ'.var (t + 1052) = offs (ints G R) j ∧
      ρ'.arr (a + 1009) = tab I (fun p => if p < offs (ints G R) j then
        (ints G R).flatten.getD p 0 else 0) ∧
      ρ'.arr (a + 1105) = tab n (fun x => (bk G R j x).length) ∧
      Buckets G R j (ρ'.arr (a + 1106)) (ρ'.arr (a + 1107)) ∧
      (ρ'.arr (a + 1106)).length = Peel.ofs R n ∧ (ρ'.arr (a + 1107)).length = Peel.ofs R n ∧
      ρ'.arr (a + 1108) = tab (arcs G R).length (fun q => if q < j then anum G R hdf q else 0))
    (fun j => (((ints G R)[j]?.getD []).map (cW R)).sum + 13)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [storeRound, walk, walkStep, scan, scanRound, storeAct, forLoop, Stmt.Assigns])
    (by simp [storeRound, walk, walkStep, scan, scanRound, storeAct, forLoop, Stmt.Assigns])
    (by simp [storeRound, walk, walkStep, scan, scanRound, storeAct, forLoop, Stmt.Assigns])
    (by simp [hρ₁, hA]) (by simp [hρ₁, hE.one]) (by omega)
    (fun k ρ' u ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ => ⟨fun x hx => by
      simp only [HState.setVar_apply]; split_ifs <;> first | omega | exact q1 x hx,
      q2, by simpa using q3, by simpa using q4, by simpa using q5, by simpa using q6,
      by simpa using q7, by simpa using q8, by simpa using q9⟩)
    (fun k ρ' u ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ => ⟨fun x hx => by
      simp only [HState.setVar_apply]; split_ifs <;> first | omega | exact q1 x hx,
      q2, by simpa using q3, by simpa using q4, by simpa using q5, by simpa using q6,
      by simpa using q7, by simpa using q8, by simpa using q9⟩)
    ⟨fun x _ => rfl, fun B _ _ _ _ _ => rfl, by simp [hρ₁, offs],
      by simp only [hρ₁, HState.setVar_arr, hV]; exact tab_congr fun p _ => by simp [offs],
      by simp [hρ₁, hfill, bk], by simpa [hρ₁, hP, hJ] using buckets_zero (G := G) (R := R) _ _,
      by simp [hρ₁, hP], by simp [hρ₁, hJ],
      by simp [hρ₁, hH]⟩
    (fun j ρ' hj ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ hjv _ _ => ?_)
    (fun c ρ' hc hP' _ _ _ _ => ?_)
  · have hE' : WEnv t a n G R ρ' :=
      ⟨by rw [q1 _ (by omega)]; simp [hρ₁, hE.one], by rw [q1 _ (by omega)]; simp [hρ₁, hE.zero],
        by rw [q1 _ (by omega)]; simp [hρ₁, hE.two],
        by rw [q2 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [hρ₁, hE.offs],
        by rw [q2 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
           simpa [hρ₁] using hE.rows,
        by rw [q2 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [hρ₁, hE.cd]⟩
    have hlen : len (ints G R) j = (interior G (arcs G R)[j]).length := by
      simp [len, List.getD_eq_getElem?_getD, ints_getElem? hj]
    have hsucc := offs_succ (ls := ints G R) (by rw [length_ints]; exact hj)
    have hT : offs (ints G R) (j + 1) ≤ I := offs_le_total
    refine (storeRound_wp (T := offs (ints G R) j) (I := I) hG (by omega) hE' hj hjv
      (by rw [q2 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [hρ₁, hTL])
      (by rw [q2 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [hρ₁, hFS])
      q3 (by omega) (by omega) q4 q5 q6 rfl rfl q7 q8 (by rw [q9, length_tab])).mono
      fun c ρ'' ⟨hc, h52, h09, h05, hB', h06, h07, h08, hvar, harr, _⟩ => ⟨?_, ?_⟩
    · rw [ints_getElem? hj, Option.getD_some]; exact hc
    refine ⟨fun x hx => by rw [hvar x (by omega), q1 x hx],
      fun B b1 b2 b3 b4 b5 => by rw [harr B b1 b2 b3 b4 b5, q2 B b1 b2 b3 b4 b5],
      by rw [h52, hsucc, hlen], ?_, h05, hB', h06, h07, ?_⟩
    · rw [h09]
      refine tab_congr fun p _ => ?_
      rw [hsucc, hlen]
      split_ifs with e1 e2 e3 <;> try omega
      · rw [getD_flatten_ints hj e1.1 e1.2]
    · rw [h08, q9, set_tab]
      refine tab_congr fun q _ => ?_
      rw [Function.update_apply]
      split_ifs <;> first | rfl | omega | (subst_vars; rfl)
  · obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hP'
    have hs := sum_range_getD_flatten (cW R) (ints G R)
    rw [length_ints] at hs
    have hsl := sum_ints_le hG (cW R)
    have hsW : ∑ v ∈ range n, cW R v = 11 * Peel.ofs R n + 17 * n := by
      rw [show (fun v => cW R v) = fun v => 11 * (R v).length + 17 from rfl, sum_add_distrib,
        ← mul_sum, Peel.ofs]
      simp [mul_comm]
    have hs3 : ∑ j ∈ range (arcs G R).length,
        ((((ints G R)[j]?.getD []).map (cW R)).sum + 13 + 3) =
          ((ints G R).flatten.map (cW R)).sum + 16 * (arcs G R).length := by
      rw [sum_add_distrib, sum_add_distrib, hs]
      simp
      ring
    have hoA : offs (ints G R) (arcs G R).length = I := by
      rw [← length_ints, offs_length]
    refine ⟨by omega, ?_, q5, q6, q7, q8, ?_⟩
    · rw [q4, hoA]
      refine (tab_congr fun p hp => ?_).trans (eq_tab rfl).symm
      simp [hp, List.getD_eq_getElem?_getD]
    · rw [q9, atab_eq_tab]
      refine tab_congr fun q hq => ?_
      simp only [hq, ↓reduceIte]
      rw [anum, atab]

end Decompose

end GraphLinear.KernelMachine
