import GraphLinear.KernelMachine.DecomposeStore
import GraphLinear.Driver.Copy

/-!
# The decomposition on the machine: the opposite arcs

The opposite arc of the arc `j` is the arc whose head is the tail `x` of `j` and whose last
vertex is the first vertex of `j` (`opp_facts`); it lies in the bucket of `x`. `oppPass t a`
runs through the vertices `x`: it first marks, in the array `a + 1109` indexed by vertices, the
arc index of every entry of the bucket of `x` at its last vertex (`oppMark`; the last vertices
of a bucket are distinct, `eq_of_hdA_pvA`), then reads, for every arc `j` with tail `x` (the
indices `koff x, …, koff (x + 1) - 1`), the mark at its first vertex (array `a + 1006`) and
writes it into the array of opposite arcs `a + 1007` (`oppArcs`). The pass costs `O(n + m)`
(`oppPass_wp`). Variables `t + 1120, …, t + 1137`.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Machine Decomp HEGraph Kernel Routines

namespace Decompose

variable {w : ℕ}

/-- The marks of the bucket of the vertex `x` (variable `t + 1120`). -/
def oppMark (t a : ℕ) : Stmt :=
  .seq (.load (t + 1122) (a + 3) (t + 1120)) <|
    .seq (.load (t + 1123) (a + 1105) (t + 1120)) <|
    forLoop (t + 1124) (t + 1123) (t + 1125) (t + 4)
      (.seq (.alu .add (t + 1126) (t + 1122) (t + 1124)) <|
        .seq (.load (t + 1127) (a + 1106) (t + 1126)) <|
        .seq (.load (t + 1128) (a + 1107) (t + 1126)) (.store (a + 1109) (t + 1127) (t + 1128)))

/-- The opposite arcs of the arcs with tail `x`. -/
def oppArcs (t a : ℕ) : Stmt :=
  .seq (.load (t + 1129) (a + 1004) (t + 1120)) <|
    .seq (.alu .add (t + 1130) (t + 1120) (t + 4)) <|
    .seq (.load (t + 1131) (a + 1004) (t + 1130)) <|
    .seq (.alu .sub (t + 1132) (t + 1131) (t + 1129)) <|
    forLoop (t + 1133) (t + 1132) (t + 1134) (t + 4)
      (.seq (.alu .add (t + 1135) (t + 1129) (t + 1133)) <|
        .seq (.load (t + 1136) (a + 1006) (t + 1135)) <|
        .seq (.load (t + 1137) (a + 1109) (t + 1136)) (.store (a + 1007) (t + 1135) (t + 1137)))

/-- **The opposite arcs.** -/
def oppPass (t a : ℕ) : Stmt :=
  forLoop (t + 1120) t (t + 1121) (t + 4) (.seq (oppMark t a) (oppArcs t a))

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- The arcs with indices from `koff x` to `koff (x + 1) - 1` have the tail `x`. -/
theorem anum_tl_of_koff {x j : ℕ} (hx : x < n) (h1 : koff G R x ≤ j)
    (h2 : j < koff G R (x + 1)) :
    j < (arcs G R).length ∧ anum G R (fun h => h.1.fst.val) j = x := by
  have hsucc : koff G R (x + 1) = koff G R x + ((R x).filterMap (arc? G x)).length := by
    rw [koff_eq_length, koff_eq_length, arcsBelow_succ, List.length_append]
  have hc : j - koff G R x < ((R x).filterMap (arc? G x)).length := by omega
  have e := arcs_getElem?_koff (G := G) (R := R) hx hc
  rw [show koff G R x + (j - koff G R x) = j by omega] at e
  have hjA : j < (arcs G R).length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem hc] at e
    exact absurd e (by simp)
  refine ⟨hjA, ?_⟩
  rw [anum_of_lt _ hjA]
  have hm : (arcs G R)[j] ∈ (R x).filterMap (arc? G x) := by
    rw [List.getElem?_eq_getElem hjA] at e
    exact List.mem_of_getElem? e.symm
  obtain ⟨y, -, hy⟩ := List.mem_filterMap.1 hm
  exact ((arc?_eq_some_iff G).1 hy).1

variable (R) in
/-- The index of the opposite arc. -/
noncomputable abbrev oppf (h : KHalf G) : ℕ := arcIdx G R ((kernel G).opp h)

/-- The entries of a bucket are arcs with the given head. -/
theorem bk_getElem {j x q : ℕ} (hq : q < (bk G R j x).length) :
    (bk G R j x)[q] < j ∧ anum G R hdf (bk G R j x)[q] = x := by
  have hm := List.getElem_mem hq
  simp only [bk, List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
  exact hm

/-- The last vertices of the entries of a bucket are distinct. -/
theorem bk_pvf_inj (hG : Peel.IsRowsOf G R) {x q q' : ℕ}
    (hq : q < (bk G R (arcs G R).length x).length)
    (hq' : q' < (bk G R (arcs G R).length x).length)
    (e : anum G R pvf (bk G R (arcs G R).length x)[q] =
      anum G R pvf (bk G R (arcs G R).length x)[q']) : q = q' := by
  obtain ⟨l, hx⟩ := bk_getElem hq
  obtain ⟨l', hx'⟩ := bk_getElem hq'
  have := eq_of_hdA_pvA hG l l' (hx.trans hx'.symm) e
  have hnd : (bk G R (arcs G R).length x).Nodup := List.nodup_range.filter _
  exact (hnd.getElem_inj_iff).1 this

/-- The last vertices of the kernel arcs are vertices. -/
theorem anum_pvf_lt {j : ℕ} (hj : j < (arcs G R).length) : anum G R pvf j < n := by
  rw [anum_of_lt _ hj]; exact Fin.isLt _

/-- **The marks of a bucket.** -/
theorem oppMark_wp {t a x : ℕ} (hG : Peel.IsRowsOf G R) (hw : n + Peel.ofs R n + 2 < 2 ^ w)
    {ρ : HState} (hx : x < n) (hxv : ρ.var (t + 1120) = x) (h1 : ρ.var (t + 4) = 1)
    (hofs : ρ.arr (a + 3) = tab (n + 1) (Peel.ofs R))
    (hfill : ρ.arr (a + 1105) = tab n fun y => (bk G R (arcs G R).length y).length)
    (hB : Buckets G R (arcs G R).length (ρ.arr (a + 1106)) (ρ.arr (a + 1107)))
    (hPl : (ρ.arr (a + 1106)).length = Peel.ofs R n)
    (hJl : (ρ.arr (a + 1107)).length = Peel.ofs R n) (hM : (ρ.arr (a + 1109)).length = n) :
    WP w (oppMark t a) (fun c ρ' => c ≤ 7 * (R x).length + 5 ∧
      (∀ q (hq : q < (bk G R (arcs G R).length x).length),
        (ρ'.arr (a + 1109))[anum G R pvf (bk G R (arcs G R).length x)[q]]?.getD 0 =
          (bk G R (arcs G R).length x)[q]) ∧
      (ρ'.arr (a + 1109)).length = n) ρ := by
  set A := (arcs G R).length with hAdef
  set bx := bk G R A x with hbx
  have hbl : bx.length ≤ (R x).length := length_bk_le hG le_rfl x
  have hAo : A ≤ Peel.ofs R n := length_arcsBelow_le R n
  have hRl : (R x).length ≤ Peel.ofs R n := by
    have := Peel.ofs_mono R (show x + 1 ≤ n by omega)
    rw [Peel.ofs_succ] at this
    omega
  rw [oppMark]
  wp_simp [hxv, hofs, hfill, getD_tab _ hx, getD_tab _ (show x < n + 1 by omega)]
  refine ⟨by simp; omega, by simpa using hx, ?_⟩
  set ρ₁ := (ρ.setVar (t + 1122) (Peel.ofs R x)).setVar (t + 1123) bx.length with hρ₁
  refine forLoop_wp_const bx.length (fun k ρ' => ρ'.var (t + 1122) = Peel.ofs R x ∧
      ρ'.arr (a + 1106) = ρ.arr (a + 1106) ∧ ρ'.arr (a + 1107) = ρ.arr (a + 1107) ∧
      (ρ'.arr (a + 1109)).length = n ∧
      ∀ q (hq : q < bx.length), q < k → (ρ'.arr (a + 1109))[anum G R pvf bx[q]]?.getD 0 = bx[q])
    4 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    (by simp [hρ₁]) (by simp [hρ₁, h1]) (by omega)
    (fun k ρ' v h => by simpa using h) (fun k ρ' v h => by simpa using h)
    ⟨by simp [hρ₁], by simp [hρ₁], by simp [hρ₁], by simp [hρ₁, hM],
      fun q _ h => absurd h (by omega)⟩
    (fun k ρ' hk ⟨q0, qP, qJ, qM, qm⟩ hi _ _ => ?_)
    (fun c ρ' hc ⟨_, _, _, qM, qm⟩ _ _ _ _ => ⟨by omega, fun q hq => qm q hq hq, qM⟩)
  have hpos : Peel.ofs R x + k < Peel.ofs R n := Peel.ofs_add_lt (by omega) hx
  obtain ⟨hPk, hJk⟩ := hB x hx k hk
  obtain ⟨hkA, -⟩ := bk_getElem hk
  have hpv := anum_pvf_lt (G := G) (R := R) (show bx[k] < A by exact hkA)
  wp_simp [hi, q0, qP, qJ, hPk, hJk, hPl, hJl, qM]
  refine ⟨by omega, hpos, hpos, hpv, le_rfl, fun q hq hqk => ?_⟩
  simp only [← hbx]
  rw [List.getElem?_set]
  by_cases e : anum G R pvf bx[k] = anum G R pvf bx[q]
  · have := bk_pvf_inj hG hk hq e
    subst this
    simp [e, qM, hpv]
  · simp only [e, ↓reduceIte]
    exact qm q hq (by
      rcases Nat.lt_or_ge q k with h | h
      · exact h
      · exfalso
        obtain rfl : q = k := by omega
        exact e rfl)

/-- The opposite arc of an arc with tail `x` lies in the bucket of `x`, at the first vertex of
the arc. -/
theorem mem_bk_opp (hG : Peel.IsRowsOf G R) {j x : ℕ} (hj : j < (arcs G R).length)
    (hx : anum G R (fun h => h.1.fst.val) j = x) :
    ∃ q, ∃ hq : q < (bk G R (arcs G R).length x).length,
      (bk G R (arcs G R).length x)[q] = anum G R (oppf R) j ∧
      anum G R pvf (anum G R (oppf R) j) = anum G R (fun h => h.1.snd.val) j := by
  subst hx
  obtain ⟨hl, hhd, hpv⟩ := opp_facts hG hj
  have hm : anum G R (oppf R) j ∈ bk G R (arcs G R).length (anum G R (fun h => h.1.fst.val) j) := by
    simp only [bk, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hl, hhd⟩
  obtain ⟨q, hq, e⟩ := List.mem_iff_getElem.1 hm
  exact ⟨q, hq, e, hpv⟩

/-- The first vertices of the kernel arcs are vertices. -/
theorem anum_snd_lt {j : ℕ} (hj : j < (arcs G R).length) :
    anum G R (fun h => h.1.snd.val) j < n := by
  rw [anum_of_lt _ hj]; exact Fin.isLt _

/-- The offsets of the kernel incidence lists grow. -/
theorem koff_mono : Monotone (koff G R) := fun _ _ h => by
  rw [koff_eq_length, koff_eq_length]
  exact (arcsBelow_prefix h).length_le

/-- **The opposite arcs of the arcs with tail `x`.** -/
theorem oppArcs_wp {t a x : ℕ} (hG : Peel.IsRowsOf G R) (hw : n + Peel.ofs R n + 2 < 2 ^ w)
    {ρ : HState} (hx : x < n) (hxv : ρ.var (t + 1120) = x) (h1 : ρ.var (t + 4) = 1)
    (hko : ρ.arr (a + 1004) = tab (n + 1) (koff G R))
    (hFS : ρ.arr (a + 1006) = atab G R (fun h => h.1.snd.val))
    (hM : (ρ.arr (a + 1109)).length = n)
    (hmark : ∀ q (hq : q < (bk G R (arcs G R).length x).length),
      (ρ.arr (a + 1109))[anum G R pvf (bk G R (arcs G R).length x)[q]]?.getD 0 =
        (bk G R (arcs G R).length x)[q])
    (hO : ρ.arr (a + 1007) =
      tab (arcs G R).length fun j => if j < koff G R x then anum G R (oppf R) j else 0) :
    WP w (oppArcs t a) (fun c ρ' => c ≤ 7 * (koff G R (x + 1) - koff G R x) + 7 ∧
      ρ'.arr (a + 1007) =
        tab (arcs G R).length fun j =>
          if j < koff G R (x + 1) then anum G R (oppf R) j else 0) ρ := by
  set A := (arcs G R).length with hAdef
  have hAo : A ≤ Peel.ofs R n := length_arcsBelow_le R n
  have hk1 : koff G R (x + 1) ≤ A := koff_le (by omega)
  have hkx : koff G R x ≤ koff G R (x + 1) := koff_mono (by omega)
  have hFSl : (ρ.arr (a + 1006)).length = A := by simp [hFS, atab, hAdef]
  rw [oppArcs]
  wp_simp [hxv, hko, h1, getD_tab _ (show x < n + 1 by omega),
    getD_tab _ (show x + 1 < n + 1 by omega)]
  refine ⟨by simp; omega, by omega, by simp; omega, by omega, ?_⟩
  set ρ₁ := ((((ρ.setVar (t + 1129) (koff G R x)).setVar (t + 1130) (x + 1)).setVar (t + 1131)
    (koff G R (x + 1))).setVar (t + 1132) (koff G R (x + 1) - koff G R x)) with hρ₁
  refine forLoop_wp_const (koff G R (x + 1) - koff G R x) (fun k ρ' =>
      ρ'.var (t + 1129) = koff G R x ∧ ρ'.arr (a + 1006) = ρ.arr (a + 1006) ∧
      ρ'.arr (a + 1109) = ρ.arr (a + 1109) ∧
      ρ'.arr (a + 1007) = tab A fun j => if j < koff G R x + k then anum G R (oppf R) j else 0)
    4 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    (by simp [hρ₁]) (by simp [hρ₁, h1]) (by omega)
    (fun k ρ' v h => by simpa using h) (fun k ρ' v h => by simpa using h)
    ⟨by simp [hρ₁], by simp [hρ₁], by simp [hρ₁], by simp [hρ₁, hO]⟩
    (fun k ρ' hk ⟨q0, q6, q9, q7⟩ hi _ _ => ?_)
    (fun c ρ' hc ⟨_, _, _, q7⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · obtain ⟨hjA, htl⟩ := anum_tl_of_koff (G := G) (R := R) hx (j := koff G R x + k) (by omega)
      (by omega)
    obtain ⟨q, hq, hbq, hpv⟩ := mem_bk_opp hG hjA htl
    have hmq := hmark q hq
    rw [hbq, hpv] at hmq
    have hy := anum_snd_lt (G := G) (R := R) hjA
    have h06 : (ρ'.arr (a + 1006))[koff G R x + k]?.getD 0 =
        anum G R (fun h => h.1.snd.val) (koff G R x + k) := by
      rw [q6, hFS]; rfl
    have h07l : (ρ'.arr (a + 1007)).length = A := by rw [q7, length_tab]
    wp_simp [hi, q0, q9, h06, hmq, hFSl, hM, h07l]
    refine ⟨by omega, by rw [q6, hFSl]; omega, hy, hjA, le_rfl, q6, ?_⟩
    rw [q7, set_tab]
    refine tab_congr fun j _ => ?_
    rw [Function.update_apply]
    split_ifs <;> first | rfl | omega | (subst_vars; rfl)
  · rw [q7]
    refine tab_congr fun j _ => ?_
    rw [show koff G R x + (koff G R (x + 1) - koff G R x) = koff G R (x + 1) by omega]

/-- **The opposite arcs**, in at most `7 · 2 m + 7 A + 15 n + 3` operations for `A` arcs. -/
theorem oppPass_wp {t a : ℕ} (hG : Peel.IsRowsOf G R) (hw : n + Peel.ofs R n + 2 < 2 ^ w)
    {ρ : HState} (hn : ρ.var t = n) (h1 : ρ.var (t + 4) = 1)
    (hofs : ρ.arr (a + 3) = tab (n + 1) (Peel.ofs R))
    (hko : ρ.arr (a + 1004) = tab (n + 1) (koff G R))
    (hFS : ρ.arr (a + 1006) = atab G R (fun h => h.1.snd.val))
    (hfill : ρ.arr (a + 1105) = tab n fun y => (bk G R (arcs G R).length y).length)
    (hB : Buckets G R (arcs G R).length (ρ.arr (a + 1106)) (ρ.arr (a + 1107)))
    (hPl : (ρ.arr (a + 1106)).length = Peel.ofs R n)
    (hJl : (ρ.arr (a + 1107)).length = Peel.ofs R n) (hM : (ρ.arr (a + 1109)).length = n)
    (hO : ρ.arr (a + 1007) = tab (arcs G R).length fun _ => 0) :
    WP w (oppPass t a) (fun c ρ' =>
      c ≤ 7 * Peel.ofs R n + 7 * (arcs G R).length + 15 * n + 3 ∧
      ρ'.arr (a + 1007) = atab G R (oppf R)) ρ := by
  set A := (arcs G R).length with hAdef
  refine forLoop_wp n (fun x ρ' => ρ'.arr (a + 3) = ρ.arr (a + 3) ∧
      ρ'.arr (a + 1004) = ρ.arr (a + 1004) ∧ ρ'.arr (a + 1006) = ρ.arr (a + 1006) ∧
      ρ'.arr (a + 1105) = ρ.arr (a + 1105) ∧ ρ'.arr (a + 1106) = ρ.arr (a + 1106) ∧
      ρ'.arr (a + 1107) = ρ.arr (a + 1107) ∧ (ρ'.arr (a + 1109)).length = n ∧
      ρ'.arr (a + 1007) = tab A fun j => if j < koff G R x then anum G R (oppf R) j else 0)
    (fun x => 7 * (R x).length + 7 * (koff G R (x + 1) - koff G R x) + 12)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [oppMark, oppArcs, forLoop, Stmt.Assigns])
    (by simp [oppMark, oppArcs, forLoop, Stmt.Assigns])
    (by simp [oppMark, oppArcs, forLoop, Stmt.Assigns]) hn h1 (by omega)
    (fun k ρ' v h => by simpa using h) (fun k ρ' v h => by simpa using h)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hM, by rw [hO]; exact tab_congr fun j _ => by simp [koff]⟩
    (fun x ρ' hx ⟨q3, q4, q6, q5, qP, qJ, qM, q7⟩ hxv _ hone => ?_)
    (fun c ρ' hc ⟨_, _, _, _, _, _, _, q7⟩ _ _ _ _ => ⟨?_, ?_⟩)
  · rw [wp_seq]
    refine ((oppMark_wp (x := x) hG hw hx hxv hone (by rw [q3, hofs]) (by rw [q5, hfill])
      (by rw [qP, qJ]; exact hB) (by rw [qP, hPl]) (by rw [qJ, hJl]) qM).frame').mono
      fun c ρ₂ ⟨⟨hc, hmark, hM'⟩, hfr⟩ => ?_
    have hW : ∀ B, B ≠ a + 1109 → ρ₂.arr B = ρ'.arr B := fun B hB =>
      hfr.arr B (by simp [oppMark, forLoop, Stmt.Writes]; omega)
    have hxv' : ρ₂.var (t + 1120) = x := by
      rw [hfr.var _ (by simp [oppMark, forLoop, Stmt.Assigns])]; exact hxv
    have hone' : ρ₂.var (t + 4) = 1 := by
      rw [hfr.var _ (by simp [oppMark, forLoop, Stmt.Assigns])]; exact hone
    refine ((oppArcs_wp (x := x) hG hw hx hxv' hone' (by rw [hW _ (by omega), q4, hko])
      (by rw [hW _ (by omega), q6, hFS]) hM' hmark (by rw [hW _ (by omega), q7])).frame').mono
      fun c' ρ₃ ⟨⟨hc', h7⟩, hfr'⟩ => ?_
    have hW' : ∀ B, B ≠ a + 1007 → ρ₃.arr B = ρ₂.arr B := fun B hB =>
      hfr'.arr B (by simp [oppArcs, forLoop, Stmt.Writes]; omega)
    refine ⟨by omega, by rw [hW' _ (by omega), hW _ (by omega), q3],
      by rw [hW' _ (by omega), hW _ (by omega), q4], by rw [hW' _ (by omega), hW _ (by omega), q6],
      by rw [hW' _ (by omega), hW _ (by omega), q5], by rw [hW' _ (by omega), hW _ (by omega), qP],
      by rw [hW' _ (by omega), hW _ (by omega), qJ], by rw [hW' _ (by omega), hM'], h7⟩
  · have hmono := koff_mono (G := G) (R := R)
    have hs := Finset.sum_range_tsub hmono n
    have hk0 : koff G R 0 = 0 := by simp [koff]
    have hkn : koff G R n = A := by rw [koff_eq_length, ← arcs_eq_arcsBelow]
    have hsum : ∑ x ∈ range n, (7 * (R x).length + 7 * (koff G R (x + 1) - koff G R x) + 12 + 3)
        = 7 * Peel.ofs R n + 7 * (koff G R n - koff G R 0) + 15 * n := by
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hs, Peel.ofs]
      simp only [sum_const, card_range, smul_eq_mul]
      ring
    omega
  · rw [q7, atab_eq_tab]
    refine tab_congr fun q hq => ?_
    have hkn : koff G R n = A := by rw [koff_eq_length, ← arcs_eq_arcsBelow]
    simp only [hkn, hq, ↓reduceIte]
    rw [anum, atab]

end Decompose

end GraphLinear.KernelMachine
