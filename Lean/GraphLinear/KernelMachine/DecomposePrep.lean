import GraphLinear.KernelMachine.DecomposeArcs
import GraphLinear.KernelMachine.DecomposeDeco
import GraphLinear.Structured.ForLoop

/-!
# The decomposition on the machine: the tables of the vertices

After the peeling, three passes over the vertices fill the tables of the vertices.

* `dparPass t a` runs through the removal list `d` (array `a + 1103`, its length in the variable
  `t + 1103`) backwards and writes the decoration parent of each removed vertex into the array
  `a + 1002`: its attachment (array `a + 1102`) when the attached vertex lies in the core or
  has a parent itself (`dparOf_step`). It computes the table of `dparOf` (`dparPass_wp`).
* `kindPass t a` writes `kind0` of the core degree and the decoration parent into the array of
  kinds `a + 1003` (`kindPass_wp`); the internal vertices of the suppressed paths are marked
  later.
* `koffPass t a` writes the prefix sums of the core degrees of the branch vertices, the
  offsets `koff` of the kernel incidence lists, into the array `a + 1004` and the number of
  kernel arcs into the variable `t + 1000` (`koffPass_wp`).

They read the constants one, zero, two and four in the variables `t + 4`, `t + 1003`,
`t + 1004`, `t + 1008`, the core degrees in the array `a + 1000` and the branch flags in the
array `a + 1001`, and use the variables `t + 1150, …, t + 1173`.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Machine Decomp HEGraph Kernel Routines

namespace Decompose

variable {w : ℕ}

/-! ### The decoration parents -/

/-- One round of the backward pass over the removal list: the vertex `v = d[L - 1 - i]` gets
its attachment `p` as parent when `p ≠ 0` and the attached vertex `p - 1` lies in the core or
has a parent. -/
def dparRound (t a : ℕ) : Stmt :=
  .seq (.alu .sub (t + 1152) (t + 1103) (t + 1150)) <|
    .seq (.alu .sub (t + 1152) (t + 1152) (t + 4)) <|
    .seq (.load (t + 1153) (a + 1103) (t + 1152)) <|
    .seq (.load (t + 1154) (a + 1102) (t + 1153)) <|
    .ite (t + 1154)
      (.seq (.alu .sub (t + 1155) (t + 1154) (t + 4)) <|
        .seq (.load (t + 1156) (a + 1000) (t + 1155)) <|
        .seq (.load (t + 1157) (a + 1002) (t + 1155)) <|
        .seq (.alu .add (t + 1158) (t + 1156) (t + 1157)) <|
        .ite (t + 1158) (.store (a + 1002) (t + 1153) (t + 1154)) .skip)
      .skip

/-- **The decoration parents**, by a backward pass over the removal list. -/
def dparPass (t a : ℕ) : Stmt := forLoop (t + 1150) (t + 1103) (t + 1151) (t + 4) (dparRound t a)

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ} {d : List ℕ}
  {par : ℕ → ℕ}

/-- The suffixes of a list grow by one entry at a time. -/
theorem mem_drop_pred {x : ℕ} {i : ℕ} (hi : i < d.length) :
    x ∈ d.drop i ↔ x = d[i] ∨ x ∈ d.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.mem_cons]

/-- The values of `dparOf` are at most `n`. -/
theorem dparOf_le (hG : Peel.IsRowsOf G R) (hp : Peel.ParOK R d par) (v : Fin n) :
    dparOf par (ext0 (coreDeg G)) n v ≤ n := by
  unfold dparOf
  split_ifs
  · by_cases h0 : par v.val = 0
    · omega
    · obtain ⟨u, hu⟩ := Peel.exists_parent hG hp h0
      have : par v.val = u.val + 1 := hu
      have := u.2
      omega
  · omega

/-- **The decoration parents** from the attachments, in at most `16 L + 3` operations for a
removal list of length `L`. -/
theorem dparPass_wp {t a : ℕ} (hG : Peel.IsRowsOf G R) (hd : Peel.IsMaxPeel n R 2 d)
    (hp : Peel.ParOK R d par) (hw : 2 * n + 2 < 2 ^ w) {ρ : HState}
    (h1 : ρ.var (t + 4) = 1) (hL : ρ.var (t + 1103) = d.length)
    (hq : (ρ.arr (a + 1103)).take d.length = d) (hpar : ρ.arr (a + 1102) = tab n par)
    (hcd : ρ.arr (a + 1000) = tab n (ext0 (coreDeg G)))
    (hdp : ρ.arr (a + 1002) = tab n fun _ => 0) :
    WP w (dparPass t a) (fun c ρ' => c ≤ 16 * d.length + 3 ∧
      ρ'.arr (a + 1002) = tab n (dparOf par (ext0 (coreDeg G)) n)) ρ := by
  have hdl := length_le_of_isMaxPeel hd
  set L := d.length with hLd
  refine forLoop_wp_const L (fun k ρ' => ρ'.arr (a + 1103) = ρ.arr (a + 1103) ∧
      ρ'.arr (a + 1102) = ρ.arr (a + 1102) ∧ ρ'.arr (a + 1000) = ρ.arr (a + 1000) ∧
      ρ'.arr (a + 1002) = tab n fun x =>
        if x ∈ d.drop (L - k) then dparOf par (ext0 (coreDeg G)) n x else 0) 13
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [dparRound, Stmt.Assigns]) (by simp [dparRound, Stmt.Assigns])
    (by simp [dparRound, Stmt.Assigns]) hL h1 (by omega)
    (fun k ρ' v h => by simpa using h) (fun k ρ' v h => by simpa using h)
    ⟨rfl, rfl, rfl, by rw [hdp, Nat.sub_zero, List.drop_length]; simp⟩
    (fun k ρ' hk ⟨q1, q2, q3, q4⟩ hi hlim hone => ?_)
    (fun c ρ' hc ⟨_, _, _, q4⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · -- one round
    set i := L - k - 1 with hidef
    have hiL : i < L := by omega
    have hvn : d[i] < n := hd.lt _ (List.getElem_mem hiL)
    have hqi : (ρ'.arr (a + 1103))[i]?.getD 0 = d[i] := by
      rw [q1, ← List.getElem?_take_of_lt (show i < L by omega), hq]
      simp [List.getElem?_eq_getElem hiL]
    have hql : i < (ρ'.arr (a + 1103)).length := by
      have := congrArg List.length hq
      rw [List.length_take] at this
      rw [q1]; omega
    have hpl : (ρ'.arr (a + 1102)).length = n := by rw [q2, hpar, length_tab]
    have hpv : (ρ'.arr (a + 1102))[d[i]]?.getD 0 = par d[i] := by rw [q2, hpar, getD_tab _ hvn]
    have hdl' : (ρ'.arr (a + 1002)).length = n := by rw [q4, length_tab]
    have hcl : (ρ'.arr (a + 1000)).length = n := by rw [q3, hcd, length_tab]
    have hstep := dparOf_step hG hd hp hiL
    have hdrop : ∀ x, x ∈ d.drop (L - (k + 1)) ↔ x = d[i] ∨ x ∈ d.drop (L - k) := by
      intro x
      rw [show L - (k + 1) = i by omega, mem_drop_pred hiL, show i + 1 = L - k by omega]
    have hnot : d[i] ∉ d.drop (L - k) := by
      rw [show L - k = i + 1 by omega]
      intro hm
      obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hm
      rw [List.getElem_drop] at e
      have := (hd.nodup.getElem_inj_iff).1 e
      omega
    rw [dparRound]
    wp_simp [hi, hlim, hone, hpl, hdl', hcl]
    simp only [← hidef, hqi, hpv]
    refine ⟨by omega, by omega, hql, hvn, ?_⟩
    by_cases hp0 : par d[i] = 0
    · simp only [hp0, ↓reduceIte]
      refine ⟨by omega, q1, q2, q3, ?_⟩
      rw [q4]
      refine tab_congr fun x _ => ?_
      by_cases hx : x = d[i]
      · subst hx
        rw [hstep]
        simp [hnot, hp0]
      · simp [hdrop, hx]
    · obtain ⟨u, hu⟩ := Peel.exists_parent hG hp (v := ⟨d[i], hvn⟩) hp0
      have hpu : par d[i] = u.val + 1 := hu
      have hcu : (ρ'.arr (a + 1000))[u.val]?.getD 0 = ext0 (coreDeg G) u.val := by
        rw [q3, hcd, getD_tab _ u.2]
      have hdu : (ρ'.arr (a + 1002))[u.val]?.getD 0 =
          if u.val ∈ d.drop (L - k) then dparOf par (ext0 (coreDeg G)) n u.val else 0 := by
        rw [q4, getD_tab _ u.2]
      have hcle : ext0 (coreDeg G) u.val ≤ n := by
        rw [ext0_val]
        exact ((coreGraph G).degree_lt_card_verts u).le.trans (by simp)
      have hdle : dparOf par (ext0 (coreDeg G)) n u.val ≤ n := dparOf_le hG hp u
      simp only [hpu, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hcu, hdu]
      refine ⟨by omega, u.2, u.2, ?_⟩
      have hw' : ext0 (coreDeg G) u.val +
          (if u.val ∈ d.drop (L - k) then dparOf par (ext0 (coreDeg G)) n u.val else 0) <
            2 ^ w := by split_ifs <;> omega
      refine ⟨hw', ?_⟩
      have hval : dparOf par (ext0 (coreDeg G)) n d[i] =
          if ext0 (coreDeg G) u.val +
            (if u.val ∈ d.drop (L - k) then dparOf par (ext0 (coreDeg G)) n u.val else 0) = 0
          then 0 else par d[i] := by
        rw [hstep, hpu, Nat.add_sub_cancel, show i + 1 = L - k by omega]
        by_cases h1 : ext0 (coreDeg G) u.val = 0 <;>
          by_cases h2 : u.val ∈ d.drop (L - k) <;>
          by_cases h3 : dparOf par (ext0 (coreDeg G)) n u.val = 0 <;> simp [h1, h2, h3]
      by_cases hs : ext0 (coreDeg G) u.val +
          (if u.val ∈ d.drop (L - k) then dparOf par (ext0 (coreDeg G)) n u.val else 0) = 0
      · simp only [hs, ↓reduceIte]
        refine ⟨by omega, q1, q2, q3, ?_⟩
        rw [q4]
        refine tab_congr fun x _ => ?_
        by_cases hx : x = d[i]
        · subst hx
          simp [hnot, hval, hs]
        · simp [hdrop, hx]
      · simp only [hs, ↓reduceIte]
        refine ⟨hvn, by omega, q1, q2, q3, ?_⟩
        rw [q4, set_tab]
        refine tab_congr fun x _ => ?_
        rw [Function.update_apply]
        by_cases hx : x = d[i]
        · subst hx
          simp only [(hdrop _).2 (Or.inl rfl), ↓reduceIte, hval, hs, hpu]
        · simp [hdrop, hx]
  · -- the end of the pass
    rw [q4, Nat.sub_self, List.drop_zero]
    refine tab_congr fun x hx => ?_
    split_ifs with h
    · rfl
    · exact (dparOf_of_not_mem hp h).symm

/-! ### The kinds before the marks of the paths -/

/-- One round of the pass of the kinds: `kind0` of the core degree `c` and the decoration
parent `e` of the vertex `v` (variable `t + 1160`). -/
def kindRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 1162) (a + 1000) (t + 1160)) <|
    .seq (.load (t + 1163) (a + 1002) (t + 1160)) <|
    .seq (.alu .lt (t + 1164) (t + 1004) (t + 1162)) <|
    .seq (.alu .mul (t + 1164) (t + 1164) (t + 1004)) <|
    .seq (.alu .eq (t + 1165) (t + 1162) (t + 1004)) <|
    .seq (.alu .mul (t + 1165) (t + 1165) (t + 1008)) <|
    .seq (.alu .eq (t + 1166) (t + 1162) (t + 1003)) <|
    .seq (.alu .eq (t + 1167) (t + 1163) (t + 1003)) <|
    .seq (.alu .mul (t + 1166) (t + 1166) (t + 1167)) <|
    .seq (.alu .add (t + 1164) (t + 1164) (t + 1165)) <|
    .seq (.alu .add (t + 1164) (t + 1164) (t + 1166)) (.store (a + 1003) (t + 1160) (t + 1164))

/-- **The kinds** read off the core degrees and the decoration parents. -/
def kindPass (t a : ℕ) : Stmt := forLoop (t + 1160) t (t + 1161) (t + 4) (kindRound t a)

/-- **The kinds** read off the core degrees `C` and the decoration parents `D`, in at most
`17 n + 3` operations. -/
theorem kindPass_wp {t a : ℕ} {C D : ℕ → ℕ} (hw : n + 1 < 2 ^ w) (hw8 : 8 < 2 ^ w)
    {ρ : HState} (hn : ρ.var t = n) (h1 : ρ.var (t + 4) = 1) (h0 : ρ.var (t + 1003) = 0)
    (h2 : ρ.var (t + 1004) = 2) (h4 : ρ.var (t + 1008) = 4)
    (hcd : ρ.arr (a + 1000) = tab n C) (hdp : ρ.arr (a + 1002) = tab n D)
    (hK : (ρ.arr (a + 1003)).length = n) :
    WP w (kindPass t a) (fun c ρ' => c ≤ 17 * n + 3 ∧
      ρ'.arr (a + 1003) = tab n fun v => kind0 (C v) (D v)) ρ := by
  refine forLoop_wp_const n (fun k ρ' => ρ'.var (t + 1003) = 0 ∧ ρ'.var (t + 1004) = 2 ∧
      ρ'.var (t + 1008) = 4 ∧ ρ'.arr (a + 1000) = tab n C ∧ ρ'.arr (a + 1002) = tab n D ∧
      ρ'.arr (a + 1003) = tab n fun v =>
        if v < k then kind0 (C v) (D v) else (ρ.arr (a + 1003))[v]?.getD 0) 14
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [kindRound, Stmt.Assigns]) (by simp [kindRound, Stmt.Assigns])
    (by simp [kindRound, Stmt.Assigns]) hn h1 hw
    (fun k ρ' v h => by simpa using h) (fun k ρ' v h => by simpa using h)
    ⟨h0, h2, h4, hcd, hdp, by
      simp only [Nat.not_lt_zero, ↓reduceIte]
      exact eq_tab hK⟩
    (fun k ρ' hk ⟨q0, q2, q4, qc, qd, qk⟩ hi _ _ => ?_)
    (fun c ρ' hc ⟨_, _, _, _, _, qk⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · have hkl : (ρ'.arr (a + 1003)).length = n := by rw [qk, length_tab]
    rw [kindRound]
    wp_simp [hi, qc, qd, q0, q2, q4, getD_tab _ hk, hkl]
    refine ⟨by simpa using hk, by simpa using hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hk,
      by norm_num, ?_⟩
    any_goals (split_ifs <;> omega)
    rw [qk, set_tab]
    refine tab_congr fun v _ => ?_
    rw [Function.update_apply]
    by_cases hv : v = k
    · subst hv; simp [kind0]
    · have : v < k + 1 ↔ v < k := by omega
      simp [hv, this]
  · rw [qk]
    exact tab_congr fun v hv => by simp [hv]

/-! ### The offsets of the kernel incidence lists -/

/-- One round of the pass of the offsets at the vertex `v` (variable `t + 1170`): write the
running total and add the core degree of a branch vertex. -/
def koffRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 1172) (a + 1001) (t + 1170)) <|
    .seq (.store (a + 1004) (t + 1170) (t + 1000)) <|
    .ite (t + 1172)
      (.seq (.load (t + 1173) (a + 1000) (t + 1170)) (.alu .add (t + 1000) (t + 1000) (t + 1173)))
      .skip

/-- **The offsets of the kernel incidence lists** and the number of kernel arcs. -/
def koffPass (t a : ℕ) : Stmt :=
  .seq (.const (t + 1000) 0) <|
    .seq (forLoop (t + 1170) t (t + 1171) (t + 4) (koffRound t a)) (.store (a + 1004) t (t + 1000))

/-- **The offsets of the kernel incidence lists** `koff` in the array `a + 1004` and the number
of kernel arcs in the variable `t + 1000`, in at most `11 n + 5` operations. -/
theorem koffPass_wp {t a : ℕ} (hG : Peel.IsRowsOf G R) (hw : n + Peel.ofs R n + 2 < 2 ^ w)
    {ρ : HState} (hn : ρ.var t = n) (h1 : ρ.var (t + 4) = 1)
    (hcd : ρ.arr (a + 1000) = tab n (ext0 (coreDeg G)))
    (hbr : ρ.arr (a + 1001) = tab n (ext0 fun v => bit (v ∈ branchSet G)))
    (hk : (ρ.arr (a + 1004)).length = n + 1) :
    WP w (koffPass t a) (fun c ρ' => c ≤ 11 * n + 5 ∧
      ρ'.arr (a + 1004) = tab (n + 1) (koff G R) ∧ ρ'.var (t + 1000) = (arcs G R).length) ρ := by
  have hAo : (arcs G R).length ≤ Peel.ofs R n := length_arcsBelow_le R n
  rw [koffPass]
  wp_simp []
  set ρ₁ := ρ.setVar (t + 1000) 0 with hρ₁
  refine forLoop_wp_const n (fun k ρ' => ρ'.var (t + 1000) = koff G R k ∧
      ρ'.arr (a + 1000) = ρ.arr (a + 1000) ∧ ρ'.arr (a + 1001) = ρ.arr (a + 1001) ∧
      ρ'.arr (a + 1004) = tab (n + 1) fun v =>
        if v < k then koff G R v else (ρ.arr (a + 1004))[v]?.getD 0) 8
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [koffRound, Stmt.Assigns]) (by simp [koffRound, Stmt.Assigns])
    (by simp [koffRound, Stmt.Assigns]) (by simp [hρ₁, hn]) (by simp [hρ₁, h1]) (by omega)
    (fun k ρ' v h => by simpa using h) (fun k ρ' v h => by simpa using h)
    ⟨by simp [hρ₁, koff], by simp [hρ₁], by simp [hρ₁], by simpa [hρ₁] using eq_tab hk⟩
    (fun k ρ' hk' ⟨q0, qc, qb, qk⟩ hi _ _ => ?_)
    (fun c ρ' hc ⟨q0, qc, qb, qk⟩ hi _ hlim hone => ?_)
  · have hkl : (ρ'.arr (a + 1004)).length = n + 1 := by rw [qk, length_tab]
    have hkA : koff G R k ≤ (arcs G R).length := koff_le (by omega)
    have hs := koff_succ hG ⟨k, hk'⟩
    simp only at hs
    rw [koffRound]
    wp_simp [hi, qc, qb, hcd, hbr, getD_tab _ hk', hkl, q0]
    refine ⟨by simpa using hk', by omega, ?_⟩
    have hset : (ρ'.arr (a + 1004)).set k (koff G R k) =
        tab (n + 1) fun v => if v < k + 1 then koff G R v else (ρ.arr (a + 1004))[v]?.getD 0 := by
      rw [qk, set_tab]
      refine tab_congr fun v _ => ?_
      rw [Function.update_apply]
      split_ifs <;> first | rfl | omega | (subst_vars; rfl)
    by_cases hb : (⟨k, hk'⟩ : Fin n) ∈ branchSet G
    · have hb1 : ext0 (fun v => bit (v ∈ branchSet G)) k = 1 := by simp [ext0, hk', bit, hb]
      have hs' : koff G R (k + 1) = koff G R k + ext0 (coreDeg G) k := by
        rw [hs]; simp [ext0, hk', hb]
      have hk2 : koff G R (k + 1) ≤ (arcs G R).length := koff_le (by omega)
      simp only [hb1, one_ne_zero, ↓reduceIte]
      exact ⟨by simpa using hk', by omega, by omega, hs'.symm, hset⟩
    · have hb0 : ext0 (fun v => bit (v ∈ branchSet G)) k = 0 := by simp [ext0, hk', bit, hb]
      simp only [hb0, ↓reduceIte]
      exact ⟨by omega, by rw [hs]; simp [hb], hset⟩
  · have hkl : (ρ'.arr (a + 1004)).length = n + 1 := by rw [qk, length_tab]
    have hlim' : ρ'.var t = n := hlim
    simp only [hlim', hkl, q0]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [qk, set_tab]
      refine tab_congr fun v hv => ?_
      rw [Function.update_apply]
      split_ifs <;> first | rfl | omega | (subst_vars; rfl)
    · rw [koff_eq_length, ← arcs_eq_arcsBelow]

end Decompose

end GraphLinear.KernelMachine
