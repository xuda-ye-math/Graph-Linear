import GraphLinear.KernelMachine.SeedForestCode
import GraphLinear.Routines.Keeps
import GraphLinear.Structured.ForLoop

/-!
# The machine builds the forest of the unfoldings: one arc

The nodes of the forest of the unfoldings (`SeedForest.Model`) are stored in five arrays of
`n` cells at the offsets `1100, …, 1104` from the array base `a` (parents plus one, marks,
depths, end vertices, excluded arcs plus one; `Nodes`), the number of nodes in the variable
`t + 1403`. The multigraph is read from the arrays of the kernel branch (`Env`): the offsets of
the kernel incidence lists (`1004`), the heads (`1006`) and the opposite arcs (`1007`) of the
arcs and the leaf counts (`1010`), with the depth `r` in `t + 1401` and the constant zero in
`t + 1402`.

`arcBody t a` handles one arc `j = lo + k` leaving the end vertex of the node in process: unless
it is the excluded arc, it appends the child along `j` (`arcBody_wp`, at most `17` operations).
`expand t a` scans the arcs leaving the end vertex of a node of depth below `r` and appends its
children (`expand_wp`, at most `9 + 23 k` operations for `k` arcs).
-/

namespace GraphLinear.KernelMachine.SeedBuild

open Structured Routines SeedForest

variable {w : ℕ}

/-! ### The programs -/

/-- Append the node whose fields are in the variables `vp, vm, vd, vv, ve` at the cell given by
the number of nodes, and count it. -/
def appendNode (t a vp vm vd vv ve : ℕ) : Stmt :=
  .seq (.store (a + 1100) (t + 1403) vp) <| .seq (.store (a + 1101) (t + 1403) vm) <|
    .seq (.store (a + 1102) (t + 1403) vd) <| .seq (.store (a + 1103) (t + 1403) vv) <|
    .seq (.store (a + 1104) (t + 1403) ve) (.alu .add (t + 1403) (t + 1403) (t + 4))

/-- One arc `j = lo + k` (`lo` in `t + 1428`, `k` in `t + 1432`) leaving the end vertex of the
node in process, whose excluded arc plus one is in `t + 1423`: unless `j` is excluded, append the
child along `j` (parent plus one in `t + 1426`, depth in `t + 1427`). -/
def arcBody (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 1434) (t + 1428) (t + 1432)) <|
    .seq (.alu .add (t + 1435) (t + 1434) (t + 4)) <|
    .seq (.alu .eq (t + 1436) (t + 1435) (t + 1423)) <|
    .ite (t + 1436) .skip <|
    .seq (.load (t + 1437) (a + 1006) (t + 1434)) <|
    .seq (.load (t + 1438) (a + 1010) (t + 1437)) <|
    .seq (.alu .lt (t + 1439) (t + 1402) (t + 1438)) <|
    .seq (.load (t + 1440) (a + 1007) (t + 1434)) <|
    .seq (.alu .add (t + 1441) (t + 1440) (t + 4)) <|
    appendNode t a (t + 1426) (t + 1439) (t + 1427) (t + 1437) (t + 1441)

/-! ### The state -/

/-- The variables written by the construction from the offset `lo` on: the number of nodes
and the offsets `lo, …, 1441`. -/
def bv (t lo x : ℕ) : Prop := x = t + 1403 ∨ t + lo ≤ x ∧ x < t + 1442

/-- The arrays of the nodes. -/
def ba (a B : ℕ) : Prop := a + 1100 ≤ B ∧ B < a + 1105

/-- The table of a field of the nodes of a list, on `n` cells. -/
def nodeTab (n : ℕ) (L : List Nd) (f : Nd → ℕ) : List ℕ := tab n fun c => f (L.getD c z)

/-- The nodes of the list `L` are stored in the five arrays of nodes. -/
structure Nodes (a n : ℕ) (L : List Nd) (ρ : HState) : Prop where
  par : ρ.arr (a + 1100) = nodeTab n L Nd.par
  mark : ρ.arr (a + 1101) = nodeTab n L Nd.mark
  dep : ρ.arr (a + 1102) = nodeTab n L Nd.dep
  vx : ρ.arr (a + 1103) = nodeTab n L Nd.vx
  ex : ρ.arr (a + 1104) = nodeTab n L Nd.ex

/-- The inputs of the construction: `n`, the constant one, the depth `r` and zero in the
variables, the offsets `ko` of the arcs leaving the vertices, the heads, the opposite arcs and
the marks of the model `M` in the arrays, for `A` arcs. -/
structure Env (t a n A : ℕ) (M : Model) (ko : ℕ → ℕ) (ρ : HState) : Prop where
  var_n : ρ.var t = n
  var_one : ρ.var (t + 4) = 1
  var_r : ρ.var (t + 1401) = M.r
  var_zero : ρ.var (t + 1402) = 0
  koff : ρ.arr (a + 1004) = tab (n + 1) ko
  hd : ∀ j, (ρ.arr (a + 1006))[j]?.getD 0 = M.hd j
  hdl : (ρ.arr (a + 1006)).length = A
  op : ∀ j, (ρ.arr (a + 1007))[j]?.getD 0 = M.op j
  opl : (ρ.arr (a + 1007)).length = A
  lc : ∀ v, (if 0 < (ρ.arr (a + 1010))[v]?.getD 0 then 1 else 0) = M.mark v
  lcl : (ρ.arr (a + 1010)).length = n

/-- The model fits the tables: the arcs leaving `v` are `ko v, …, ko (v + 1) - 1`, the arcs are
the numbers below `A`, heads are vertices and opposite arcs are arcs. -/
structure Fits (n A : ℕ) (M : Model) (ko : ℕ → ℕ) : Prop where
  out : ∀ v, M.out v = List.range' (ko v) (ko (v + 1) - ko v)
  mono : ∀ v, ko v ≤ ko (v + 1)
  le : ∀ v < n, ko (v + 1) ≤ A
  hd : ∀ j < A, M.hd j < n
  op : ∀ j < A, M.op j < A

theorem Env.keeps {t a n A : ℕ} {M : Model} {ko : ℕ → ℕ} {ρ ρ' : HState} {V W : ℕ → Prop}
    (h : Env t a n A M ko ρ) (hk : Keeps V W ρ ρ') (hV : ∀ x, V x → t + 1403 ≤ x)
    (hW : ∀ B, W B → a + 1100 ≤ B) : Env t a n A M ko ρ' := by
  have hv : ∀ x, x < t + 1403 → ρ'.var x = ρ.var x := fun x hx =>
    hk.var x fun h => by have := hV x h; omega
  have ha : ∀ i, i < 1100 → ρ'.arr (a + i) = ρ.arr (a + i) := fun i hi =>
    hk.arr _ fun h => by have := hW _ h; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j => ?_, ?_, fun j => ?_, ?_, fun v => ?_, ?_⟩
  · rw [hv t (by omega)]; exact h.var_n
  · rw [hv _ (by omega)]; exact h.var_one
  · rw [hv _ (by omega)]; exact h.var_r
  · rw [hv _ (by omega)]; exact h.var_zero
  · rw [ha _ (by omega)]; exact h.koff
  · rw [ha _ (by omega)]; exact h.hd j
  · rw [ha _ (by omega)]; exact h.hdl
  · rw [ha _ (by omega)]; exact h.op j
  · rw [ha _ (by omega)]; exact h.opl
  · rw [ha _ (by omega)]; exact h.lc v
  · rw [ha _ (by omega)]; exact h.lcl

theorem Env.setVar {t a n A : ℕ} {M : Model} {ko : ℕ → ℕ} {ρ : HState}
    (h : Env t a n A M ko ρ) {x : ℕ} (hx : t + 1403 ≤ x) (v : ℕ) :
    Env t a n A M ko (ρ.setVar x v) :=
  h.keeps (V := fun y => y = x) (W := fun _ => False)
    ((Keeps.refl ρ).setVar (V := fun y => y = x) (A := fun _ => False) rfl v)
    (fun _ e => e ▸ hx) (fun _ h => h.elim)

theorem getD_nodeTab {n c : ℕ} {L : List Nd} (f : Nd → ℕ) (hc : c < n) :
    (nodeTab n L f)[c]?.getD 0 = f (L.getD c z) :=
  getD_tab _ hc

theorem set_nodeTab (n : ℕ) (L : List Nd) (u : Nd) (f : Nd → ℕ) :
    (nodeTab n L f).set L.length (f u) = nodeTab n (L ++ [u]) f := by
  rw [nodeTab, set_tab]
  refine tab_congr fun c _ => ?_
  rw [Function.update_apply]
  split_ifs with hc
  · subst hc
    simp [List.getD_eq_getElem?_getD]
  · simp only [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_gt_of_ne hc with h | h
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem Nodes.setVar {a n : ℕ} {L : List Nd} {ρ : HState} (h : Nodes a n L ρ) (x v : ℕ) :
    Nodes a n L (ρ.setVar x v) :=
  ⟨h.par, h.mark, h.dep, h.vx, h.ex⟩

theorem set_nodeTab' {n i v : ℕ} {L : List Nd} {u : Nd} {f : Nd → ℕ} (hi : i = L.length)
    (hv : f u = v) : (nodeTab n L f).set i v = nodeTab n (L ++ [u]) f := by
  rw [hi, ← hv, set_nodeTab]

@[simp] theorem length_nodeTab (n : ℕ) (L : List Nd) (f : Nd → ℕ) :
    (nodeTab n L f).length = n := length_tab _ _

/-! ### One arc -/

/-- The children appended for the arcs `lo, …, lo + k - 1` of the node `p` of depth `d` whose
excluded arc plus one is `e`. -/
def pref (M : Model) (p d e lo k : ℕ) : List Nd :=
  ((List.range' lo k).filter fun j => j + 1 ≠ e).map (M.child p d)

theorem pref_succ (M : Model) (p d e lo k : ℕ) :
    pref M p d e lo (k + 1) =
      pref M p d e lo k ++ if lo + k + 1 ≠ e then [M.child p d (lo + k)] else [] := by
  rw [pref, pref, List.range'_concat, List.filter_append, List.map_append]
  congr 1
  by_cases h : lo + k + 1 = e <;> simp [h]

theorem arcBody_core {t a n A : ℕ} {M : Model} {ko : ℕ → ℕ} {B : List Nd} {p d e lo k : ℕ}
    {ρ : HState} (hF : Fits n A M ko) (hE : Env t a n A M ko ρ)
    (hN : Nodes a n (B ++ pref M p d e lo k) ρ)
    (hcnt : ρ.var (t + 1403) = (B ++ pref M p d e lo k).length)
    (hlo : ρ.var (t + 1428) = lo) (hk : ρ.var (t + 1432) = k) (he : ρ.var (t + 1423) = e)
    (hpp : ρ.var (t + 1426) = p + 1) (hd1 : ρ.var (t + 1427) = d + 1)
    (hj : lo + k < A) (hlen : (B ++ pref M p d e lo (k + 1)).length ≤ n)
    (hw : 2 * (n + A + 1) < 2 ^ w) :
    WP w (arcBody t a) (fun c ρ' => c ≤ 17 ∧ Nodes a n (B ++ pref M p d e lo (k + 1)) ρ' ∧
      ρ'.var (t + 1403) = (B ++ pref M p d e lo (k + 1)).length) ρ := by
  have hA := hF.hd _ hj
  have hO := hF.op _ hj
  by_cases hq : lo + k + 1 = e
  · have hpk : pref M p d e lo (k + 1) = pref M p d e lo k := by
      rw [pref_succ]; simp [hq]
    wp_simp [arcBody, hlo, hk, hE.var_one, he, hq]
    rw [hpk]
    exact ⟨by omega, by omega, by omega, by omega, ((hN.setVar _ _).setVar _ _).setVar _ _,
      by rw [hcnt, List.length_append]⟩
  · have hpk : pref M p d e lo (k + 1) = pref M p d e lo k ++ [M.child p d (lo + k)] := by
      rw [pref_succ]; simp [hq]
    have hlen' := hlen
    rw [hpk, ← List.append_assoc, List.length_append, List.length_singleton] at hlen'
    have hmk : M.mark (M.hd (lo + k)) ≤ 1 := by
      rw [← hE.lc]; split_ifs <;> omega
    wp_simp [arcBody, appendNode, hlo, hk, hE.var_one, he, hq, hE.hd, hE.op, hE.var_zero,
      hE.lc, hcnt, hpp, hd1, hE.hdl, hE.opl, hE.lcl, hN.par, hN.mark, hN.dep, hN.vx, hN.ex]
    rw [hpk, ← List.append_assoc]
    simp only [List.length_append, List.length_singleton] at hlen' ⊢
    refine ⟨by omega, by omega, hj, hA, by omega, hj, by omega, by simp; omega, by simp; omega,
      by simp; omega, by simp; omega, by simp; omega, by omega, by omega,
      ⟨?_, ?_, ?_, ?_, ?_⟩, by omega⟩ <;>
    · simp only [HState.setVar_arr, HState.setArr_arr, Nat.add_left_cancel_iff,
        Nat.reduceEqDiff, ↓reduceIte]
      exact set_nodeTab' (by simp) rfl

/-- **One arc**: unless the arc `lo + k` is excluded, the child along it is appended. -/
theorem arcBody_wp {t a n A : ℕ} {M : Model} {ko : ℕ → ℕ} {B : List Nd} {p d e lo k : ℕ}
    {ρ : HState} (hF : Fits n A M ko) (hE : Env t a n A M ko ρ)
    (hN : Nodes a n (B ++ pref M p d e lo k) ρ)
    (hcnt : ρ.var (t + 1403) = (B ++ pref M p d e lo k).length)
    (hlo : ρ.var (t + 1428) = lo) (hk : ρ.var (t + 1432) = k) (he : ρ.var (t + 1423) = e)
    (hpp : ρ.var (t + 1426) = p + 1) (hd1 : ρ.var (t + 1427) = d + 1)
    (hj : lo + k < A) (hlen : (B ++ pref M p d e lo (k + 1)).length ≤ n)
    (hw : 2 * (n + A + 1) < 2 ^ w) :
    WP w (arcBody t a) (fun c ρ' => c ≤ 17 ∧ Nodes a n (B ++ pref M p d e lo (k + 1)) ρ' ∧
      ρ'.var (t + 1403) = (B ++ pref M p d e lo (k + 1)).length ∧
      Keeps (bv t 1434) (ba a) ρ ρ') ρ :=
  (arcBody_core hF hE hN hcnt hlo hk he hpp hd1 hj hlen hw).frame'.mono
    fun _ _ ⟨⟨h1, h2, h3⟩, hf⟩ => ⟨h1, h2, h3, hf.keeps
      (fun x h => by
        simp only [arcBody, appendNode, Stmt.Assigns, false_or] at h
        simp only [bv]; omega)
      (fun B h => by
        simp only [arcBody, appendNode, Stmt.Writes, or_false, false_or] at h
        simp only [ba]; omega)
      (by simp [arcBody, appendNode, Stmt.Reads]) (by simp [arcBody, appendNode, Stmt.Prints])
      (by simp [arcBody, appendNode, Stmt.Moves])⟩

/-! ### The children of one node -/

/-- The children of the node `p` in process: the arcs `lo, …, hi - 1` leaving its end vertex. -/
def expand (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 1426) (t + 1420) (t + 4)) <|
    .seq (.alu .add (t + 1427) (t + 1424) (t + 4)) <|
    .seq (.load (t + 1428) (a + 1004) (t + 1422)) <|
    .seq (.alu .add (t + 1429) (t + 1422) (t + 4)) <|
    .seq (.load (t + 1430) (a + 1004) (t + 1429)) <|
    .seq (.alu .sub (t + 1431) (t + 1430) (t + 1428)) <|
    forLoop (t + 1432) (t + 1431) (t + 1433) (t + 4) (arcBody t a)

theorem length_pref_le (M : Model) (p d e lo : ℕ) {k N : ℕ} (h : k ≤ N) :
    (pref M p d e lo k).length ≤ (pref M p d e lo N).length := by
  induction N with
  | zero => obtain rfl : k = 0 := by omega
            exact le_rfl
  | succ N ih =>
    rcases Nat.lt_or_ge k (N + 1) with hk | hk
    · rw [pref_succ, List.length_append]
      have := ih (by omega)
      omega
    · obtain rfl : k = N + 1 := by omega
      exact le_rfl

theorem pref_eq_kids {n A : ℕ} {M : Model} {ko : ℕ → ℕ} (hF : Fits n A M ko) (p : ℕ) {u : Nd}
    (hd : u.dep < M.r) :
    pref M p u.dep u.ex (ko u.vx) (ko (u.vx + 1) - ko u.vx) = M.kids p u := by
  simp only [pref, Model.kids, hd, ↓reduceIte, hF.out]

/-- **The children of one node**: the arcs leaving the end vertex of the node `p` (of depth
below `r`) are scanned and the children are appended, in at most `9 + 23 k` operations for `k`
arcs. -/
theorem expand_wp {t a n A : ℕ} {M : Model} {ko : ℕ → ℕ} {B : List Nd} {p : ℕ} {u : Nd}
    {ρ : HState} (hF : Fits n A M ko) (hE : Env t a n A M ko ρ) (hN : Nodes a n B ρ)
    (hcnt : ρ.var (t + 1403) = B.length) (hp : ρ.var (t + 1420) = p)
    (hv : ρ.var (t + 1422) = u.vx) (he : ρ.var (t + 1423) = u.ex)
    (hd : ρ.var (t + 1424) = u.dep) (hdep : u.dep < M.r) (hvn : u.vx < n) (hpB : p < B.length)
    (hlen : (B ++ M.kids p u).length ≤ n) (hw : 2 * (n + A + 1) < 2 ^ w) (hrw : M.r < 2 ^ w) :
    WP w (expand t a) (fun c ρ' => c ≤ 9 + 23 * (M.out u.vx).length ∧
      Nodes a n (B ++ M.kids p u) ρ' ∧ ρ'.var (t + 1403) = (B ++ M.kids p u).length ∧
      Keeps (bv t 1426) (ba a) ρ ρ') ρ := by
  have hko := hF.le u.vx hvn
  have hmo := hF.mono u.vx
  have hpn : p + 1 ≤ n := by simp at hlen; omega
  have hlo : ko u.vx + (ko (u.vx + 1) - ko u.vx) ≤ A := by omega
  have hNo : (M.out u.vx).length = ko (u.vx + 1) - ko u.vx := by rw [hF.out]; simp
  wp_simp [expand, hp, hE.var_one, hd, hv, hE.koff, getD_tab _ (show u.vx < n + 1 by omega),
    getD_tab _ (show u.vx + 1 < n + 1 by omega), length_tab]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  set N := ko (u.vx + 1) - ko u.vx with hNdef
  set ρ₁ := (((((ρ.setVar (t + 1426) (p + 1)).setVar (t + 1427) (u.dep + 1)).setVar (t + 1428)
    (ko u.vx)).setVar (t + 1429) (u.vx + 1)).setVar (t + 1430) (ko (u.vx + 1))).setVar
      (t + 1431) N with hρ₁
  have hK₁ : Keeps (bv t 1426) (ba a) ρ ρ₁ :=
    ((((((Keeps.refl ρ).setVar (by simp [bv]) _).setVar (by simp [bv]) _).setVar
      (by simp [bv]) _).setVar (by simp [bv]) _).setVar (by simp [bv]) _).setVar
        (by simp [bv]) _
  have hVb : ∀ x, bv t 1426 x → t + 1403 ≤ x := fun x h => by simp only [bv] at h; omega
  have hWb : ∀ B, ba a B → a + 1100 ≤ B := fun B h => h.1
  have hfix : ∀ x, x < t + 1403 ∨ t + 1420 ≤ x ∧ x < t + 1426 → ∀ ρ' : HState,
      Keeps (bv t 1426) (ba a) ρ ρ' → ρ'.var x = ρ.var x := fun x hx ρ' hk =>
    hk.var x fun h => by simp only [bv] at h; omega
  refine forLoop_wp_const N (fun k ρ' => Env t a n A M ko ρ' ∧
      Nodes a n (B ++ pref M p u.dep u.ex (ko u.vx) k) ρ' ∧
      ρ'.var (t + 1403) = (B ++ pref M p u.dep u.ex (ko u.vx) k).length ∧
      ρ'.var (t + 1428) = ko u.vx ∧ ρ'.var (t + 1423) = u.ex ∧ ρ'.var (t + 1426) = p + 1 ∧
      ρ'.var (t + 1427) = u.dep + 1 ∧ Keeps (bv t 1426) (ba a) ρ ρ') 20
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [arcBody, appendNode, Stmt.Assigns]) (by simp [arcBody, appendNode, Stmt.Assigns])
    (by simp [arcBody, appendNode, Stmt.Assigns]) (by simp [hρ₁])
    (by simp [hρ₁, hE.var_one]) (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro k ρ' v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1.setVar (by omega) v, h2.setVar _ _, by simp [h3], by simp [h4], by simp [h5],
      by simp [h6], by simp [h7], h8.setVar (by simp [bv]) v⟩
  · rintro k ρ' v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1.setVar (by omega) v, h2.setVar _ _, by simp [h3], by simp [h4], by simp [h5],
      by simp [h6], by simp [h7], h8.setVar (by simp [bv]) v⟩
  · refine ⟨hE.keeps hK₁ hVb hWb, ?_, ?_, by simp [hρ₁], by simp [hρ₁, he], by simp [hρ₁],
      by simp [hρ₁], hK₁⟩
    · simp only [pref, List.range'_zero, List.filter_nil, List.map_nil, List.append_nil]
      exact hN.setVar _ _ |>.setVar _ _ |>.setVar _ _ |>.setVar _ _ |>.setVar _ _ |>.setVar _ _
    · simp [pref, hρ₁, hcnt]
  · rintro k ρ' hk ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ hi _ _
    have hpk : (B ++ pref M p u.dep u.ex (ko u.vx) (k + 1)).length ≤ n := by
      have := length_pref_le M p u.dep u.ex (ko u.vx) (show k + 1 ≤ N by omega)
      rw [hNdef, pref_eq_kids hF p hdep] at this
      simp only [List.length_append] at hlen ⊢
      omega
    refine (arcBody_wp hF h1 h2 h3 h4 hi h5 h6 h7 (by omega) hpk hw).mono
      fun c ρ'' ⟨hc, n2, n3, hk2⟩ => ⟨by omega, h1.keeps hk2 (fun x h => by
        simp only [bv] at h; omega) hWb, n2, n3, ?_, ?_, ?_, ?_, h8.trans (hk2.mono
          (fun x h => by simp only [bv] at h ⊢; omega) fun B h => h)⟩
    · rw [hk2.var _ fun h => by simp only [bv] at h; omega, h4]
    · rw [hk2.var _ fun h => by simp only [bv] at h; omega, h5]
    · rw [hk2.var _ fun h => by simp only [bv] at h; omega, h6]
    · rw [hk2.var _ fun h => by simp only [bv] at h; omega, h7]
  · rintro c ρ' hc ⟨-, h2, h3, -, -, -, -, h8⟩ - - - -
    rw [pref_eq_kids hF p hdep] at h2 h3
    refine ⟨by rw [hNo]; omega, h2, by rw [h3, List.length_append], h8⟩

end GraphLinear.KernelMachine.SeedBuild
