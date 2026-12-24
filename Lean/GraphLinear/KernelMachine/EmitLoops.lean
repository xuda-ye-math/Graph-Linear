import GraphLinear.Routines.ListFamily
import GraphLinear.Structured.Arrays
import GraphLinear.Structured.ForLoop

/-!
# The labelling of the kernel procedure: the loops

The last stage of the kernel branch writes the traversal of the kernel procedure as positions:
the vertex at position `i` of the traversal gets the label `i`. The traversal is never stored;
the stage walks over its pieces and stores the running position `POS` (variable `t + 3510`)
into the entry of the current vertex of the array of the labels `a + 1037`.

* `labOf L v`: the last position of `v` in the list `L` (`0` if `v` does not occur); storing the
  position `|L|` at `x` turns the labels of `L` into those of `L ++ [x]` (`labOf_concat`), and
  for a list without repetitions the label of an entry is its index (`labOf_eq_idxOf`);
* `seg`: the entries `lo, …, lo + lim - 1` of an array (`seg_wp`, `7 lim + 3` operations);
* `trees`: for every entry `u` of a segment, the list `u` of a family of lists stored by its
  offsets and its concatenation, without its first `d` entries (`trees_wp`);
* `paths`: for every entry `p` of an array, the lists of the family of the entries of the list
  `p` of a second family (`paths_wp`).
-/

namespace GraphLinear.KernelMachine.Emit

open Structured Routines

variable {w : ℕ}

/-! ### The labels of a list -/

/-- The last position of `v` in `L`, and `0` if `v` does not occur in `L`. -/
def labOf (L : List ℕ) (v : ℕ) : ℕ := if v ∈ L then L.length - 1 - L.reverse.idxOf v else 0

theorem labOf_nil : labOf [] = fun _ => 0 := by
  funext v
  simp [labOf]

/-- Storing the position `|L|` at `x`. -/
theorem labOf_concat (L : List ℕ) (x : ℕ) :
    labOf (L ++ [x]) = Function.update (labOf L) x L.length := by
  funext v
  rw [Function.update_apply]
  by_cases hv : v = x
  · subst hv
    simp [labOf]
  · have hr : (L ++ [x]).reverse.idxOf v = L.reverse.idxOf v + 1 := by
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.idxOf_cons_ne _ (Ne.symm hv)]
    by_cases hL : v ∈ L
    · have hlt : L.reverse.idxOf v < L.length := by
        rw [← List.length_reverse]
        exact List.idxOf_lt_length_of_mem (List.mem_reverse.2 hL)
      simp only [labOf, List.mem_append, hL, true_or, ↓reduceIte, hv, hr,
        List.length_append, List.length_singleton]
      omega
    · simp [labOf, hL, hv]

/-- The labels of a list without repetitions are the indices. -/
theorem labOf_eq_idxOf : ∀ {L : List ℕ}, L.Nodup → ∀ v ∈ L, labOf L v = L.idxOf v := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _ v hv; simp at hv
  | append_singleton L x ih =>
    intro hnd v hv
    have hx : x ∉ L := by
      rw [List.nodup_append] at hnd
      exact fun h => hnd.2.2 x h x (List.mem_singleton_self x) rfl
    rw [labOf_concat, Function.update_apply]
    by_cases hvx : v = x
    · subst hvx
      simp [List.idxOf_append_of_notMem hx]
    · have hvL : v ∈ L := by simpa [hvx] using hv
      simp only [hvx, ↓reduceIte]
      rw [ih (List.Nodup.sublist (List.sublist_append_left _ _) hnd) v hvL,
        List.idxOf_append_of_mem hvL]

/-! ### A segment of an array -/

/-- The entries `lo, …, lo + lim - 1` of the array `F` (`lo`, `lim` variables): the label of the
entry `x` becomes the position `POS`, which advances. -/
def seg (t a F lo lim : ℕ) : Stmt :=
  forLoop (t + 3511) lim (t + 3512) (t + 4) <|
    .seq (.alu .add (t + 3513) lo (t + 3511)) <| .seq (.load (t + 3514) F (t + 3513)) <|
      .seq (.store (a + 1037) (t + 3514) (t + 3510)) (.alu .add (t + 3510) (t + 3510) (t + 4))

/-- **A segment.** The list `S` stored from the entry `lo` of `F` is appended to the list `L`
whose labels are in the array `a + 1037`, in at most `7 |S| + 3` operations; only the variables
`t + 3510, …, t + 3514` and the array `a + 1037` change. -/
theorem seg_wp {t a F lo lim n W : ℕ} {L S : List ℕ} {σ : HState}
    (hF : F ≠ a + 1037) (hlo : ¬ (t + 3510 ≤ lo ∧ lo < t + 3515))
    (hlim : ¬ (t + 3510 ≤ lim ∧ lim < t + 3515))
    (h1 : σ.var (t + 4) = 1) (hN : σ.var lim = S.length)
    (hS : ∀ k < S.length, (σ.arr F)[σ.var lo + k]? = S[k]?) (hSn : ∀ v ∈ S, v < n)
    (hP : σ.arr (a + 1037) = tab n (labOf L)) (hpos : σ.var (t + 3510) = L.length)
    (hW1 : σ.var lo + S.length ≤ W) (hW2 : L.length + S.length ≤ W) (hw : W + 1 < 2 ^ w) :
    WP w (seg t a F lo lim) (fun c τ => c ≤ 7 * S.length + 3 ∧
      τ.arr (a + 1037) = tab n (labOf (L ++ S)) ∧ τ.var (t + 3510) = L.length + S.length ∧
      (∀ x, ¬ (t + 3510 ≤ x ∧ x < t + 3515) → τ.var x = σ.var x) ∧
      ∀ B, B ≠ a + 1037 → τ.arr B = σ.arr B) σ := by
  refine forLoop_wp_const S.length (fun k ρ =>
      ρ.arr (a + 1037) = tab n (labOf (L ++ S.take k)) ∧ ρ.var (t + 3510) = L.length + k ∧
      (∀ x, ¬ (t + 3510 ≤ x ∧ x < t + 3515) → ρ.var x = σ.var x) ∧
      ∀ B, B ≠ a + 1037 → ρ.arr B = σ.arr B) 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega)
    (by simp [Stmt.Assigns]) hN h1 (by omega)
    (fun k ρ v ⟨h1', h2', h3', h4'⟩ => ⟨h1', by simp [h2'], fun x hx => by
      simp [show x ≠ t + 3511 by omega, h3' x hx], h4'⟩)
    (fun k ρ v ⟨h1', h2', h3', h4'⟩ => ⟨h1', by simp [h2'], fun x hx => by
      simp [show x ≠ t + 3512 by omega, h3' x hx], h4'⟩)
    ⟨by simpa using hP, by simpa using hpos, fun _ _ => rfl, fun _ _ => rfl⟩
    (fun k ρ hk ⟨hA, hpo, hV, hB⟩ hi hl ho => ?_)
    (fun c ρ hc ⟨hA, hpo, hV, hB⟩ _ _ _ _ => ⟨by omega, by simpa using hA, hpo, hV, hB⟩)
  have hlo' : ρ.var lo = σ.var lo := hV lo hlo
  have hF' : ρ.arr F = σ.arr F := hB F hF
  have hk' := hS k hk
  rw [List.getElem?_eq_getElem hk] at hk'
  have hlen : σ.var lo + k < (σ.arr F).length := (List.getElem?_eq_some_iff.1 hk').1
  have hval : (σ.arr F)[σ.var lo + k]?.getD 0 = S[k] := by rw [hk']; rfl
  have hSk : S[k] < n := hSn _ (List.getElem_mem hk)
  wp_simp [hi, hlo', hF', hval, ho, hpo, hA, show t + 3514 ≠ t + 3510 by omega]
  refine ⟨by omega, hlen, by simpa using hSk, by omega, ?_⟩
  refine ⟨by omega, ?_, by omega, fun x hx => ?_, fun B hB' => ?_⟩
  · rw [set_tab, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
      ← List.append_assoc, labOf_concat]
    simp [Nat.min_eq_left hk.le]
  · simp [show x ≠ t + 3510 by omega, show x ≠ t + 3514 by omega,
      show x ≠ t + 3513 by omega, hV x hx]
  · simp [hB', hB B hB']

/-! ### The trees of a segment -/

theorem sum_range_getD {g : ℕ → ℕ} : ∀ U : List ℕ,
    ∑ k ∈ Finset.range U.length, g (U.getD k 0) = (U.map g).sum
  | [] => by simp
  | x :: U => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons,
      ← sum_range_getD U]
    simp [add_comm]

theorem offs_le_length (ls : List (List ℕ)) (i : ℕ) : offs ls i ≤ ls.flatten.length := by
  have := List.sum_take_add_sum_drop (ls.map List.length) i
  rw [offs, List.length_flatten]
  omega

/-- The trees at the entries `lo, …, lo + lim - 1` of the array `F`: for every such entry `u`, the
list `u` of the family stored by its offsets `a + 1032` and its concatenation `a + 1033`, without
its first `d` entries (`d` a variable). -/
def trees (t a F lo lim d : ℕ) : Stmt :=
  forLoop (t + 3520) lim (t + 3521) (t + 4) <|
    .seq (.alu .add (t + 3522) lo (t + 3520)) <| .seq (.load (t + 3523) F (t + 3522)) <|
    .seq (.load (t + 3524) (a + 1032) (t + 3523)) <| .seq (.alu .add (t + 3524) (t + 3524) d) <|
    .seq (.alu .add (t + 3525) (t + 3523) (t + 4)) <|
    .seq (.load (t + 3526) (a + 1032) (t + 3525)) <|
    .seq (.alu .sub (t + 3527) (t + 3526) (t + 3524)) <|
      seg t a (a + 1033) (t + 3524) (t + 3527)

/-- **The trees of a segment.** For the list `U` stored from the entry `lo` of `F` and a family
`ls` of `n` lists of vertices, the lists `(ls.getD u []).drop dv`, `u ∈ U`, are appended to the
list `L` whose labels are in `a + 1037`; only the variables `t + 3510, …, t + 3529` and the array
`a + 1037` change. -/
theorem trees_wp {t a F lo lim d n W dv : ℕ} {L U : List ℕ} {ls : List (List ℕ)} {σ : HState}
    (hF : F ≠ a + 1037) (hlo : ¬ (t + 3510 ≤ lo ∧ lo < t + 3530))
    (hlim : ¬ (t + 3510 ≤ lim ∧ lim < t + 3530)) (hd : ¬ (t + 3510 ≤ d ∧ d < t + 3530))
    (h1 : σ.var (t + 4) = 1) (hN : σ.var lim = U.length) (hdv : σ.var d = dv)
    (hU : ∀ k < U.length, (σ.arr F)[σ.var lo + k]? = U[k]?) (hUn : ∀ u ∈ U, u < n)
    (hls : ls.length = n) (hlsn : ∀ l ∈ ls, ∀ v ∈ l, v < n)
    (hT : σ.arr (a + 1032) = tab (n + 1) (offs ls)) (hE : σ.arr (a + 1033) = ls.flatten)
    (hP : σ.arr (a + 1037) = tab n (labOf L)) (hpos : σ.var (t + 3510) = L.length)
    (hW1 : σ.var lo + U.length ≤ W)
    (hW2 : L.length + (U.map fun u => (ls.getD u []).drop dv).flatten.length ≤ W)
    (hW3 : ls.flatten.length + dv ≤ W) (hW4 : n + 1 ≤ W) (hw : W + 1 < 2 ^ w) :
    WP w (trees t a F lo lim d) (fun c τ =>
      c ≤ 13 * U.length + 7 * (U.map fun u => (ls.getD u []).drop dv).flatten.length + 3 ∧
      τ.arr (a + 1037) = tab n (labOf (L ++ (U.map fun u => (ls.getD u []).drop dv).flatten)) ∧
      τ.var (t + 3510) = L.length + (U.map fun u => (ls.getD u []).drop dv).flatten.length ∧
      (∀ x, ¬ (t + 3510 ≤ x ∧ x < t + 3530) → τ.var x = σ.var x) ∧
      ∀ B, B ≠ a + 1037 → τ.arr B = σ.arr B) σ := by
  set f : ℕ → List ℕ := fun u => (ls.getD u []).drop dv with hf
  have hsplit : ∀ j, (U.map f).flatten.length =
      ((U.take j).map f).flatten.length + ((U.drop j).map f).flatten.length := fun j => by
    conv_lhs => rw [← List.take_append_drop j U]
    rw [List.map_append, List.flatten_append, List.length_append]
  refine forLoop_wp U.length (fun k ρ =>
      ρ.arr (a + 1037) = tab n (labOf (L ++ ((U.take k).map f).flatten)) ∧
      ρ.var (t + 3510) = L.length + ((U.take k).map f).flatten.length ∧
      (∀ x, ¬ (t + 3510 ≤ x ∧ x < t + 3530) → ρ.var x = σ.var x) ∧
      ∀ B, B ≠ a + 1037 → ρ.arr B = σ.arr B) (fun k => 10 + 7 * (f (U.getD k 0)).length)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns, seg, forLoop]) (by simp [Stmt.Assigns, seg, forLoop]; omega)
    (by simp [Stmt.Assigns, seg, forLoop]) hN h1 (by omega)
    (fun k ρ v ⟨h1', h2', h3', h4'⟩ => ⟨h1', by simp [h2'], fun x hx => by
      simp [show x ≠ t + 3520 by omega, h3' x hx], h4'⟩)
    (fun k ρ v ⟨h1', h2', h3', h4'⟩ => ⟨h1', by simp [h2'], fun x hx => by
      simp [show x ≠ t + 3521 by omega, h3' x hx], h4'⟩)
    ⟨by simpa using hP, by simpa using hpos, fun _ _ => rfl, fun _ _ => rfl⟩
    (fun k ρ hk ⟨hA, hpo, hV, hB⟩ hi hl ho => ?_)
    (fun c ρ hc ⟨hA, hpo, hV, hB⟩ _ _ _ _ => ⟨?_, by simpa using hA, by simpa using hpo, hV, hB⟩)
  · have hlo' : ρ.var lo = σ.var lo := hV lo hlo
    have hd' : ρ.var d = dv := (hV d hd).trans hdv
    have hF' : ρ.arr F = σ.arr F := hB F hF
    have hT' : ρ.arr (a + 1032) = tab (n + 1) (offs ls) := (hB _ (by omega)).trans hT
    have hE' : ρ.arr (a + 1033) = ls.flatten := (hB _ (by omega)).trans hE
    have hk' := hU k hk
    rw [List.getElem?_eq_getElem hk] at hk'
    have hlen : σ.var lo + k < (σ.arr F).length := (List.getElem?_eq_some_iff.1 hk').1
    have hval : (σ.arr F)[σ.var lo + k]?.getD 0 = U[k] := by rw [hk']; rfl
    have hu : U[k] < n := hUn _ (List.getElem_mem hk)
    have hv1 : (tab (n + 1) (offs ls))[U[k]]?.getD 0 = offs ls U[k] := getD_tab _ (by omega)
    have hv2 : (tab (n + 1) (offs ls))[U[k] + 1]?.getD 0 = offs ls (U[k] + 1) :=
      getD_tab _ (by omega)
    have hofs : offs ls (U[k] + 1) = offs ls U[k] + len ls U[k] := offs_succ (by omega)
    have hfl : offs ls (U[k] + 1) ≤ ls.flatten.length := offs_le_length ls _
    have hfu : (f U[k]).length = len ls U[k] - dv := by simp [hf, len]
    have htk : ((U.take (k + 1)).map f).flatten = ((U.take k).map f).flatten ++ f U[k] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hs1 := hsplit (k + 1)
    rw [htk, List.length_append] at hs1
    have hofl : offs ls U[k] + len ls U[k] ≤ ls.flatten.length := hofs ▸ hfl
    wp_simp [hi, hlo', hF', hval, hT', hv1, hd', ho, hv2, length_tab,
      show d ≠ t + 3524 by omega, show d ≠ t + 3523 by omega, show d ≠ t + 3522 by omega]
    refine ⟨by omega, hlen, by omega, by omega, by omega, by omega, by omega, ?_⟩
    refine (seg_wp (L := L ++ ((U.take k).map f).flatten) (S := f U[k]) (n := n) (W := W)
      (by omega) (by omega) (by omega) (by simp [ho]) (by simp [hfu, hofs]; omega)
      (fun k' hk' => ?_) (fun v hv => ?_) (by simpa using hA) (by simp [hpo])
      (by simp [hfu, hofs]; omega) (by rw [List.length_append]; omega) hw).mono
      fun c τ ⟨hc, hA', hpo', hV', hB'⟩ => ⟨?_, ?_, ?_, fun x hx => ?_, fun B hB'' => ?_⟩
    · have hk2 : dv + k' < len ls U[k] := by omega
      simp only [HState.setVar_arr, HState.setVar_var, Function.update_apply, hE']
      simp only [show t + 3524 ≠ t + 3527 by omega, show t + 3524 ≠ t + 3526 by omega,
        show t + 3524 ≠ t + 3525 by omega, ↓reduceIte]
      rw [show offs ls U[k] + dv + k' = offs ls U[k] + (dv + k') by omega,
        getElem?_flatten (by omega) hk2, hf, List.getElem?_drop,
        List.getElem?_eq_getElem (by simpa [len] using hk2)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [len] using hk2)]
    · have hv' : v ∈ ls.getD U[k] [] := List.mem_of_mem_drop hv
      rw [List.getD_eq_getElem _ _ (by omega)] at hv'
      exact hlsn _ (List.getElem_mem _) v hv'
    · have : U.getD k 0 = U[k] := List.getD_eq_getElem _ _ hk
      rw [this]
      omega
    · rw [hA', htk, List.append_assoc]
    · rw [hpo', htk]
      simp only [List.length_append]
      omega
    · rw [hV' x (by omega)]
      simp [show x ≠ t + 3527 by omega, show x ≠ t + 3526 by omega,
        show x ≠ t + 3525 by omega, show x ≠ t + 3524 by omega, show x ≠ t + 3523 by omega,
        show x ≠ t + 3522 by omega, hV x hx]
    · rw [hB' B hB'']
      simp [hB B hB'']
  · have e : ∑ k ∈ Finset.range U.length, (10 + 7 * (f (U.getD k 0)).length + 3) =
        13 * U.length + 7 * (U.map f).flatten.length := by
      rw [List.length_flatten, List.map_map, ← sum_range_getD, Finset.mul_sum,
        show 13 * U.length = ∑ _k ∈ Finset.range U.length, 13 by simp [mul_comm],
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp; ring
    omega

/-! ### The paths -/

/-- The paths: for every entry `p` of the array `a + 1034` (`t + 3541` entries), the trees at the
entries of the list `p` of the family stored by its offsets `a + 1008` and its concatenation
`a + 1009` (`t + 3540` holds `0`). -/
def paths (t a : ℕ) : Stmt :=
  forLoop (t + 3530) (t + 3541) (t + 3531) (t + 4) <|
    .seq (.load (t + 3532) (a + 1034) (t + 3530)) <|
    .seq (.load (t + 3533) (a + 1008) (t + 3532)) <|
    .seq (.alu .add (t + 3534) (t + 3532) (t + 4)) <|
    .seq (.load (t + 3535) (a + 1008) (t + 3534)) <|
    .seq (.alu .sub (t + 3536) (t + 3535) (t + 3533)) <|
      trees t a (a + 1009) (t + 3533) (t + 3536) (t + 3540)

/-- The trees of the paths: for every entry `p` of `Ps`, the lists of `ls` at the entries of the
list `p` of `is`. -/
def pathTrees (ls is : List (List ℕ)) (Ps : List ℕ) : List ℕ :=
  (Ps.map fun p => ((is.getD p []).map fun u => ls.getD u []).flatten).flatten

/-- **The paths.** The trees of the paths are appended to the list `L` whose labels are in
`a + 1037`; only the variables `t + 3510, …, t + 3539` and the array `a + 1037` change. -/
theorem paths_wp {t a n A W : ℕ} {L Ps : List ℕ} {ls is : List (List ℕ)} {σ : HState}
    (h1 : σ.var (t + 4) = 1) (hN : σ.var (t + 3541) = Ps.length) (h0 : σ.var (t + 3540) = 0)
    (hPs : σ.arr (a + 1034) = Ps) (hPA : ∀ p ∈ Ps, p < A)
    (his : is.length = A) (hisn : ∀ l ∈ is, ∀ u ∈ l, u < n)
    (hO : σ.arr (a + 1008) = tab (A + 1) (offs is)) (hI : σ.arr (a + 1009) = is.flatten)
    (hls : ls.length = n) (hlsn : ∀ l ∈ ls, ∀ v ∈ l, v < n)
    (hT : σ.arr (a + 1032) = tab (n + 1) (offs ls)) (hE : σ.arr (a + 1033) = ls.flatten)
    (hP : σ.arr (a + 1037) = tab n (labOf L)) (hpos : σ.var (t + 3510) = L.length)
    (hW1 : Ps.length + A + is.flatten.length + ls.flatten.length + n + 1 ≤ W)
    (hW2 : L.length + (pathTrees ls is Ps).length ≤ W) (hw : W + 1 < 2 ^ w) :
    WP w (paths t a) (fun c τ =>
      c ≤ 11 * Ps.length + 13 * (Ps.map fun p => is.getD p []).flatten.length +
        7 * (pathTrees ls is Ps).length + 3 ∧
      τ.arr (a + 1037) = tab n (labOf (L ++ pathTrees ls is Ps)) ∧
      τ.var (t + 3510) = L.length + (pathTrees ls is Ps).length ∧
      (∀ x, ¬ (t + 3510 ≤ x ∧ x < t + 3540) → τ.var x = σ.var x) ∧
      ∀ B, B ≠ a + 1037 → τ.arr B = σ.arr B) σ := by
  set g : ℕ → List ℕ := fun p => ((is.getD p []).map fun u => ls.getD u []).flatten with hg
  have hpt : ∀ P : List ℕ, pathTrees ls is P = (P.map g).flatten := fun _ => rfl
  have hsplit : ∀ j, (Ps.map g).flatten.length =
      ((Ps.take j).map g).flatten.length + ((Ps.drop j).map g).flatten.length := fun j => by
    conv_lhs => rw [← List.take_append_drop j Ps]
    rw [List.map_append, List.flatten_append, List.length_append]
  rw [hpt] at hW2 ⊢
  refine forLoop_wp Ps.length (fun k ρ =>
      ρ.arr (a + 1037) = tab n (labOf (L ++ ((Ps.take k).map g).flatten)) ∧
      ρ.var (t + 3510) = L.length + ((Ps.take k).map g).flatten.length ∧
      (∀ x, ¬ (t + 3510 ≤ x ∧ x < t + 3540) → ρ.var x = σ.var x) ∧
      ∀ B, B ≠ a + 1037 → ρ.arr B = σ.arr B)
    (fun k => 8 + 13 * (is.getD (Ps.getD k 0) []).length + 7 * (g (Ps.getD k 0)).length)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns, trees, seg, forLoop])
    (by simp [Stmt.Assigns, trees, seg, forLoop])
    (by simp [Stmt.Assigns, trees, seg, forLoop]) hN h1 (by omega)
    (fun k ρ v ⟨h1', h2', h3', h4'⟩ => ⟨h1', by simp [h2'], fun x hx => by
      simp [show x ≠ t + 3530 by omega, h3' x hx], h4'⟩)
    (fun k ρ v ⟨h1', h2', h3', h4'⟩ => ⟨h1', by simp [h2'], fun x hx => by
      simp [show x ≠ t + 3531 by omega, h3' x hx], h4'⟩)
    ⟨by simpa using hP, by simpa using hpos, fun _ _ => rfl, fun _ _ => rfl⟩
    (fun k ρ hk ⟨hA, hpo, hV, hB⟩ hi hl ho => ?_)
    (fun c ρ hc ⟨hA, hpo, hV, hB⟩ _ _ _ _ => ⟨?_, by simpa using hA, by simpa using hpo, hV, hB⟩)
  · have hPs' : ρ.arr (a + 1034) = Ps := (hB _ (by omega)).trans hPs
    have hO' : ρ.arr (a + 1008) = tab (A + 1) (offs is) := (hB _ (by omega)).trans hO
    have hval : Ps[k]?.getD 0 = Ps[k] := by rw [List.getElem?_eq_getElem hk]; rfl
    have hp : Ps[k] < A := hPA _ (List.getElem_mem hk)
    have hv1 : (tab (A + 1) (offs is))[Ps[k]]?.getD 0 = offs is Ps[k] := getD_tab _ (by omega)
    have hv2 : (tab (A + 1) (offs is))[Ps[k] + 1]?.getD 0 = offs is (Ps[k] + 1) :=
      getD_tab _ (by omega)
    have hofs : offs is (Ps[k] + 1) = offs is Ps[k] + len is Ps[k] := offs_succ (by omega)
    have hfl : offs is (Ps[k] + 1) ≤ is.flatten.length := offs_le_length is _
    have hofl : offs is Ps[k] + len is Ps[k] ≤ is.flatten.length := hofs ▸ hfl
    have htk : ((Ps.take (k + 1)).map g).flatten = ((Ps.take k).map g).flatten ++ g Ps[k] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hs1 := hsplit (k + 1)
    rw [htk, List.length_append] at hs1
    have hgp : ((is.getD Ps[k] []).map fun u => (ls.getD u []).drop 0).flatten = g Ps[k] := by
      simp [hg]
    wp_simp [hi, hPs', hval, hO', hv1, ho, hv2, length_tab]
    refine ⟨hk, by omega, by omega, by omega, by omega, ?_⟩
    refine (trees_wp (L := L ++ ((Ps.take k).map g).flatten) (U := is.getD Ps[k] []) (ls := ls)
      (n := n) (W := W) (dv := 0) (by omega) (by omega) (by omega) (by omega) (by simp [ho])
      (by simp [hofs, len]) (by simp [hV _ (show ¬ (t + 3510 ≤ t + 3540 ∧ t + 3540 < t + 3540)
        by omega), h0]) (fun k' hk' => ?_) (fun u hu => ?_) hls hlsn
      (by simp [hB _ (show a + 1032 ≠ a + 1037 by omega), hT])
      (by simp [hB _ (show a + 1033 ≠ a + 1037 by omega), hE])
      (by simpa using hA) (by simp [hpo])
      (by simp only [HState.setVar_var, Function.update_apply, ↓reduceIte,
            show t + 3533 ≠ t + 3536 by omega, show t + 3533 ≠ t + 3535 by omega,
            show t + 3533 ≠ t + 3534 by omega]
          simp only [len] at hofl; omega)
      (by rw [hgp, List.length_append]; omega) (by omega) (by omega) hw).mono
      fun c τ ⟨hc, hA', hpo', hV', hB'⟩ => ⟨?_, ?_, ?_, fun x hx => ?_, fun B hB'' => ?_⟩
    · have hk2 : k' < len is Ps[k] := by simpa [len] using hk'
      simp only [HState.setVar_arr, HState.setVar_var, Function.update_apply,
        hB _ (show a + 1009 ≠ a + 1037 by omega), hI]
      simp only [show t + 3533 ≠ t + 3536 by omega, show t + 3533 ≠ t + 3535 by omega,
        show t + 3533 ≠ t + 3534 by omega, ↓reduceIte]
      rw [getElem?_flatten (by omega) hk2, List.getElem?_eq_getElem hk',
        List.getD_eq_getElem _ _ hk']
    · have hu' : u ∈ is[Ps[k]]'(by omega) := by
        rwa [List.getD_eq_getElem _ _ (by omega)] at hu
      exact hisn _ (List.getElem_mem _) u hu'
    · have : Ps.getD k 0 = Ps[k] := List.getD_eq_getElem _ _ hk
      rw [this]
      rw [hgp] at hc
      omega
    · rw [hA', hgp, htk, List.append_assoc]
    · rw [hpo', hgp, htk]
      simp only [List.length_append]
      omega
    · rw [hV' x (by omega)]
      simp [show x ≠ t + 3536 by omega, show x ≠ t + 3535 by omega,
        show x ≠ t + 3534 by omega, show x ≠ t + 3533 by omega, show x ≠ t + 3532 by omega,
        hV x hx]
    · rw [hB' B hB'']
      simp [hB B hB'']
  · have e : ∑ k ∈ Finset.range Ps.length, (8 + 13 * (is.getD (Ps.getD k 0) []).length +
        7 * (g (Ps.getD k 0)).length + 3) = 11 * Ps.length +
          13 * (Ps.map fun p => is.getD p []).flatten.length + 7 * (Ps.map g).flatten.length := by
      rw [List.length_flatten, List.length_flatten, List.map_map, List.map_map,
        ← sum_range_getD, ← sum_range_getD, Finset.mul_sum, Finset.mul_sum,
        show 11 * Ps.length = ∑ _k ∈ Finset.range Ps.length, 11 by simp [mul_comm],
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp; ring
    omega

end GraphLinear.KernelMachine.Emit
