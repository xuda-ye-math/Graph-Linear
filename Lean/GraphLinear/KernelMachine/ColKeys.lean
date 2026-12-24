import GraphLinear.KernelMachine.ColKey

/-!
# The kernel procedure on the machine: the pass of the keys of the colours

For every vertex `v` (index in `1810`) the pass writes the two keys `key1`, `key2` of
`KernelMachine.ColKey` into the arrays `1106` and `1107` (`keys_wp`). Tables: `1001` the branch
flags, `1004` the offsets `ko` of the kernel incidence lists, `1007` the opposite arcs, `1013`
the seed names plus one, `1014` the lengths of the messages, `1100` the ranks `mr` of the pairs
of the messages. Variables: `1805` the constant `B`, `1807` the key `4 B` of the vertices off the
kernel, `1829` zero. At a kernel vertex that is not a seed, the inner loop (`inner_wp`, index in
`1827`) runs over its arcs `j` (from `lo` in `1815`, `cnt` arcs in `1813`) and inserts the rank of
the message of the opposite arc, when it is not missing, into the two least ranks (`insP`).
-/

namespace GraphLinear.KernelMachine.ColKeys

open Structured Machine ColIns ColKey

variable {w : ℕ}

/-- The ranks of the finite messages arriving at `v`, from the tables. -/
def arrG (ko op len mr : ℕ → ℕ) (v : ℕ) : List ℕ :=
  ((List.range' (ko v) (ko (v + 1) - ko v)).filter fun j => len (op j) ≠ 0).map
    fun j => mr (op j)

/-- The ranks seen after the first `k` arcs from `lo`. -/
def pre (op len mr : ℕ → ℕ) (lo k : ℕ) : List ℕ :=
  ((List.range' lo k).filter fun j => len (op j) ≠ 0).map fun j => mr (op j)

theorem pre_succ (op len mr : ℕ → ℕ) (lo k : ℕ) :
    pre op len mr lo (k + 1) =
      pre op len mr lo k ++ if len (op (lo + k)) ≠ 0 then [mr (op (lo + k))] else [] := by
  simp only [pre, List.range'_concat, one_mul, List.filter_append, List.map_append]
  by_cases h : len (op (lo + k)) = 0 <;> simp [h]

theorem mem_top2 {l : List ℕ} {x : ℕ} (h : x ∈ top2 l) : x ∈ l := by
  unfold top2 at h
  exact (Multiset.mem_sort _).1 (List.mem_of_mem_take h)

theorem pairwise_top2 (l : List ℕ) : (top2 l).Pairwise (· ≤ ·) :=
  (Multiset.pairwise_sort _ _).sublist (List.take_sublist _ _)

/-- The body of the inner loop. -/
def innerBody (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 1812) (t + 1815) (t + 1827)) <|
  .seq (.load (t + 1818) (a + 1007) (t + 1812)) <|
  .seq (.load (t + 1819) (a + 1014) (t + 1818)) <|
  .ite (t + 1819) (.seq (.load (t + 1820) (a + 1100) (t + 1818)) (insP t)) .skip

/-- **The inner loop** over the arcs at a vertex. -/
def innerP (t a : ℕ) : Stmt := forLoop (t + 1827) (t + 1813) (t + 1814) (t + 4) (innerBody t a)

/-- The state of the inner loop after `k` arcs. -/
structure InAt (t a A lo : ℕ) (op len mr : ℕ → ℕ) (k : ℕ) (ρ : HState) : Prop where
  var_one : ρ.var (t + 4) = 1
  var_lo : ρ.var (t + 1815) = lo
  var_zero : ρ.var (t + 1829) = 0
  arr_op : ρ.arr (a + 1007) = tab A op
  arr_len : ρ.arr (a + 1014) = tab A len
  arr_mr : ρ.arr (a + 1100) = tab A mr
  kept : Kept t (top2 (pre op len mr lo k)) ρ

theorem InAt.setVar {t a A lo : ℕ} {op len mr : ℕ → ℕ} {k : ℕ} {ρ : HState}
    (h : InAt t a A lo op len mr k ρ) {x : ℕ} (hx : x = t + 1827 ∨ x = t + 1814) (v : ℕ) :
    InAt t a A lo op len mr k (ρ.setVar x v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨h7, h8, h9⟩⟩ := h
  rcases hx with rfl | rfl <;>
  exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6],
    by simp [h7], by simp [h8], by simp [h9]⟩

theorem innerP_assigns {t a x : ℕ} (h : (innerP t a).Assigns x) :
    t + 1812 ≤ x ∧ x ≤ t + 1827 ∧ x ≠ t + 1815 ∧ x ≠ t + 1813 := by
  simp only [innerP, innerBody, forLoop, insP, Stmt.Assigns, or_false] at h
  omega

theorem innerP_writes {t a B : ℕ} : ¬ (innerP t a).Writes B := by
  simp [innerP, innerBody, forLoop, insP, Stmt.Writes]

/-- **The inner loop** leaves the two least ranks of the finite messages on the opposite arcs of
the arcs `lo, …, lo + cnt - 1`. -/
theorem inner_wp {t a A lo cnt : ℕ} {op len mr : ℕ → ℕ} {ρ : HState}
    (hone : ρ.var (t + 4) = 1) (hlo : ρ.var (t + 1815) = lo) (hcnt : ρ.var (t + 1813) = cnt)
    (hz : ρ.var (t + 1829) = 0) (hop : ρ.arr (a + 1007) = tab A op)
    (hlen : ρ.arr (a + 1014) = tab A len) (hmr : ρ.arr (a + 1100) = tab A mr)
    (hk : Kept t [] ρ) (hA : lo + cnt ≤ A) (hopA : ∀ j < A, op j < A)
    (hw : A + 1 < 2 ^ w) (hmw : ∀ i < A, mr i + 3 < 2 ^ w) :
    WP w (innerP t a) (fun c ρ' => c ≤ 18 * cnt + 3 ∧
      Kept t (top2 (pre op len mr lo cnt)) ρ') ρ := by
  refine forLoop_wp_const cnt (fun k ρ => InAt t a A lo op len mr k ρ) 15
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns, innerBody, insP]) (by simp [Stmt.Assigns, innerBody, insP])
    (by simp [Stmt.Assigns, innerBody, insP])
    hcnt hone (by omega) (fun k ρ v h => h.setVar (Or.inl rfl) v)
    (fun k ρ v h => h.setVar (Or.inr rfl) v)
    ⟨hone, hlo, hz, hop, hlen, hmr, by simpa [pre, top2] using hk⟩
    (fun k ρ hk hP hi _ _ => ?_) fun c ρ hc hP _ _ _ _ => ⟨by omega, hP.kept⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hP
  have hj : lo + k < A := by omega
  have hoj := hopA _ hj
  have e1 : (tab A op)[lo + k]?.getD 0 = op (lo + k) := getD_tab _ hj
  have e2 : (tab A len)[op (lo + k)]?.getD 0 = len (op (lo + k)) := getD_tab _ hoj
  have e3 : (tab A mr)[op (lo + k)]?.getD 0 = mr (op (lo + k)) := getD_tab _ hoj
  by_cases hl : len (op (lo + k)) = 0
  · wp_simp [innerBody, h2, hi, h4, h5, e1, e2, hl, length_tab]
    refine ⟨by omega, hj, hoj, by omega, ?_⟩
    have e : pre op len mr lo (k + 1) = pre op len mr lo k := by simp [pre_succ, hl]
    obtain ⟨k1, k2, k3⟩ := h7
    refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6],
      ?_⟩
    rw [e]
    exact ⟨by simp [k1], by simp [k2], by simp [k3]⟩
  · wp_simp [innerBody, h2, hi, h4, h5, h6, e1, e2, e3, hl, length_tab]
    refine ⟨by omega, hj, hoj, hoj, ?_⟩
    set ρ1 := (((ρ.setVar (t + 1812) (lo + k)).setVar (t + 1818) (op (lo + k))).setVar
      (t + 1819) (len (op (lo + k)))).setVar (t + 1820) (mr (op (lo + k))) with hρ1
    obtain ⟨k1, k2, k3⟩ := h7
    have hk1 : Kept t (top2 (pre op len mr lo k)) ρ1 :=
      ⟨by simp [hρ1, k1], by simp [hρ1, k2], by simp [hρ1, k3]⟩
    have hsw : ∀ y ∈ top2 (pre op len mr lo k), y < 2 ^ w := by
      intro y hy
      obtain ⟨j, hj', rfl⟩ := List.mem_map.1 (mem_top2 hy)
      have := List.mem_range'_1.1 (List.mem_filter.1 hj').1
      have := hmw _ (hopA j (by omega))
      omega
    refine (ins_wp (length_top2_le _) hk1 (by simp [hρ1]) (by simp [hρ1, h3])
      (by simp [hρ1, h1]) (hmw _ hoj) hsw (pairwise_top2 _)).frame'.mono
      fun c ρ' ⟨⟨hc, hk'⟩, hfr⟩ => ⟨by omega, ?_⟩
    have hv : ∀ x, x ≠ t + 1821 → x ≠ t + 1822 → x ≠ t + 1823 → x ≠ t + 1824 →
        ρ'.var x = ρ1.var x := fun x a1 a2 a3 a4 =>
      hfr.var x fun h => by have := insP_assigns h; omega
    have ha : ∀ B, ρ'.arr B = ρ1.arr B := fun B => hfr.arr B insP_writes
    refine ⟨by rw [hv _ (by omega) (by omega) (by omega) (by omega)]; simp [hρ1, h1],
      by rw [hv _ (by omega) (by omega) (by omega) (by omega)]; simp [hρ1, h2],
      by rw [hv _ (by omega) (by omega) (by omega) (by omega)]; simp [hρ1, h3],
      by rw [ha]; simp [hρ1, h4], by rw [ha]; simp [hρ1, h5], by rw [ha]; simp [hρ1, h6], ?_⟩
    rw [pre_succ, ite_eq_left hl, top2_append]
    exact hk'

/-! ### The pass over the vertices -/

/-- The keys of a kernel vertex that is not a seed: its arcs, the two least ranks arriving. -/
def msgCase (t a : ℕ) : Stmt :=
  .seq (.load (t + 1815) (a + 1004) (t + 1810)) <|
  .seq (.alu .add (t + 1825) (t + 1810) (t + 4)) <|
  .seq (.load (t + 1826) (a + 1004) (t + 1825)) <|
  .seq (.alu .sub (t + 1813) (t + 1826) (t + 1815)) <|
  .seq (.const (t + 1821) 0) <| .seq (.const (t + 1822) 0) <| .seq (.const (t + 1823) 0) <|
  .seq (innerP t a) <|
  .seq (.alu .add (t + 1824) (t + 1821) (t + 4)) <|
  .seq (.alu .mul (t + 1824) (t + 1824) (t + 1805)) <|
  .seq (.alu .add (t + 1824) (t + 1824) (t + 1822)) <|
  .seq (.store (a + 1106) (t + 1810) (t + 1824)) (.store (a + 1107) (t + 1810) (t + 1823))

/-- The keys of the vertex in `1810`. -/
def keyBody (t a : ℕ) : Stmt :=
  .seq (.load (t + 1816) (a + 1001) (t + 1810)) <|
  .ite (t + 1816)
    (.seq (.load (t + 1817) (a + 1013) (t + 1810)) <|
      .ite (t + 1817)
        (.seq (.alu .sub (t + 1824) (t + 1817) (t + 4)) (.store (a + 1106) (t + 1810) (t + 1824)))
        (msgCase t a))
    (.store (a + 1106) (t + 1810) (t + 1807))

/-- **The pass of the keys.** -/
def keysP (t a : ℕ) : Stmt := forLoop (t + 1810) t (t + 1811) (t + 4) (keyBody t a)

/-- The kept ranks of every vertex. -/
def tops (ko op len mr : ℕ → ℕ) (v : ℕ) : List ℕ := top2 (arrG ko op len mr v)

/-- The state of the pass of the keys after `k` vertices. -/
structure KeyAt (t a n A B : ℕ) (br ko op len mr sn : ℕ → ℕ) (k : ℕ) (ρ : HState) : Prop where
  var_n : ρ.var t = n
  var_one : ρ.var (t + 4) = 1
  var_B : ρ.var (t + 1805) = B
  var_B4 : ρ.var (t + 1807) = 4 * B
  var_zero : ρ.var (t + 1829) = 0
  arr_br : ρ.arr (a + 1001) = tab n br
  arr_ko : ρ.arr (a + 1004) = tab (n + 1) ko
  arr_op : ρ.arr (a + 1007) = tab A op
  arr_sn : ρ.arr (a + 1013) = tab n sn
  arr_len : ρ.arr (a + 1014) = tab A len
  arr_mr : ρ.arr (a + 1100) = tab A mr
  arr_k1 : ρ.arr (a + 1106) =
    tab n fun v => if v < k then key1 B br sn (tops ko op len mr) v else 0
  arr_k2 : ρ.arr (a + 1107) =
    tab n fun v => if v < k then key2 br sn (tops ko op len mr) v else 0

theorem KeyAt.setVar {t a n A B : ℕ} {br ko op len mr sn : ℕ → ℕ} {k : ℕ} {ρ : HState}
    (h : KeyAt t a n A B br ko op len mr sn k ρ) {x : ℕ} (hx : x = t + 1810 ∨ x = t + 1811)
    (v : ℕ) : KeyAt t a n A B br ko op len mr sn k (ρ.setVar x v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  rcases hx with rfl | rfl <;>
  exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6],
    by simp [h7], by simp [h8], by simp [h9], by simp [h10], by simp [h11], by simp [h12],
    by simp [h13]⟩

theorem sum_range_sub {ko : ℕ → ℕ} (hko : Monotone ko) (N : ℕ) :
    ∑ v ∈ Finset.range N, (ko (v + 1) - ko v) = ko N - ko 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have := hko (Nat.zero_le N)
    have := hko (show N ≤ N + 1 by omega)
    omega

end GraphLinear.KernelMachine.ColKeys
