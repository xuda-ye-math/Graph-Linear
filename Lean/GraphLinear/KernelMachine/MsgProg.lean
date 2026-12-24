import GraphLinear.KernelMachine.MsgFacts
import GraphLinear.Routines.Queue
import GraphLinear.Structured.ForLoop

/-!
# The kernel procedure on the machine: the program of the queue of the messages

The pieces of the program of the stage `messages`, at the variable base `t` and the array base
`a` of the kernel branch. Arrays: `1004` the offsets `ko` of the kernel incidence lists, `1006`
the heads, `1007` the opposite arcs, `1013` the seed names plus one, `1014` and `1015` the
lengths and the names of the messages; the scratch arrays `1100` (the queue), `1101` (the arrival
codes) and `1102` (the seeds by name). Variables: `0` (`n`), `4` (one), `1000` (`A`), `1400` (the
number `S` of seeds) and the window `1700, …, 1799` of the stage, with the cap `R` in `1700`, the
pointers of the queue in `1701` and `1702` and `A + 1` in `1716`.

* `fwdP`: give the arcs `lo, …, lo + cnt - 1` other than `o` the message `(L, N)` and enqueue
  them (`fwd_wp`, at most `10 cnt + 3` operations);
* `blockP`: the bounds of the block of the arcs at the vertex `v`;
* `scatP`: the seeds by name (`scat_wp`);
* `seedsP`: enqueue the arcs at the seeds in the order of the names (`seeds_wp`).
-/

namespace GraphLinear.KernelMachine.MsgProg

open Structured Machine Routines MsgQueue

variable {w : ℕ}

/-- **The forwarding loop**: the arcs `lo, …, lo + cnt - 1` (`lo` in `1710`, `cnt` in `1718`)
other than `o` (in `1713`) receive the length `L` (in `1715`) and the name `N` (in `1709`) and
are enqueued. -/
def fwdP (t a : ℕ) : Stmt :=
  forLoop (t + 1717) (t + 1718) (t + 1719) (t + 4) <|
    .seq (.alu .add (t + 1712) (t + 1710) (t + 1717)) <|
    .seq (.alu .eq (t + 1714) (t + 1712) (t + 1713)) <|
    .ite (t + 1714) .skip <|
      .seq (.store (a + 1014) (t + 1712) (t + 1715)) <|
      .seq (.store (a + 1015) (t + 1712) (t + 1709)) (enq (a + 1100) (t + 1702) (t + 4) (t + 1712))

/-- The bounds of the block of the arcs at the vertex in `1705`: `lo` in `1710`, the number of
arcs in `1718`. -/
def blockP (t a : ℕ) : Stmt :=
  .seq (.load (t + 1710) (a + 1004) (t + 1705)) <| .seq (.alu .add (t + 1722) (t + 1705) (t + 4)) <|
    .seq (.load (t + 1711) (a + 1004) (t + 1722)) (.alu .sub (t + 1718) (t + 1711) (t + 1710))

/-- **The seeds by name**: `POS[sn u - 1] := u` for every seed `u`. -/
def scatP (t a : ℕ) : Stmt :=
  forLoop (t + 1723) t (t + 1724) (t + 4) <|
    .seq (.load (t + 1706) (a + 1013) (t + 1723)) <|
    .ite (t + 1706)
      (.seq (.alu .sub (t + 1706) (t + 1706) (t + 4)) (.store (a + 1102) (t + 1706) (t + 1723)))
      .skip

/-- **The arcs at the seeds**, in the order of the names, with the message `(1, name)`. -/
def seedsP (t a : ℕ) : Stmt :=
  forLoop (t + 1720) (t + 1400) (t + 1721) (t + 4) <|
    .seq (.load (t + 1705) (a + 1102) (t + 1720)) <| .seq (blockP t a) <|
    .seq (.const (t + 1715) 1) <| .seq (.alu .mul (t + 1709) (t + 1720) (t + 4)) <|
    .seq (.alu .mul (t + 1713) (t + 1000) (t + 4)) (fwdP t a)

/-- The inputs of the search, unchanged by it. -/
structure Env (t a n A S R : ℕ) (hd op sn ko : ℕ → ℕ) (ρ : HState) : Prop where
  var_n : ρ.var t = n
  var_one : ρ.var (t + 4) = 1
  var_A : ρ.var (t + 1000) = A
  var_S : ρ.var (t + 1400) = S
  var_R : ρ.var (t + 1700) = R
  var_A1 : ρ.var (t + 1716) = A + 1
  ko : ρ.arr (a + 1004) = tab (n + 1) ko
  hd : ρ.arr (a + 1006) = tab A hd
  op : ρ.arr (a + 1007) = tab A op
  sn : ρ.arr (a + 1013) = tab n sn

theorem Env.of_eq {t a n A S R : ℕ} {hd op sn ko : ℕ → ℕ} {ρ ρ' : HState}
    (h : Env t a n A S R hd op sn ko ρ) (h0 : ρ'.var t = ρ.var t)
    (h4 : ρ'.var (t + 4) = ρ.var (t + 4)) (h1000 : ρ'.var (t + 1000) = ρ.var (t + 1000))
    (h1400 : ρ'.var (t + 1400) = ρ.var (t + 1400)) (h1700 : ρ'.var (t + 1700) = ρ.var (t + 1700))
    (h1716 : ρ'.var (t + 1716) = ρ.var (t + 1716))
    (a4 : ρ'.arr (a + 1004) = ρ.arr (a + 1004)) (a6 : ρ'.arr (a + 1006) = ρ.arr (a + 1006))
    (a7 : ρ'.arr (a + 1007) = ρ.arr (a + 1007)) (a13 : ρ'.arr (a + 1013) = ρ.arr (a + 1013)) :
    Env t a n A S R hd op sn ko ρ' :=
  ⟨h0.trans h.var_n, h4.trans h.var_one, h1000.trans h.var_A, h1400.trans h.var_S,
    h1700.trans h.var_R, h1716.trans h.var_A1, a4.trans h.ko, a6.trans h.hd, a7.trans h.op,
    a13.trans h.sn⟩

theorem fwd_succ (lo k o : ℕ) :
    fwd lo (k + 1) o = fwd lo k o ++ if lo + k = o then [] else [lo + k] := by
  simp only [fwd, List.range'_concat, one_mul, List.filter_append]
  by_cases h : lo + k = o <;> simp [h]

theorem mem_fwd_range {lo cnt o x : ℕ} (h : x ∈ fwd lo cnt o) : lo ≤ x ∧ x < lo + cnt := by
  simp only [fwd, List.mem_filter, List.mem_range', one_mul] at h
  omega

/-- The state of the forwarding loop after `k` arcs. -/
structure FwdAt (t a A lo o L N : ℕ) (len nm : ℕ → ℕ) (d l : List ℕ) (k : ℕ) (ρ : HState) :
    Prop where
  var_one : ρ.var (t + 4) = 1
  var_lo : ρ.var (t + 1710) = lo
  var_o : ρ.var (t + 1713) = o
  var_L : ρ.var (t + 1715) = L
  var_N : ρ.var (t + 1709) = N
  arr_len : ρ.arr (a + 1014) = tab A (fun j => if j ∈ fwd lo k o then L else len j)
  arr_nm : ρ.arr (a + 1015) = tab A (fun j => if j ∈ fwd lo k o then N else nm j)
  queue : QueueAt (a + 1100) (t + 1701) (t + 1702) A d (l ++ fwd lo k o) ρ

theorem FwdAt.setVar {t a A lo o L N : ℕ} {len nm : ℕ → ℕ} {d l : List ℕ} {k : ℕ} {ρ : HState}
    (h : FwdAt t a A lo o L N len nm d l k ρ) {x : ℕ} (hx : x = t + 1717 ∨ x = t + 1719)
    (v : ℕ) : FwdAt t a A lo o L N len nm d l k (ρ.setVar x v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rcases hx with rfl | rfl <;>
  exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6],
    by simp [h7], h8.setVar (by omega) (by omega) v⟩

/-- **The forwarding loop.** -/
theorem fwd_wp {t a : ℕ} {ρ : HState} {A lo cnt o L N : ℕ} {len nm : ℕ → ℕ} {d l : List ℕ}
    (hone : ρ.var (t + 4) = 1) (hlo : ρ.var (t + 1710) = lo) (hcnt : ρ.var (t + 1718) = cnt)
    (ho : ρ.var (t + 1713) = o) (hL : ρ.var (t + 1715) = L) (hN : ρ.var (t + 1709) = N)
    (hlen : ρ.arr (a + 1014) = tab A len) (hnm : ρ.arr (a + 1015) = tab A nm)
    (hq : QueueAt (a + 1100) (t + 1701) (t + 1702) A d l ρ)
    (hnd : (d ++ l).Nodup) (hlt : ∀ x ∈ d ++ l, x < A)
    (hr : ∀ j ∈ List.range' lo cnt, j < A ∧ j ∉ d ++ l)
    (hw : lo + cnt + A + 1 < 2 ^ w) :
    WP w (fwdP t a) (fun c ρ' => c ≤ 10 * cnt + 3 ∧
      ρ'.arr (a + 1014) = tab A (fun j => if j ∈ fwd lo cnt o then L else len j) ∧
      ρ'.arr (a + 1015) = tab A (fun j => if j ∈ fwd lo cnt o then N else nm j) ∧
      QueueAt (a + 1100) (t + 1701) (t + 1702) A d (l ++ fwd lo cnt o) ρ') ρ := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  refine forLoop_wp_const cnt (fun k ρ => FwdAt t a A lo o L N len nm d l k ρ) 7
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns, enq]) (by simp [Stmt.Assigns, enq]) (by simp [Stmt.Assigns, enq])
    hcnt hone (by omega) (fun k ρ v h => h.setVar (Or.inl rfl) v)
    (fun k ρ v h => h.setVar (Or.inr rfl) v) ?_ (fun k ρ hk hP hi _ _ => ?_)
    fun c ρ hc hP _ _ _ _ => ⟨by omega, hP.arr_len, hP.arr_nm, hP.queue⟩
  · refine ⟨hone, hlo, ho, hL, hN, ?_, ?_, by simpa [fwd] using hq⟩
    · rw [hlen]
      exact tab_congr fun j _ => by simp [fwd]
    · rw [hnm]
      exact tab_congr fun j _ => by simp [fwd]
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hP
    have hxr : lo + k ∈ List.range' lo cnt := List.mem_range'.2 ⟨k, hk, by omega⟩
    obtain ⟨hxA, hxq⟩ := hr _ hxr
    have hxf : lo + k ∉ fwd lo k o := fun h => by have := mem_fwd_range h; omega
    by_cases hx : lo + k = o
    · wp_simp [fwdP, h2, hi, h3, hx]
      refine ⟨by omega, by omega, by omega, ?_⟩
      have e : fwd lo (k + 1) o = fwd lo k o := by rw [fwd_succ, ite_eq_left hx, List.append_nil]
      exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
        by simp [h6, e], by simp [h7, e],
        e ▸ (h8.setVar (by omega) (by omega) _).setVar (by omega) (by omega) _⟩
    · have hnd' : (d ++ (l ++ fwd lo k o)).Nodup := by
        rw [← List.append_assoc]
        refine List.nodup_append.2 ⟨hnd, nodup_fwd .., fun x hx y hy e => ?_⟩
        subst e
        have := mem_fwd_range hy
        exact (hr x (List.mem_range'.2 ⟨x - lo, by omega, by omega⟩)).2 hx
      have hlt' : ∀ y ∈ d ++ (l ++ fwd lo k o), y < A := by
        intro y hy
        rw [← List.append_assoc, List.mem_append] at hy
        rcases hy with hy | hy
        · exact hlt y hy
        · have := mem_fwd_range hy
          exact (hr y (List.mem_range'.2 ⟨y - lo, by omega, by omega⟩)).1
      have hcap : d.length + (l ++ fwd lo k o).length < A :=
        length_add_lt_of_nodup hnd' hlt' hxA (by
          rw [← List.append_assoc, List.mem_append]
          exact fun h => h.elim hxq hxf)
      simp only [List.length_append] at hcap
      wp_simp [fwdP, enq, h1, h2, hi, h3, h4, h5, h6, h7, hx, h8.var_tl, h8.length_eq,
        length_tab, set_tab]
      refine ⟨by omega, hxA, hxA, hcap, by omega, le_rfl, ?_⟩
      refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], ?_, ?_, ?_⟩
      · simp only [HState.setVar_arr, HState.setArr_arr, show a + 1014 ≠ a + 1100 by omega,
          show a + 1014 ≠ a + 1015 by omega, ↓reduceIte]
        refine tab_congr fun j _ => ?_
        rw [fwd_succ, ite_eq_right hx]
        by_cases hj : j = lo + k <;> simp [hj]
      · simp only [HState.setVar_arr, HState.setArr_arr, show a + 1015 ≠ a + 1100 by omega,
          ↓reduceIte]
        refine tab_congr fun j _ => ?_
        rw [fwd_succ, ite_eq_right hx]
        by_cases hj : j = lo + k <;> simp [hj]
      · rw [fwd_succ, ite_eq_right hx, ← List.append_assoc]
        exact (h8.enq (by omega) (by simpa using hcap) (lo + k)).of_eq (by simp) (by simp)
          (by simp)

/-! ### The seeds by name -/

theorem scat_succ (sn : ℕ → ℕ) (V x : ℕ) :
    scat sn (V + 1) x = scat sn V x + if sn V = x + 1 then V else 0 :=
  Finset.sum_range_succ _ _

theorem scat_zero (sn : ℕ → ℕ) (x : ℕ) : scat sn 0 x = 0 := rfl

/-- The state of the pass of the seeds by name after `k` vertices. -/
structure ScatAt (t a n S : ℕ) (sn : ℕ → ℕ) (k : ℕ) (ρ : HState) : Prop where
  var_n : ρ.var t = n
  var_one : ρ.var (t + 4) = 1
  arr_sn : ρ.arr (a + 1013) = tab n sn
  arr_pos : ρ.arr (a + 1102) = tab S (scat sn k)

theorem ScatAt.setVar {t a n S : ℕ} {sn : ℕ → ℕ} {k : ℕ} {ρ : HState}
    (h : ScatAt t a n S sn k ρ) {x : ℕ} (hx : x = t + 1723 ∨ x = t + 1724) (v : ℕ) :
    ScatAt t a n S sn k (ρ.setVar x v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases hx with rfl | rfl <;> exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4]⟩

/-- **The seeds by name**: the array `1102` receives the seed of every name. -/
theorem scat_wp {t a n A S R : ℕ} {tl hd op sn ko : ℕ → ℕ} {ρ : HState}
    (hN : Net n A S R tl hd op sn ko) (h0 : ρ.var t = n) (hone : ρ.var (t + 4) = 1)
    (hsn : ρ.arr (a + 1013) = tab n sn) (hpos : ρ.arr (a + 1102) = tab S fun _ => 0)
    (hw : n + S + 1 < 2 ^ w) :
    WP w (scatP t a) (fun c ρ' => c ≤ 7 * n + 3 ∧ ρ'.arr (a + 1102) = tab S (scat sn n)) ρ := by
  refine forLoop_wp_const n (fun k ρ => ScatAt t a n S sn k ρ) 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    h0 hone (by omega) (fun k ρ v h => h.setVar (Or.inl rfl) v)
    (fun k ρ v h => h.setVar (Or.inr rfl) v) ⟨h0, hone, hsn, hpos⟩ (fun k ρ hk hP hi _ _ => ?_)
    fun c ρ hc hP _ _ _ _ => ⟨by omega, hP.arr_pos⟩
  obtain ⟨h1, h2, h3, h4⟩ := hP
  have hle := hN.sn_le k hk
  by_cases hs : sn k = 0
  · wp_simp [scatP, hi, h3, getD_tab _ hk, hs, length_tab]
    refine ⟨hk, by omega, ?_⟩
    refine ⟨by simp [h1], by simp [h2], by simp [h3], ?_⟩
    simp only [HState.setVar_arr, h4]
    exact tab_congr fun x _ => by rw [scat_succ, hs]; simp
  · wp_simp [scatP, hi, h3, getD_tab _ hk, hs, h2, h4, length_tab, set_tab]
    refine ⟨hk, by omega, by omega, le_rfl, ?_⟩
    refine ⟨by simp [h1], by simp [h2], by simp [h3], ?_⟩
    simp only [HState.setArr_arr, ↓reduceIte]
    refine tab_congr fun x _ => ?_
    rw [scat_succ]
    by_cases hx : x = sn k - 1
    · subst hx
      have h0' : scat sn k (sn k - 1) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hu' := Finset.mem_range.1 hu
        split_ifs with h
        · exact absurd (hN.sn_inj u (by omega) k hk (by omega) (by omega)) (by omega)
        · rfl
      simp [h0', show sn k - 1 + 1 = sn k by omega]
    · simp [Function.update_of_ne hx, show sn k ≠ x + 1 by omega]

/-! ### The arcs at the seeds -/

theorem length_seedQ (ko sn : ℕ → ℕ) (n K : ℕ) :
    (seedQ ko sn n K).length = ∑ k ∈ Finset.range K, (ko (scat sn n k + 1) - ko (scat sn n k)) := by
  induction K with
  | zero => simp [seedQ]
  | succ K ih => rw [seedQ_succ, List.length_append, ih, Finset.sum_range_succ, List.length_range']

/-- The state of the enqueueing of the arcs at the seeds after the names below `K`. -/
structure SeedAt (t a n A S R : ℕ) (tl hd op sn ko : ℕ → ℕ) (K : ℕ) (ρ : HState) : Prop where
  env : Env t a n A S R hd op sn ko ρ
  arr_pos : ρ.arr (a + 1102) = tab S (scat sn n)
  arr_len : ρ.arr (a + 1014) = tab A (initSt ko sn tl n K).len
  arr_nm : ρ.arr (a + 1015) = tab A (initSt ko sn tl n K).nm
  queue : QueueAt (a + 1100) (t + 1701) (t + 1702) A [] (seedQ ko sn n K) ρ

theorem SeedAt.setVar {t a n A S R : ℕ} {tl hd op sn ko : ℕ → ℕ} {K : ℕ} {ρ : HState}
    (h : SeedAt t a n A S R tl hd op sn ko K ρ) {x : ℕ} (hx : x = t + 1720 ∨ x = t + 1721)
    (v : ℕ) : SeedAt t a n A S R tl hd op sn ko K (ρ.setVar x v) := by
  obtain ⟨hE, h2, h3, h4, h5⟩ := h
  rcases hx with rfl | rfl <;>
  exact ⟨hE.of_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp), by simp [h2], by simp [h3], by simp [h4],
    h5.setVar (by omega) (by omega) v⟩

/-- **The arcs at the seeds**, enqueued in the order of the names. -/
theorem seeds_wp {t a n A S R : ℕ} {tl hd op sn ko : ℕ → ℕ} {ρ : HState}
    (hN : Net n A S R tl hd op sn ko) (h : SeedAt t a n A S R tl hd op sn ko 0 ρ)
    (hw : n + 2 * A + S + 2 < 2 ^ w) :
    WP w (seedsP t a) (fun c ρ' => c ≤ 14 * S + 10 * A + 3 ∧
      SeedAt t a n A S R tl hd op sn ko S ρ') ρ := by
  have hdeg : ∀ k < S, ko (scat sn n k + 1) - ko (scat sn n k) ≤ A ∧
      ko (scat sn n k) + (ko (scat sn n k + 1) - ko (scat sn n k)) ≤ A := by
    intro k hk
    have h1 := (hN.scat_spec hk).1
    have := hN.ko_mono (show scat sn n k + 1 ≤ n by omega)
    have := hN.ko_mono (show scat sn n k ≤ scat sn n k + 1 by omega)
    rw [hN.ko_n] at *
    omega
  refine forLoop_wp S (fun K ρ => SeedAt t a n A S R tl hd op sn ko K ρ)
    (fun K => 11 + 10 * (ko (scat sn n K + 1) - ko (scat sn n K)))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns, blockP, fwdP, forLoop, enq])
    (by simp [Stmt.Assigns, blockP, fwdP, forLoop, enq])
    (by simp [Stmt.Assigns, blockP, fwdP, forLoop, enq])
    h.env.var_S h.env.var_one (by omega) (fun k ρ v h => h.setVar (Or.inl rfl) v)
    (fun k ρ v h => h.setVar (Or.inr rfl) v) h (fun K ρ hK hP hi _ _ => ?_)
    fun c ρ hc hP _ _ _ _ => ⟨?_, hP⟩
  · obtain ⟨hE, hpos, hlen, hnm, hq⟩ := hP
    obtain ⟨hv, hsv⟩ := hN.scat_spec hK
    obtain ⟨hd1, hd2⟩ := hdeg K hK
    have hnd := nodup_seedQ hN (K := K) (by omega)
    have hmem := fun j => mem_seedQ hN (K := K) (by omega) (j := j)
    wp_simp [seedsP, blockP, hi, hpos, getD_tab _ hK, length_tab, hE.ko, hE.var_one,
      getD_tab _ (show scat sn n K < n + 1 by omega),
      getD_tab _ (show scat sn n K + 1 < n + 1 by omega), hE.var_A]
    refine ⟨hK, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    refine ((fwd_wp (lo := ko (scat sn n K)) (cnt := ko (scat sn n K + 1) - ko (scat sn n K))
      (o := A) (L := 1) (N := K) (len := (initSt ko sn tl n K).len)
      (nm := (initSt ko sn tl n K).nm) (d := []) (l := seedQ ko sn n K)
      (by simp [hE.var_one]) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [hlen]) (by simp [hnm]) (hq.of_eq (by simp) (by simp) (by simp))
      (by simpa using hnd) (fun x hx => ((hmem x).1 (by simpa using hx)).1)
      (fun j hj => ?_) (by omega)).frame').mono fun c ρ' ⟨⟨hc, hlen', hnm', hq'⟩, hfr⟩ => ?_
    · obtain ⟨hjA, hjt⟩ := (mem_block hN hK).1 hj
      refine ⟨hjA, fun h' => ?_⟩
      have := ((hmem j).1 (by simpa using h')).2.2
      rw [hjt, hsv] at this
      omega
    · have e := initSt_succ hN hK
      have hfv : ∀ x, x = t ∨ x = t + 4 ∨ x = t + 1000 ∨ x = t + 1400 ∨ x = t + 1700 ∨
          x = t + 1716 ∨ x = t + 1720 → ¬ (fwdP t a).Assigns x := by
        intro x hx
        simp only [fwdP, forLoop, enq, Stmt.Assigns, not_or, not_false_eq_true, true_and]
        omega
      have hfa : ∀ B, B = a + 1004 ∨ B = a + 1006 ∨ B = a + 1007 ∨ B = a + 1013 ∨
          B = a + 1102 → ¬ (fwdP t a).Writes B := by
        intro B hB
        simp only [fwdP, forLoop, enq, Stmt.Writes, not_or, not_false_eq_true, and_true,
          true_and]
        omega
      refine ⟨by omega, ⟨hE.of_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_⟩⟩
      all_goals try first
        | (rw [hfr.var _ (hfv _ (by omega))]; simp)
        | (rw [hfr.arr _ (hfa _ (by omega))]; simp [hpos])
      · rw [hlen', ← e]
        rfl
      · rw [hnm', ← e]
        rfl
      · rw [show seedQ ko sn n (K + 1) = (initSt ko sn tl n (K + 1)).q from rfl, ← e]
        simpa [initSt] using hq'
  · have hsum : ∑ k ∈ Finset.range S, (11 + 10 * (ko (scat sn n k + 1) - ko (scat sn n k)) + 3) =
        14 * S + 10 * (seedQ ko sn n S).length := by
      rw [length_seedQ, Finset.mul_sum, Finset.sum_congr rfl (fun k _ =>
        show 11 + 10 * (ko (scat sn n k + 1) - ko (scat sn n k)) + 3 =
          14 + 10 * (ko (scat sn n k + 1) - ko (scat sn n k)) by omega),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    have hlen := length_le_of_nodup (nodup_seedQ hN (K := S) le_rfl)
      fun x hx => ((mem_seedQ hN le_rfl).1 hx).1
    omega

end GraphLinear.KernelMachine.MsgProg
