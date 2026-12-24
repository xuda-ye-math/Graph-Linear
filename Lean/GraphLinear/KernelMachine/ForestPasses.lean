import GraphLinear.KernelMachine.ForestOrder
import GraphLinear.Routines.Keeps
import GraphLinear.Structured.ForLoop
import GraphLinear.Structured.Runs

/-!
# The set-up passes of the ranking of a rooted forest

The passes before the levels, on the variables `t, …, t + 17` (`t` holds `0`, `t + 1` holds `1`,
`t + 2` holds `N + 1`) and on arrays at the base `a`:

* `keyPass`: the parent keys `KEY = a` (`pk`), branch-free;
* `rootPass`: the roots, the block of the key `0` of the counting sort `OUT = a + 3` by parent
  keys, are copied to the front of the queue `ORD = a + 4`;
* `bfsPass`: the queue: for every position `i`, the children of the vertex `ORD[i]`, a block of
  `OUT` delimited by the block ends `C = a + 2`, are appended to `ORD`, and their depth, one more
  than the depth of `ORD[i]` (`DV = a + 5`), is recorded; at the end `ORD` is the breadth-first
  order `bfs` and `DV` the depths;
* `cntPass`: the number of vertices of each depth (`CNT = a + 6`).
-/

namespace GraphLinear.KernelMachine.ForestRank

open Structured Structured.Incidence Routines

variable {w : ℕ}

/-! ### The parent keys -/

/-- One round of the key pass: `KEY[v] := par[v] · [0 < par[v]] · [par[v] < N + 1]`. -/
def keyRound (t a PAR : ℕ) : Stmt :=
  .seq (.load (t + 5) PAR (t + 3)) <| .seq (.alu .lt (t + 6) t (t + 5)) <|
    .seq (.alu .lt (t + 7) (t + 5) (t + 2)) <| .seq (.alu .mul (t + 6) (t + 6) (t + 7)) <|
    .seq (.alu .mul (t + 5) (t + 5) (t + 6)) (.store a (t + 3) (t + 5))

/-- The key pass over the `N` vertices (`N` in `nv`). -/
def keyPass (t a nv PAR : ℕ) : Stmt := forLoop (t + 3) nv (t + 4) (t + 1) (keyRound t a PAR)

theorem pk_eq_mul (N : ℕ) (par : ℕ → ℕ) (x : ℕ) :
    par x * ((if 0 < par x then 1 else 0) * (if par x < N + 1 then 1 else 0)) = pk N par x := by
  unfold pk
  split_ifs <;> simp_all <;> omega

/-- The key pass writes the parent keys, in at most `9 N + 3` operations. -/
theorem keyPass_wp {t a nv PAR N : ℕ} {par : ℕ → ℕ} {σ : HState}
    (hnv : nv < t ∨ t + 8 ≤ nv) (hPa : PAR ≠ a) (h0 : σ.var t = 0) (h1 : σ.var (t + 1) = 1)
    (h2 : σ.var (t + 2) = N + 1) (hN : σ.var nv = N) (hP : σ.arr PAR = tab N par)
    (hK : (σ.arr a).length = N) (hw : N + 2 < 2 ^ w) :
    WP w (keyPass t a nv PAR) (fun c τ => c ≤ 9 * N + 3 ∧ τ.arr a = tab N (pk N par) ∧
      Keeps (win t 3 8) (· = a) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine ((?_ : WP w (keyPass t a nv PAR) (fun c τ => c ≤ 9 * N + 3 ∧
      τ.arr a = tab N (pk N par)) σ).frame'.used_frame fun B _ => by
        simp [keyPass, forLoop, keyRound, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hτ⟩, hf⟩, hu⟩ => ⟨hc, hτ, hf.keeps (fun x h => by
        simp only [keyPass, forLoop, keyRound, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by simpa [keyPass, forLoop, keyRound, Stmt.Writes] using h)
      (by simp [keyPass, forLoop, keyRound, Stmt.Reads])
      (by simp [keyPass, forLoop, keyRound, Stmt.Prints])
      (by simp [keyPass, forLoop, keyRound, Stmt.Moves]), hf.live, hu⟩
  refine forLoop_wp_const N (fun k ρ => ρ.var t = 0 ∧ ρ.var (t + 2) = N + 1 ∧
      ρ.arr PAR = tab N par ∧
      ρ.arr a = tab N (fun v => if v < k then pk N par v else (σ.arr a)[v]?.getD 0)) 6
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [keyRound, Stmt.Assigns]) (by simp only [keyRound, Stmt.Assigns, or_false]; omega)
    (by simp [keyRound, Stmt.Assigns]) hN h1 (by omega)
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨h0, h2, hP, ?_⟩ (fun k ρ hk ⟨h0', h2', hP', hK'⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨_, _, _, hK'⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab hK
  · wp_simp [keyRound, hi, h0', h2', hP', hK', hPa, getD_tab _ hk, set_tab]
    refine ⟨by simpa using hk, by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega, ?_, by simpa using hk, ?_⟩
    · rw [pk_eq_mul]
      have := pk_lt N par k
      omega
    · refine ⟨by omega, tab_congr fun v _ => ?_⟩
      rw [pk_eq_mul, Function.update_apply]
      by_cases h₁ : v = k
      · subst h₁; simp
      · simp only [h₁, ↓reduceIte]
        split_ifs <;> first | rfl | omega
  · rw [hK']
    exact tab_congr fun v hv => by simp [hv]

/-! ### The roots -/

/-- The roots: `r := C[0]`, `ORD[k] := OUT[k]` for `k < r`, and the tail `t + 7 := r`. -/
def rootPass (t a : ℕ) : Stmt :=
  .seq (.load (t + 5) (a + 2) t) <| .seq (forLoop (t + 3) (t + 5) (t + 4) (t + 1)
    (.seq (.load (t + 6) (a + 3) (t + 3)) (.store (a + 4) (t + 3) (t + 6))))
    (.alu .add (t + 7) (t + 5) t)

/-- The root pass copies the first `r = C[0]` entries of `OUT` to the queue. -/
theorem rootPass_wp {t a N r : ℕ} {cc out : ℕ → ℕ} {σ : HState} (h0 : σ.var t = 0)
    (h1 : σ.var (t + 1) = 1) (hC : σ.arr (a + 2) = tab (N + 1) cc) (hr : cc 0 = r)
    (hrN : r ≤ N) (hO : σ.arr (a + 3) = tab N out) (hQ : σ.arr (a + 4) = tab N fun _ => 0)
    (hw : N + 1 < 2 ^ w) :
    WP w (rootPass t a) (fun c τ => c ≤ 5 * N + 5 ∧
      τ.arr (a + 4) = tab N (fun j => if j < r then out j else 0) ∧ τ.var (t + 7) = r ∧
      Keeps (win t 3 8) (· = a + 4) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine ((?_ : WP w (rootPass t a) (fun c τ => c ≤ 5 * N + 5 ∧
      τ.arr (a + 4) = tab N (fun j => if j < r then out j else 0) ∧ τ.var (t + 7) = r)
        σ).frame'.used_frame fun B _ => by simp [rootPass, forLoop, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hτ, h7⟩, hf⟩, hu⟩ => ⟨hc, hτ, h7, hf.keeps (fun x h => by
        simp only [rootPass, forLoop, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by simpa [rootPass, forLoop, Stmt.Writes] using h)
      (by simp [rootPass, forLoop, Stmt.Reads]) (by simp [rootPass, forLoop, Stmt.Prints])
      (by simp [rootPass, forLoop, Stmt.Moves]), hf.live, hu⟩
  have hC0 : (σ.arr (a + 2))[σ.var t]?.getD 0 = r := by rw [hC, h0, getD_tab _ (by omega), hr]
  rw [rootPass, wp_seq, wp_load]
  refine ⟨by rw [hC, h0]; simp, ?_⟩
  rw [hC0, wp_seq]
  refine forLoop_wp_const r (fun k ρ => ρ.var t = 0 ∧ ρ.var (t + 5) = r ∧
      ρ.arr (a + 3) = tab N out ∧
      ρ.arr (a + 4) = tab N (fun j => if j < k then out j else 0)) 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    (by simp) (by simp [h1]) (by omega) (fun k ρ v h => by simpa using h)
    (fun k ρ v h => by simpa using h) ⟨by simp [h0], by simp, by simp [hO], ?_⟩
    (fun k ρ hk ⟨h0', h5', hO', hQ'⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨h0', h5', _, hQ'⟩ _ _ _ _ => ?_)
  · simp [hQ]
  · wp_simp [hi, h0', h5', hO', hQ', getD_tab _ (show k < N by omega), set_tab]
    refine ⟨by simp; omega, by simp; omega, le_rfl, tab_congr fun j _ => ?_⟩
    rw [Function.update_apply]
    by_cases h₁ : j = k
    · subst h₁; simp
    · simp only [h₁, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · wp_simp [h0', h5']
    exact ⟨by omega, by omega, hQ'⟩

/-! ### The queue -/

/-- The queue holding the prefix of length `T` of the breadth-first order (zeros after it). -/
def ordF (N : ℕ) (par : ℕ → ℕ) (T j : ℕ) : ℕ := if j < T then (bfs N par).getD j 0 else 0

/-- The depths of the vertices of the prefix of length `T` (zeros elsewhere). -/
def dvF (N : ℕ) (par mark : ℕ → ℕ) (T v : ℕ) : ℕ :=
  if v ∈ (bfs N par).take T then dep N par mark v else 0

/-- The block ends of the counting sort by parent keys: `ends u` is the end of the block of the
key `u`, the start of the children of `u`. -/
def ends (N : ℕ) (par : ℕ → ℕ) (c : ℕ) : ℕ := off (keyed (pk N par) (List.range N)) (c + 1)

variable {N : ℕ} {par mark : ℕ → ℕ}

theorem ends_eq (c : ℕ) : ends N par c = ((List.range (c + 1)).flatMap (blk N par)).length :=
  off_keyed_pk (c + 1)

theorem ends_succ (u : ℕ) : ends N par (u + 1) = ends N par u + (ch N par u).length := by
  rw [ends_eq, ends_eq, show List.range (u + 1 + 1) = List.range (u + 1) ++ [u + 1] from
    List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
  rfl

theorem ends_le {c : ℕ} (hc : c ≤ N) : ends N par c ≤ N := by
  have h : ends N par N = N := by
    rw [ends_eq, ← sortIdx_pk, length_sortIdx fun i _ => pk_lt N par i]
  calc ends N par c ≤ ends N par N := off_mono _ (by omega)
    _ = N := h

theorem getD_out {u j : ℕ} (hu : u < N) (hj : j < (ch N par u).length) :
    (sortIdx (pk N par) (N + 1) N)[ends N par u + j]?.getD 0 = (ch N par u).getD j 0 := by
  have h := getD_flatMap_range (blk N par) (K := N + 1) (c := u + 1) (by omega) hj
  rw [← List.getD_eq_getElem?_getD, sortIdx_pk, ends_eq]
  exact h

theorem getD_out_root {j : ℕ} (hj : j < (blk N par 0).length) :
    (sortIdx (pk N par) (N + 1) N)[j]?.getD 0 = (blk N par 0).getD j 0 := by
  have h := getD_flatMap_range (blk N par) (K := N + 1) (c := 0) (by omega) hj
  rw [← List.getD_eq_getElem?_getD, sortIdx_pk]
  simpa using h

theorem tl_zero : tl N par 0 = (blk N par 0).length := by simp [tl]

theorem getD_bfs_root (hac : (forestOf N par mark).Acyclic) {j : ℕ}
    (hj : j < (blk N par 0).length) : (bfs N par).getD j 0 = (blk N par 0).getD j 0 := by
  rw [bfs_eq hac, List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
    ← List.getD_eq_getElem?_getD]

theorem ordF_of_lt {T j : ℕ} (h : j < T) : ordF N par T j = (bfs N par).getD j 0 := by
  simp [ordF, h]

theorem update_ordF (T : ℕ) :
    Function.update (ordF N par T) T ((bfs N par).getD T 0) = ordF N par (T + 1) := by
  funext j
  rw [Function.update_apply]
  by_cases h : j = T
  · subst h; simp [ordF]
  · simp only [h, ↓reduceIte, ordF]
    split_ifs <;> first | rfl | omega

theorem dvF_of_lt (hac : (forestOf N par mark).Acyclic) {T i : ℕ} (hi : i < T) (hiN : i < N) :
    dvF N par mark T ((bfs N par).getD i 0) = dep N par mark ((bfs N par).getD i 0) := by
  have hi' : i < (bfs N par).length := by rw [length_bfs hac]; exact hiN
  have hm : (bfs N par).getD i 0 ∈ (bfs N par).take T := by
    rw [List.getD_eq_getElem _ _ hi']
    exact List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
  simp only [dvF, hm, ↓reduceIte]

theorem update_dvF (hac : (forestOf N par mark).Acyclic) {T : ℕ} (hT : T < N) :
    Function.update (dvF N par mark T) ((bfs N par).getD T 0)
      (dep N par mark ((bfs N par).getD T 0)) = dvF N par mark (T + 1) := by
  have hT' : T < (bfs N par).length := by rw [length_bfs hac]; exact hT
  funext v
  rw [Function.update_apply]
  simp only [dvF, List.take_add_one, List.getElem?_eq_getElem hT', Option.toList_some,
    List.mem_append, List.mem_singleton, List.getD_eq_getElem _ _ hT']
  by_cases h : v = (bfs N par)[T]
  · simp [h]
  · simp [h]

theorem dvF_tl_zero (hac : (forestOf N par mark).Acyclic) :
    dvF N par mark (tl N par 0) = fun _ => 0 := by
  funext v
  rw [dvF, take_tl hac]
  simp only [List.take_zero, List.flatMap_nil, List.append_nil]
  split_ifs with h
  · exact ((mem_lv hac 0 v).1 h).2
  · rfl

theorem sum_ch (hac : (forestOf N par mark).Acyclic) {k : ℕ} (hk : k ≤ N) :
    ∑ i ∈ Finset.range k, (ch N par ((bfs N par).getD i 0)).length + tl N par 0 =
      tl N par k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, tl_succ (by rw [length_bfs hac]; omega), ← ih (by omega)]
    omega

/-- One step of the queue: `ORD[tail] := OUT[lo + j]`, `DV[ORD[tail]] := du`, `tail + 1`. -/
def childRound (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 16) (t + 9) (t + 14)) <| .seq (.load (t + 17) (a + 3) (t + 16)) <|
    .seq (.store (a + 4) (t + 7) (t + 17)) <| .seq (.store (a + 5) (t + 17) (t + 13))
      (.alu .add (t + 7) (t + 7) (t + 1))

/-- One round of the queue: append the children of `u = ORD[i]`, the entries
`OUT[C[u]], …, OUT[C[u + 1] - 1]`, with the depth `DV[u] + 1`. -/
def bfsRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 8) (a + 4) (t + 3)) <| .seq (.load (t + 9) (a + 2) (t + 8)) <|
    .seq (.alu .add (t + 10) (t + 8) (t + 1)) <| .seq (.load (t + 11) (a + 2) (t + 10)) <|
    .seq (.alu .sub (t + 12) (t + 11) (t + 9)) <| .seq (.load (t + 13) (a + 5) (t + 8)) <|
    .seq (.alu .add (t + 13) (t + 13) (t + 1))
      (forLoop (t + 14) (t + 12) (t + 15) (t + 1) (childRound t a))

/-- The queue over the `N` positions (`N` in `nv`). -/
def bfsPass (t a nv : ℕ) : Stmt := forLoop (t + 3) nv (t + 4) (t + 1) (bfsRound t a)

theorem bfsPass_core {t a nv : ℕ} {σ : HState} (hac : (forestOf N par mark).Acyclic)
    (hnv : nv < t ∨ t + 18 ≤ nv) (h1 : σ.var (t + 1) = 1) (hN : σ.var nv = N)
    (hC : σ.arr (a + 2) = tab (N + 1) (ends N par))
    (hO : σ.arr (a + 3) = sortIdx (pk N par) (N + 1) N)
    (hQ : σ.arr (a + 4) = tab N (ordF N par (tl N par 0)))
    (hD : σ.arr (a + 5) = tab N (dvF N par mark (tl N par 0)))
    (hT : σ.var (t + 7) = tl N par 0) (hw : N + 2 < 2 ^ w) :
    WP w (bfsPass t a nv) (fun c τ => c ≤ 21 * N + 3 ∧
      τ.arr (a + 4) = tab N (fun j => (bfs N par).getD j 0) ∧
      τ.arr (a + 5) = tab N (dep N par mark)) σ := by
  have hlen := length_bfs hac
  have hlt : ∀ i < N, (bfs N par).getD i 0 < N := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (mem_bfs hac).1 (List.getElem_mem _)
  refine forLoop_wp N (fun i ρ => ρ.var (t + 7) = tl N par i ∧
      ρ.arr (a + 2) = tab (N + 1) (ends N par) ∧ ρ.arr (a + 3) = sortIdx (pk N par) (N + 1) N ∧
      ρ.arr (a + 4) = tab N (ordF N par (tl N par i)) ∧
      ρ.arr (a + 5) = tab N (dvF N par mark (tl N par i)))
    (fun i => 8 * (ch N par ((bfs N par).getD i 0)).length + 10)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [bfsRound, childRound, forLoop, Stmt.Assigns])
    (by simp only [bfsRound, childRound, forLoop, Stmt.Assigns, false_or]; omega)
    (by simp [bfsRound, childRound, forLoop, Stmt.Assigns]) hN h1 (by omega)
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨hT, hC, hO, hQ, hD⟩ (fun i ρ hi ⟨hT', hC', hO', hQ', hD'⟩ hii _ h1' => ?_)
    (fun c ρ hc ⟨hT', _, _, hQ', hD'⟩ _ _ _ _ => ⟨?_, ?_, ?_⟩)
  · have hu := hlt i hi
    have hiT := lt_tl hac hi
    wp_simp [bfsRound, hii, hQ', hC', hD', h1', getD_tab _ hi, ordF_of_lt hiT,
      getD_tab _ (show (bfs N par).getD i 0 < N + 1 by omega),
      getD_tab _ (show (bfs N par).getD i 0 + 1 < N + 1 by omega), ends_succ,
      getD_tab _ hu, dvF_of_lt hac hiT hi]
    have hdu := dep_lt hac hu
    have hle := ends_le (par := par) (show (bfs N par).getD i 0 + 1 ≤ N by omega)
    rw [ends_succ] at hle
    have hTN := tl_le hac (i + 1)
    rw [tl_succ (by omega)] at hTN
    generalize hU : (bfs N par).getD i 0 = u at *
    refine ⟨by simp; omega, by simp; omega, by omega, by simp; omega, by omega, by simp; omega,
      by omega, ?_⟩
    refine forLoop_wp_const (ch N par u).length (fun j ρ' => ρ'.var (t + 7) = tl N par i + j ∧
        ρ'.var (t + 9) = ends N par u ∧ ρ'.var (t + 13) = dep N par mark u + 1 ∧
        ρ'.arr (a + 2) = tab (N + 1) (ends N par) ∧
        ρ'.arr (a + 3) = sortIdx (pk N par) (N + 1) N ∧
        ρ'.arr (a + 4) = tab N (ordF N par (tl N par i + j)) ∧
        ρ'.arr (a + 5) = tab N (dvF N par mark (tl N par i + j))) 5
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [childRound, Stmt.Assigns]) (by simp [childRound, Stmt.Assigns])
      (by simp [childRound, Stmt.Assigns]) (by simp) (by simp [h1']) (by omega)
      (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
      (by simp [hT', hC', hO', hQ', hD']) (fun j ρ' hj ⟨h7, h9, h13, hC'', hO'', hQ'', hD''⟩
        hjj _ h1'' => ?_) (fun c' ρ' hc' ⟨h7, _, _, hC'', hO'', hQ'', hD''⟩ _ _ _ _ => ?_)
    · have hc := getD_tl hac hi (by rw [hU]; exact hj)
      rw [hU] at hc
      have hcm : (ch N par u).getD j 0 ∈ ch N par u :=
        List.getD_eq_getElem _ _ hj ▸ List.getElem_mem hj
      have hcN : (ch N par u).getD j 0 < N := (mem_blk.1 hcm).1
      have hdc := dep_of_mem_ch hac (show u < N by omega) hcm
      have hTj : tl N par i + j < N := by omega
      wp_simp [childRound, hjj, h7, h9, h13, h1'', hO'', hQ'', hD'',
        getD_out (show u < N by omega) hj, set_tab]
      refine ⟨by omega, by rw [length_sortIdx fun i _ => pk_lt N par i]; omega,
        by rw [length_tab]; omega, by rw [length_tab]; exact hcN, by omega, le_rfl, by omega,
        hC'', ?_, ?_⟩
      · rw [← hc, ← Nat.add_assoc, update_ordF]
      · rw [← hdc, ← hc, ← Nat.add_assoc, update_dvF hac hTj]
    · refine ⟨by omega, ?_⟩
      rw [tl_succ (by omega), hU]
      exact ⟨h7, hC'', hO'', hQ'', hD''⟩
  · have hs := sum_ch hac (le_refl N)
    rw [tl_N hac] at hs
    have e : ∑ i ∈ Finset.range N, (8 * (ch N par ((bfs N par).getD i 0)).length + 10 + 3) =
        8 * ∑ i ∈ Finset.range N, (ch N par ((bfs N par).getD i 0)).length + 13 * N := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
      ring
    omega
  · rw [hQ', tl_N hac]
    exact tab_congr fun j hj => ordF_of_lt hj
  · rw [hD', tl_N hac]
    refine tab_congr fun v hv => ?_
    rw [dvF, List.take_of_length_le (by omega)]
    simp [mem_bfs hac, hv]

/-- The queue: `ORD` becomes the breadth-first order and `DV` the depths, in at most
`21 N + 3` operations; only the variables `t + 3, …, t + 17` and the arrays `ORD`, `DV`
change. -/
theorem bfsPass_wp {t a nv : ℕ} {σ : HState} (hac : (forestOf N par mark).Acyclic)
    (hnv : nv < t ∨ t + 18 ≤ nv) (h1 : σ.var (t + 1) = 1) (hN : σ.var nv = N)
    (hC : σ.arr (a + 2) = tab (N + 1) (ends N par))
    (hO : σ.arr (a + 3) = sortIdx (pk N par) (N + 1) N)
    (hQ : σ.arr (a + 4) = tab N (ordF N par (tl N par 0)))
    (hD : σ.arr (a + 5) = tab N (dvF N par mark (tl N par 0)))
    (hT : σ.var (t + 7) = tl N par 0) (hw : N + 2 < 2 ^ w) :
    WP w (bfsPass t a nv) (fun c τ => c ≤ 21 * N + 3 ∧
      τ.arr (a + 4) = tab N (fun j => (bfs N par).getD j 0) ∧
      τ.arr (a + 5) = tab N (dep N par mark) ∧
      Keeps (win t 3 18) (fun B => B = a + 4 ∨ B = a + 5) σ τ ∧ τ.live = σ.live ∧
      τ.used = σ.used) σ :=
  (((bfsPass_core hac hnv h1 hN hC hO hQ hD hT hw).frame').used_frame fun B _ => by
      simp [bfsPass, bfsRound, childRound, forLoop, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hQ', hD'⟩, hf⟩, hu⟩ => ⟨hc, hQ', hD', hf.keeps (fun x h => by
        simp only [bfsPass, bfsRound, childRound, forLoop, Stmt.Assigns, false_or] at h
        simp only [win]; omega)
      (fun B h => by
        simp only [bfsPass, bfsRound, childRound, forLoop, Stmt.Writes, false_or,
          or_false] at h
        omega)
      (by simp [bfsPass, bfsRound, childRound, forLoop, Stmt.Reads])
      (by simp [bfsPass, bfsRound, childRound, forLoop, Stmt.Prints])
      (by simp [bfsPass, bfsRound, childRound, forLoop, Stmt.Moves]), hf.live, hu⟩

/-! ### The sizes of the levels -/

/-- One round of the counting pass: `CNT[DV[v]] += 1`. -/
def cntRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 5) (a + 5) (t + 3)) <| .seq (.load (t + 6) (a + 6) (t + 5)) <|
    .seq (.alu .add (t + 6) (t + 6) (t + 1)) (.store (a + 6) (t + 5) (t + 6))

/-- The counting pass over the `N` vertices (`N` in `nv`). -/
def cntPass (t a nv : ℕ) : Stmt := forLoop (t + 3) nv (t + 4) (t + 1) (cntRound t a)

/-- The counting pass writes the number of vertices of each value of `DV`, in at most
`7 N + 3` operations. -/
theorem cntPass_wp {t a nv : ℕ} {dv : ℕ → ℕ} {σ : HState} (hnv : nv < t ∨ t + 8 ≤ nv)
    (h1 : σ.var (t + 1) = 1) (hN : σ.var nv = N) (hD : σ.arr (a + 5) = tab N dv)
    (hdv : ∀ v < N, dv v < N) (hC : σ.arr (a + 6) = tab N fun _ => 0) (hw : N + 1 < 2 ^ w) :
    WP w (cntPass t a nv) (fun c τ => c ≤ 7 * N + 3 ∧
      τ.arr (a + 6) = tab N (fun d => ((List.range N).filter fun v => dv v = d).length) ∧
      Keeps (win t 3 8) (· = a + 6) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine ((?_ : WP w (cntPass t a nv) (fun c τ => c ≤ 7 * N + 3 ∧
      τ.arr (a + 6) = tab N (fun d => ((List.range N).filter fun v => dv v = d).length))
        σ).frame'.used_frame fun B _ => by simp [cntPass, forLoop, cntRound, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hτ⟩, hf⟩, hu⟩ => ⟨hc, hτ, hf.keeps (fun x h => by
        simp only [cntPass, forLoop, cntRound, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by simpa [cntPass, forLoop, cntRound, Stmt.Writes] using h)
      (by simp [cntPass, forLoop, cntRound, Stmt.Reads])
      (by simp [cntPass, forLoop, cntRound, Stmt.Prints])
      (by simp [cntPass, forLoop, cntRound, Stmt.Moves]), hf.live, hu⟩
  refine forLoop_wp_const N (fun k ρ => ρ.arr (a + 5) = tab N dv ∧
      ρ.arr (a + 6) = tab N (fun d => ((List.range k).filter fun v => dv v = d).length)) 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [cntRound, Stmt.Assigns]) (by simp only [cntRound, Stmt.Assigns, or_false]; omega)
    (by simp [cntRound, Stmt.Assigns]) hN h1 hw
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨hD, by simp [hC]⟩ (fun k ρ hk ⟨hD', hC'⟩ hi _ h1' => ?_)
    (fun c ρ hc ⟨_, hC'⟩ _ _ _ _ => ⟨by omega, hC'⟩)
  have hk' := hdv k hk
  have hle := List.length_filter_le (fun v => decide (dv v = dv k)) (List.range k)
  rw [List.length_range] at hle
  wp_simp [cntRound, hi, hD', hC', h1', getD_tab _ hk, getD_tab _ hk', set_tab]
  refine ⟨by simp; omega, by simp; omega, by omega, by simp; omega, le_rfl,
    tab_congr fun d _ => ?_⟩
  rw [Function.update_apply, List.range_succ, List.filter_append, List.length_append]
  by_cases h₁ : d = dv k
  · subst h₁; simp
  · simp only [h₁, ↓reduceIte]
    simp [Ne.symm h₁]

end GraphLinear.KernelMachine.ForestRank
