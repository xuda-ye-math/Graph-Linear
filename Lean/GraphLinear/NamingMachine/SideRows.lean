import GraphLinear.NamingMachine.SideLists
import GraphLinear.Structured.ForLoop
import GraphLinear.Structured.Scopes
import GraphLinear.Routines.Keeps

/-!
# Counting the entries of a row on the word RAM

anchors def::sides, the passes over the rows of a side. `rowCnt` counts the entries `y` of the
row of the vertex in a variable whose mark `M[y]` equals a given value, in at most
`8 deg + 8` operations (`rowCnt_wp`); `keyPass` writes these counts (the value `1`) for the
vertices of a list into a key array (`keyPass_wp`). A run that writes only live arrays or dead
empty ones, and neither pushes nor uses the streams or the tape, keeps the frame of the naming
(`wp_frm`).
-/

namespace GraphLinear.NamingMachine.SideRows

open Structured Routines Pilot

variable {w : ℕ}

/-- The arrays that a statement allocates in a scope. -/
def scopesArr : Stmt → ℕ → Prop
  | .scope A _ s, B => B = A ∨ scopesArr s B
  | .seq s t, B => scopesArr s B ∨ scopesArr t B
  | .ite _ s t, B => scopesArr s B ∨ scopesArr t B
  | .loop _ s, B => scopesArr s B
  | _, _ => False

/-- A run keeps the length of every array that it neither pushes onto nor allocates. -/
theorem length_of_noScope {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ') {A : ℕ}
    (hp : ¬ s.Pushes A) (hs : ¬ scopesArr s A) : (σ'.arr A).length = (σ.arr A).length := by
  induction h with
  | store B i y σ _ =>
    simp only [Function.update_apply]
    split_ifs with hAB
    · subst hAB; simp
    · rfl
  | push B y σ _ _ =>
    simp only [Stmt.Pushes] at hp
    simp [Function.update_of_ne hp]
  | seq _ _ ih₁ ih₂ =>
    simp only [Stmt.Pushes, scopesArr, not_or] at hp hs
    rw [ih₂ hp.2 hs.2, ih₁ hp.1 hs.1]
  | iteT _ _ ih => simp only [Stmt.Pushes, scopesArr, not_or] at hp hs; exact ih hp.1 hs.1
  | iteF _ _ ih => simp only [Stmt.Pushes, scopesArr, not_or] at hp hs; exact ih hp.2 hs.2
  | loopT _ _ _ ih₁ ih₂ =>
    rw [ih₂ hp hs, ih₁ hp hs]
  | @scope B e s₀ σ₀ σ₁ k hB _ _ ih =>
    simp only [Stmt.Pushes, scopesArr, not_or] at hp hs
    simp only [HState.free_arr, HState.alloc_arr, hs.1, ↓reduceIte, ih hp hs.2]
  | _ => rfl

/-- A run that assigns only variables of `V`, writes only arrays of `As`, allocates only dead
empty arrays, and neither pushes, reads, prints nor uses the tape, has the frame `Frm V As`. -/
theorem wp_frm {s : Stmt} {Q : ℕ → HState → Prop} {σ : HState} {V As : ℕ → Prop}
    (h : WP w s Q σ) (hV : ∀ x, s.Assigns x → V x) (hA : ∀ B, s.Writes B → As B)
    (hS : ∀ B, scopesArr s B → B ∉ σ.live ∧ σ.arr B = [])
    (hP : ∀ B, ¬ s.Pushes B) (hR : ¬ s.Reads) (hPr : ¬ s.Prints) (hM : ¬ s.Moves) :
    WP w s (fun c τ => Q c τ ∧ Frm V As σ τ) σ := by
  obtain ⟨c, τ, he, hq⟩ := h
  have hf := he.frame
  refine ⟨c, τ, he, hq, ⟨⟨fun x hx => hf.var x fun h => hx (hV x h),
    fun B hB => hf.arr B fun h => hB (hA B h), by rw [hf.live]; rfl,
    by rw [he.used_eq fun A _ => hP A]; rfl, hf.out hPr, (hf.tape hM).1, (hf.tape hM).2⟩,
    hf.inp hR, fun B => ?_⟩⟩
  by_cases hs : scopesArr s B
  · obtain ⟨hl, h0⟩ := hS B hs
    rw [he.dead_nil hl h0, h0]
  · exact length_of_noScope he (hP B) hs

/-- One more entry of a list, filtered. -/
theorem filter_take_succ {l : List ℕ} {j : ℕ} (hj : j < l.length) (p : ℕ → Bool) :
    (l.take (j + 1)).filter p = (l.take j).filter p ++ if p l[j] then [l[j]] else [] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.filter_append]
  congr 1
  simp only [Option.toList_some, List.filter_cons, List.filter_nil]

/-! ### The count of a row -/

/-- One entry of the row: `y := ENT[off + j]`, `cnt := cnt + (M[y] = val)`. -/
def cntInner (a v M val : ℕ) : Stmt :=
  .seq (.alu .add (v + 87) (v + 80) (v + 85)) <| .seq (.load (v + 88) (a + 2) (v + 87)) <|
  .seq (.load (v + 89) M (v + 88)) <| .seq (.alu .eq (v + 89) (v + 89) val)
    (.alu .add (v + 84) (v + 84) (v + 89))

/-- The number of entries `y` of the row of the vertex in the variable `x` with `M[y] = val`
into `v + 84` (variables `v + 80, …, v + 89`; the constant `1` in `t + 4`). -/
def rowCnt (t a v M val x : ℕ) : Stmt :=
  .seq (.load (v + 80) (a + 3) x) <| .seq (.alu .add (v + 81) x (t + 4)) <|
  .seq (.load (v + 82) (a + 3) (v + 81)) <| .seq (.alu .sub (v + 83) (v + 82) (v + 80)) <|
  .seq (.const (v + 84) 0) <|
    forLoop (v + 85) (v + 83) (v + 86) (t + 4) (cntInner a v M val)

/-- The count of the entries of the row of `X` whose mark equals `c₀`. -/
def markCnt (H : List (ℕ × ℕ)) (Mk : List ℕ) (c₀ X : ℕ) : ℕ :=
  ((Incidence.row H X).filter fun y => Mk[y]?.getD 0 = c₀).length

theorem rowCnt_core {t a v M val x n X c₀ : ℕ} {H : List (ℕ × ℕ)} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hval : val < v + 80 ∨ v + 90 ≤ val)
    (hxv : x < v + 80 ∨ v + 90 ≤ x) (hx : σ.var x = X) (hX : X < n) (h1 : σ.var (t + 4) = 1)
    (hOFF : σ.arr (a + 3) = tab (n + 1) (Incidence.off H))
    (hN : ∀ k < Incidence.deg H X,
      (σ.arr (a + 2))[Incidence.off H X + k]? = (Incidence.row H X)[k]?)
    (hM : ∀ y ∈ Incidence.row H X, y < (σ.arr M).length) (hv : σ.var val = c₀)
    (hw : Incidence.off H n + 2 < 2 ^ w) (hwn : n + 1 < 2 ^ w) :
    WP w (rowCnt t a v M val x) (fun c τ => c ≤ 8 * Incidence.deg H X + 8 ∧
      τ.var (v + 84) = markCnt H (σ.arr M) c₀ X) σ := by
  have htv : ∀ i, i < 200 → (t + 4 = v + i ↔ False) := fun i hi => iff_false_intro (by omega)
  have htv0 : ∀ i, i < 200 → (t = v + i ↔ False) := fun i hi => iff_false_intro (by omega)
  have hxv' : ∀ i, 80 ≤ i → i < 90 → (x = v + i ↔ False) := fun i h1 h2 =>
    iff_false_intro (by omega)
  have hvalv : ∀ i, 80 ≤ i → i < 90 → (val = v + i ↔ False) := fun i h1 h2 =>
    iff_false_intro (by omega)
  have hof := Incidence.off_add_deg_le H (show X < X + 1 by omega)
  have hmono := Incidence.off_mono H (show X + 1 ≤ n by omega)
  rw [Incidence.off_succ] at hmono
  set R := Incidence.row H X with hR
  set D := Incidence.deg H X with hD
  have hRD : R.length = D := rfl
  wp_simp [rowCnt, hx, hOFF, getD_tab _ (show X < n + 1 by omega),
    getD_tab _ (show X + 1 < n + 1 by omega), h1, htv, htv0, Incidence.off_succ,
    Nat.add_sub_cancel_left, length_tab, hxv' 80, hxv' 81, Nat.reduceLeDiff, Nat.reduceLT]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  refine forLoop_wp_const D (fun j ρ => ρ.arr = σ.arr ∧ ρ.var (v + 80) = Incidence.off H X ∧
      ρ.var val = c₀ ∧
      ρ.var (v + 84) = ((R.take j).filter fun y => (σ.arr M)[y]?.getD 0 = c₀).length)
    5 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [cntInner, Stmt.Assigns]) (by simp [cntInner, Stmt.Assigns])
    (by simp [cntInner, Stmt.Assigns]; omega) (by simp [hD]) (by simp [htv0, h1])
    (by omega) (fun j ρ y hP => ?_) (fun j ρ y hP => ?_) ?_ (fun j ρ hj hP hi hl ho => ?_)
    (fun c ρ hc hP hi hf hl ho => ?_)
  · refine ⟨hP.1, ?_, ?_, ?_⟩ <;> simp only [HState.setVar_var, Function.update_apply] <;>
      split_ifs <;> omega
  · refine ⟨hP.1, ?_, ?_, ?_⟩ <;> simp only [HState.setVar_var, Function.update_apply] <;>
      split_ifs <;> omega
  · refine ⟨by simp, by simp, ?_, by simp⟩
    simp only [HState.setVar_var, Function.update_apply]
    split_ifs <;> omega
  · obtain ⟨hA, h80, hvl, h84⟩ := hP
    have hjR : j < R.length := by omega
    have hent : (σ.arr (a + 2))[Incidence.off H X + j]?.getD 0 = R[j] := by
      rw [hN j hj, List.getElem?_eq_getElem hjR, Option.getD_some]
    have hyM : R[j] < (σ.arr M).length := hM _ (List.getElem_mem hjR)
    have hlen : Incidence.off H X + j < (σ.arr (a + 2)).length := by
      have := hN j hj
      rw [List.getElem?_eq_getElem hjR] at this
      exact (List.getElem?_eq_some_iff.1 this).1
    have hcnt := (List.length_filter_le (fun y => decide ((σ.arr M)[y]?.getD 0 = c₀))
      (R.take j)).trans (List.length_take_le j R)
    wp_simp [cntInner, hA, h80, hi, hent, hvl, h84, hvalv 84, hvalv 87, hvalv 88, hvalv 89,
      Nat.reduceLeDiff, Nat.reduceLT]
    refine ⟨by omega, hlen, hyM, by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
    rw [filter_take_succ hjR, List.length_append]
    by_cases h : (σ.arr M)[R[j]]?.getD 0 = c₀ <;> simp [h]
  · refine ⟨by omega, ?_⟩
    rw [hP.2.2.2, markCnt, ← hR, List.take_of_length_le (by omega)]


/-- `rowCnt` with its frame: it changes only the variables `v + 80, …, v + 89`. -/
theorem rowCnt_wp {t a v M val x n X c₀ : ℕ} {H : List (ℕ × ℕ)} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hval : val < v + 80 ∨ v + 90 ≤ val)
    (hxv : x < v + 80 ∨ v + 90 ≤ x) (hx : σ.var x = X) (hX : X < n) (h1 : σ.var (t + 4) = 1)
    (hOFF : σ.arr (a + 3) = tab (n + 1) (Incidence.off H))
    (hN : ∀ k < Incidence.deg H X,
      (σ.arr (a + 2))[Incidence.off H X + k]? = (Incidence.row H X)[k]?)
    (hM : ∀ y ∈ Incidence.row H X, y < (σ.arr M).length) (hv : σ.var val = c₀)
    (hw : Incidence.off H n + 2 < 2 ^ w) (hwn : n + 1 < 2 ^ w) :
    WP w (rowCnt t a v M val x) (fun c τ => c ≤ 8 * Incidence.deg H X + 8 ∧
      τ.var (v + 84) = markCnt H (σ.arr M) c₀ X ∧
      Frm (fun z => v + 80 ≤ z ∧ z < v + 90) (fun _ => False) σ τ) σ :=
  (wp_frm (rowCnt_core ht hval hxv hx hX h1 hOFF hN hM hv hw hwn)
    (fun z h => by simp only [rowCnt, cntInner, forLoop, Stmt.Assigns] at h; omega)
    (fun B h => by simp [rowCnt, cntInner, forLoop, Stmt.Writes] at h)
    (fun B h => by simp [rowCnt, cntInner, forLoop, scopesArr] at h)
    (fun B => by simp [rowCnt, cntInner, forLoop, Stmt.Pushes])
    (by simp [rowCnt, cntInner, forLoop, Stmt.Reads])
    (by simp [rowCnt, cntInner, forLoop, Stmt.Prints])
    (by simp [rowCnt, cntInner, forLoop, Stmt.Moves])).mono
    fun _ _ ⟨⟨hc, h84⟩, hf⟩ => ⟨hc, h84, hf⟩

/-- Storing the value after a list read with default `0`. -/
theorem update_getD_length (l : List ℕ) (y : ℕ) :
    Function.update (fun i => l.getD i 0) l.length y = fun i => (l ++ [y]).getD i 0 := by
  funext i
  rw [Function.update_apply]
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h' | h'
    · rw [List.getD_append _ _ _ _ h']
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]

theorem update_getD_at {l : List ℕ} {j : ℕ} (hl : l.length = j) (y : ℕ) :
    Function.update (fun i => l.getD i 0) j y = fun i => (l ++ [y]).getD i 0 := by
  subst hl
  exact update_getD_length l y

/-- A sum over the positions of a list read with default `0`. -/
theorem sum_range_getD (g : ℕ → ℕ) :
    ∀ xs : List ℕ, ∑ k ∈ Finset.range xs.length, g (xs.getD k 0) = (xs.map g).sum
  | [] => by simp
  | x :: xs => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons,
      ← sum_range_getD g xs]
    simp [add_comm]

theorem sum_map_lin (d : ℕ → ℕ) (p q : ℕ) :
    ∀ xs : List ℕ, (xs.map fun y => p * d y + q).sum = p * (xs.map d).sum + q * xs.length
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_lin d p q xs]
    ring

/-! ### The keys of a list -/

/-- One round of `keyPass`: `x := L[j]`, `KEY[j] :=` the count of the row of `x` with mark
`1`. -/
def keyRound (t a v M L KEY : ℕ) : Stmt :=
  .seq (.load (v + 93) L (v + 90)) <|
    .seq (rowCnt t a v M (t + 4) (v + 93)) (.store KEY (v + 90) (v + 84))

/-- For the vertices `L[0], …, L[len - 1]`: `KEY[j] :=` the number of entries of the row of
`L[j]` with mark `1` in `M` (variables `v + 80, …, v + 99`). -/
def keyPass (t a v M L len KEY : ℕ) : Stmt :=
  forLoop (v + 90) len (v + 91) (t + 4) (keyRound t a v M L KEY)

theorem keyPass_core {t a v M L len KEY n NL NK : ℕ} {H : List (ℕ × ℕ)} {xs : List ℕ}
    {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hlen : len < v + 80 ∨ v + 100 ≤ len)
    (hlt : len ≠ t + 4) (h1 : σ.var (t + 4) = 1) (hK : σ.var len = xs.length)
    (hxs : ∀ x ∈ xs, x < n) (hNL : xs.length ≤ NL) (hNK : xs.length ≤ NK)
    (hL : σ.arr L = tab NL fun j => xs.getD j 0) (hKEY : σ.arr KEY = tab NK fun _ => 0)
    (hOFF : σ.arr (a + 3) = tab (n + 1) (Incidence.off H))
    (hN : ∀ x < n, ∀ k < Incidence.deg H x,
      (σ.arr (a + 2))[Incidence.off H x + k]? = (Incidence.row H x)[k]?)
    (hM : ∀ x < n, ∀ y ∈ Incidence.row H x, y < (σ.arr M).length)
    (hKa : KEY ≠ a + 2 ∧ KEY ≠ a + 3 ∧ KEY ≠ M ∧ KEY ≠ L)
    (hw : Incidence.off H n + 2 < 2 ^ w) (hwn : n + 1 < 2 ^ w)
    (hwK : NK + 1 < 2 ^ w) :
    WP w (keyPass t a v M L len KEY) (fun c τ =>
      c ≤ 8 * (xs.map (Incidence.deg H)).sum + 13 * xs.length + 3 ∧
      τ.arr KEY = tab NK fun j => (xs.map (markCnt H (σ.arr M) 1)).getD j 0) σ := by
  obtain ⟨hK2, hK3, hKM, hKL⟩ := hKa
  set f := markCnt H (σ.arr M) 1 with hf
  have htv : ∀ i, i < 200 → (t + 4 = v + i ↔ False) := fun i hi => iff_false_intro (by omega)
  have htv0 : ∀ i, i < 200 → (t = v + i ↔ False) := fun i hi => iff_false_intro (by omega)
  refine forLoop_wp xs.length (fun j ρ => (∀ B, B ≠ KEY → ρ.arr B = σ.arr B) ∧
      ρ.arr KEY = tab NK fun i => ((xs.take j).map f).getD i 0)
    (fun j => 8 * Incidence.deg H (xs.getD j 0) + 10)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [keyRound, rowCnt, cntInner, forLoop, Stmt.Assigns])
    (by simp only [keyRound, rowCnt, cntInner, forLoop, Stmt.Assigns, or_false]; omega)
    (by simp only [keyRound, rowCnt, cntInner, forLoop, Stmt.Assigns, or_false]; omega) hK h1
    (by omega)
    (fun _ _ _ h => h) (fun _ _ _ h => h) ⟨fun _ _ => rfl, by simp [hKEY]⟩
    (fun j ρ hj hP hi hl ho => ?_) (fun c ρ hc hP _ _ _ _ => ?_)
  · obtain ⟨hA, hKj⟩ := hP
    have hxj : xs.getD j 0 = xs[j] := List.getD_eq_getElem _ _ hj
    have hxj' : xs[j]?.getD 0 = xs[j] := by rw [List.getElem?_eq_getElem hj]; rfl
    have hX : xs[j] < n := hxs _ (List.getElem_mem hj)
    rw [keyRound, wp_seq, wp_load]
    refine ⟨by rw [hA L hKL.symm, hL, length_tab, hi]; omega, ?_⟩
    rw [wp_seq]
    refine (rowCnt_wp (X := xs[j]) (n := n) (c₀ := 1) (H := H) ht (by omega) (by omega)
      (by simp [hi, hA L hKL.symm, hL, getD_tab _ (show j < NL by omega), hxj']) hX
      (by simp [htv0, ho]) (by simp only [HState.setVar_arr]; rw [hA _ hK3.symm, hOFF])
      (by simp only [HState.setVar_arr]; rw [hA _ hK2.symm]; exact hN _ hX)
      (by simp only [HState.setVar_arr]; rw [hA _ hKM.symm]; exact hM _ hX)
      (by simp [htv0, ho]) hw hwn).mono
      fun c₁ ρ₁ ⟨hc₁, h84, hf₁⟩ => ?_
    have hv90 : ρ₁.var (v + 90) = j := by
      rw [hf₁.ext.var _ (by omega)]; simp [hi]
    have hK₁ : ρ₁.arr KEY = ρ.arr KEY := hf₁.ext.arr _ id
    rw [wp_store]
    refine ⟨by rw [hv90, hK₁, hKj, length_tab]; omega, ?_⟩
    refine ⟨by rw [hxj]; omega, fun B hB => ?_, ?_⟩
    · simp only [HState.setArr_arr, hB, ↓reduceIte]
      rw [hf₁.ext.arr _ id]; simp [hA B hB]
    · have hlt : (xs.take j).length = j := by simp; omega
      simp only [HState.setArr_arr, ↓reduceIte, hv90, hK₁, hKj, set_tab, h84]
      simp only [HState.setVar_arr]
      have hl2 : ((xs.take j).map f).length = j := by simp; omega
      rw [hA _ hKM.symm, ← hf, update_getD_at hl2, List.take_add_one,
        List.getElem?_eq_getElem hj]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
  · refine ⟨?_, by rw [hP.2, List.take_of_length_le le_rfl]⟩
    have hs : ∑ k ∈ Finset.range xs.length, (8 * Incidence.deg H (xs.getD k 0) + 10 + 3) =
        8 * (xs.map (Incidence.deg H)).sum + 13 * xs.length := by
      rw [Finset.sum_congr rfl fun k _ => show 8 * Incidence.deg H (xs.getD k 0) + 10 + 3 =
        (fun y => 8 * Incidence.deg H y + 13) (xs.getD k 0) from rfl,
        sum_range_getD (fun y => 8 * Incidence.deg H y + 13) xs, sum_map_lin]
    omega

/-- `keyPass` with its frame: it changes only the variables `v + 80, …, v + 99` and the live
array `KEY`. -/
theorem keyPass_wp {t a v M L len KEY n NL NK : ℕ} {H : List (ℕ × ℕ)} {xs : List ℕ}
    {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hlen : len < v + 80 ∨ v + 100 ≤ len)
    (hlt : len ≠ t + 4) (h1 : σ.var (t + 4) = 1) (hK : σ.var len = xs.length)
    (hxs : ∀ x ∈ xs, x < n) (hNL : xs.length ≤ NL) (hNK : xs.length ≤ NK)
    (hL : σ.arr L = tab NL fun j => xs.getD j 0) (hKEY : σ.arr KEY = tab NK fun _ => 0)
    (hOFF : σ.arr (a + 3) = tab (n + 1) (Incidence.off H))
    (hN : ∀ x < n, ∀ k < Incidence.deg H x,
      (σ.arr (a + 2))[Incidence.off H x + k]? = (Incidence.row H x)[k]?)
    (hM : ∀ x < n, ∀ y ∈ Incidence.row H x, y < (σ.arr M).length)
    (hKa : KEY ≠ a + 2 ∧ KEY ≠ a + 3 ∧ KEY ≠ M ∧ KEY ≠ L)
    (hw : Incidence.off H n + 2 < 2 ^ w) (hwn : n + 1 < 2 ^ w)
    (hwK : NK + 1 < 2 ^ w) :
    WP w (keyPass t a v M L len KEY) (fun c τ =>
      c ≤ 8 * (xs.map (Incidence.deg H)).sum + 13 * xs.length + 3 ∧
      τ.arr KEY = (tab NK fun j => (xs.map (markCnt H (σ.arr M) 1)).getD j 0) ∧
      Frm (fun z => v + 80 ≤ z ∧ z < v + 100) (· = KEY) σ τ) σ :=
  (wp_frm (keyPass_core ht hlen hlt h1 hK hxs hNL hNK hL hKEY hOFF hN hM hKa hw hwn hwK)
    (fun z h => by
      simp only [keyPass, keyRound, rowCnt, cntInner, forLoop, Stmt.Assigns, or_false] at h
      omega)
    (fun B h => by
      simp only [keyPass, keyRound, rowCnt, cntInner, forLoop, Stmt.Writes, or_false,
        false_or] at h
      exact h)
    (fun B h => by simp [keyPass, keyRound, rowCnt, cntInner, forLoop, scopesArr] at h)
    (fun B => by simp [keyPass, keyRound, rowCnt, cntInner, forLoop, Stmt.Pushes])
    (by simp [keyPass, keyRound, rowCnt, cntInner, forLoop, Stmt.Reads])
    (by simp [keyPass, keyRound, rowCnt, cntInner, forLoop, Stmt.Prints])
    (by simp [keyPass, keyRound, rowCnt, cntInner, forLoop, Stmt.Moves])).mono
    fun _ _ ⟨⟨hc, hK'⟩, hf⟩ => ⟨hc, hK', hf⟩

end GraphLinear.NamingMachine.SideRows
