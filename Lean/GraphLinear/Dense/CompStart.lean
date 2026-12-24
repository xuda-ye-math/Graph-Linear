import GraphLinear.Dense.CompNew

/-!
# The start of a new component of the search

`newComp a v d` starts the component of the vertex `x` in the variable `v + 42`: it stores the
offset of the new component (the write pointer `v + 40`) in the array `d + 13` at the number of
components `v + 9`, counts the component, marks `x` visited, appends it to the queue, sets the
read pointer `v + 41` to it and runs the breadth-first search (`bfsLoop_wp`). `newComp_wp`: the
components found so far grow by the component of `x` (`comp_of_bfs`), and the cost is at most
`8` plus the growth of the gain `gain R F = 11 |F| + 12 ∑_{y ∈ F} |R y|` of the reached
vertices `F`.

`forLoop_wp_gain` is a rule of counting loops whose rounds cost a constant `b` plus the growth
of a gain carried by the invariant.
-/

namespace GraphLinear.Dense.Comp

open Finset Input Structured Routines Machine
open scoped Classical

variable {w : ℕ}

/-! ### Counting loops with a gain -/

/-- **Counting loops with a gain.** Round `k` costs at most `b` plus the growth of the gain `g`
carried by the invariant `P k g`; the loop costs at most `N (b + 3) + 3` plus the final gain. -/
theorem forLoop_wp_gain {i lim f one : ℕ} {body : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (N : ℕ) (P : ℕ → ℕ → HState → Prop) (b : ℕ)
    (hil : i ≠ lim) (hif : i ≠ f) (hio : i ≠ one) (hfl : f ≠ lim) (hfo : f ≠ one)
    (hbi : ¬ body.Assigns i) (hbl : ¬ body.Assigns lim) (hbo : ¬ body.Assigns one)
    (hN : σ.var lim = N) (h1 : σ.var one = 1) (hw : N + 1 < 2 ^ w)
    (hPi : ∀ k g ρ v, P k g ρ → P k g (ρ.setVar i v))
    (hPf : ∀ k g ρ v, P k g ρ → P k g (ρ.setVar f v))
    (h0 : P 0 0 σ)
    (hstep : ∀ k g ρ, k < N → P k g ρ → ρ.var i = k → ρ.var lim = N → ρ.var one = 1 →
      WP w body (fun c ρ' => ∃ g', c + g ≤ b + g' ∧ P (k + 1) g' ρ') ρ)
    (hexit : ∀ c g ρ, c ≤ N * (b + 3) + 3 + g → P N g ρ → ρ.var i = N →
      ρ.var f = 0 → ρ.var lim = N → ρ.var one = 1 → Q c ρ) :
    WP w (forLoop i lim f one body) Q σ := by
  have hw1 : 1 < 2 ^ w := by omega
  have hli := hil.symm
  have hfi := hif.symm
  have hoi := hio.symm
  have hlf := hfl.symm
  have hof := hfo.symm
  rw [forLoop, wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.setVar_apply, Ne.symm hil, ↓reduceIte]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop (c := f) (fun acc ρ => ∃ k g, P k g ρ ∧ ρ.var i = k ∧
      ρ.var f = (if k < N then 1 else 0) ∧ ρ.var lim = N ∧ ρ.var one = 1 ∧
      acc ≤ k * (b + 3) + g ∧ k ≤ N) (fun ρ => N + 1 - ρ.var i) ?_ ?_ ?_
  · rintro acc ρ ⟨k, g, hP, hi, hf, hlim, hone, hacc, hkN⟩ hc
    have hk : k < N := by
      by_contra h
      exact hc (by rw [hf]; simp [h])
    rw [wp_seq]
    refine ((hstep k g ρ hk hP hi hlim hone).frame).mono fun c ρ' ⟨⟨g', hc', hP'⟩, hfr, _⟩ => ?_
    have ei := hfr i hbi
    have el := hfr lim hbl
    have eo := hfr one hbo
    rw [wp_seq, wp_alu]
    simp only [AluOp.eval, ei, eo, hi, hone]
    refine ⟨by omega, ?_⟩
    rw [wp_alu]
    simp only [AluOp.eval, HState.setVar_apply, Ne.symm hil, ↓reduceIte, el, hlim]
    refine ⟨by split_ifs <;> omega, ⟨k + 1, g', hPf _ _ _ _ (hPi _ _ _ _ hP'), ?_, ?_, ?_, ?_,
      ?_, by omega⟩, ?_⟩
    · simp [hif]
    · simp
    · simp [hlf]
    · simp [hof, hoi, eo, hone]
    · rw [Nat.succ_mul]; omega
    · simp [hif]; omega
  · rintro acc ρ ⟨k, g, hP, hi, hf, hlim, hone, hacc, hkN⟩ hc
    have hk : k = N := by
      by_contra h
      rw [hf] at hc
      simp [show k < N by omega] at hc
    subst hk
    refine hexit _ g ρ ?_ hP hi (by simpa using hf) hlim hone
    omega
  · exact ⟨0, 0, hPf _ _ _ _ (hPi _ _ _ _ h0), by simp [hif], by simp [hN], by simp [hlf, hli, hN],
      by simp [hof, hoi, h1], by simp, by omega⟩

/-! ### Offsets of a growing family -/

theorem offs_append_of_le {ls : List (List ℕ)} (l : List ℕ) {i : ℕ} (hi : i ≤ ls.length) :
    offs (ls ++ [l]) i = offs ls i := by
  rw [offs, offs, List.map_append, List.take_append_of_le_length (by simpa using hi)]

theorem offs_length_eq (ls : List (List ℕ)) : offs ls ls.length = ls.flatten.length := by
  rw [offs, List.length_flatten]
  congr 1
  exact List.take_of_length_le (by simp)

/-- The table of the offsets of a family grown by one list. -/
theorem take_set_offs {A : List ℕ} {ls : List (List ℕ)} (l : List ℕ)
    (hA : A.take ls.length = tab ls.length (offs ls)) (hl : ls.length < A.length) :
    (A.set ls.length ls.flatten.length).take (ls.length + 1) =
      tab (ls.length + 1) (offs (ls ++ [l])) := by
  rw [take_set_succ hl, hA, tab_succ, offs_append_of_le l le_rfl, offs_length_eq]
  congr 1
  exact tab_congr fun i hi => (offs_append_of_le l hi.le).symm

/-- A family of nonempty lists has at most as many lists as entries. -/
theorem length_le_length_flatten {α : Type*} : ∀ {ls : List (List α)}, (∀ l ∈ ls, l ≠ []) →
    ls.length ≤ ls.flatten.length
  | [], _ => by simp
  | l :: ls, h => by
    have h₁ := length_le_length_flatten (ls := ls) fun l' hl' => h l' (by simp [hl'])
    have h₂ : 0 < l.length := List.length_pos_of_ne_nil (h l (by simp))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-! ### The gain -/

/-- The gain of the reached vertices `F`: `11 |F| + 12 ∑_{y ∈ F} |R y|`. -/
def gain (R : ℕ → List ℕ) (F : List ℕ) : ℕ :=
  11 * F.length + 12 * (F.map fun y => (R y).length).sum

theorem gain_append (R : ℕ → List ℕ) (F G : List ℕ) :
    gain R (F ++ G) = gain R F + 11 * G.length + 12 * (G.map fun y => (R y).length).sum := by
  simp only [gain, List.length_append, List.map_append, List.sum_append]
  ring

/-! ### The start of a component -/

/-- Start the component of the vertex `v + 42`. -/
def newComp (a v d : ℕ) : Stmt :=
  .seq (.store (d + 13) (v + 9) (v + 40)) <| .seq (.alu .add (v + 9) (v + 9) (v + 21)) <|
  .seq (.store (d + 20) (v + 42) (v + 21)) <| .seq (.store (d + 12) (v + 40) (v + 42)) <|
  .seq (.alu .add (v + 41) (v + 40) (v + 20)) <| .seq (.alu .add (v + 40) (v + 40) (v + 21)) <|
  .seq (.alu .add (v + 46) (v + 20) (v + 21)) <|
  .loop (v + 46) (bfsStep a v d)

variable {n : ℕ} {X : Graph n} {I : Residual.Input n}

/-- **A new component.** -/
theorem newComp_wp {a v d : ℕ} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) {x : ℕ}
    {Ts : List (List (Fin n))} {ρ : HState} (hF : Found X I x Ts) (hx : x < n)
    (hs : (⟨x, hx⟩ : Fin n) ∈ Residual.rest I) (hsF : (⟨x, hx⟩ : Fin n) ∉ Ts.flatten)
    (hR : RowsAt a n (rowsN es) ρ) (hq : QueueOf v d n (Ts.flatten.map Fin.val) ρ)
    (h42 : ρ.var (v + 42) = x) (h9 : ρ.var (v + 9) = Ts.length)
    (h13 : (ρ.arr (d + 13)).take Ts.length = tab Ts.length (offs (Ts.map fun T => T.map (·.val))))
    (h13l : (ρ.arr (d + 13)).length = n + 1)
    (h0 : ρ.var (v + 20) = 0) (h1 : ρ.var (v + 21) = 1) (h4 : (ρ.arr (d + 4)).length = n)
    (hmk : ∀ z, (ρ.arr (d + 4))[z]?.getD 0 = markFn I z)
    (hw : 2 * es.length + n + 1 < 2 ^ w) (ha : a + 4 ≤ d ∨ d + 100 ≤ a) :
    WP w (newComp a v d) (fun c ρ' => ∃ cur : List (Fin n), Found X I (x + 1) (Ts ++ [cur]) ∧
      QueueOf v d n ((Ts ++ [cur]).flatten.map Fin.val) ρ' ∧ ρ'.var (v + 9) = Ts.length + 1 ∧
      (ρ'.arr (d + 13)).take (Ts.length + 1) =
        tab (Ts.length + 1) (offs ((Ts ++ [cur]).map fun T => T.map (·.val))) ∧
      (ρ'.arr (d + 13)).length = n + 1 ∧
      c + gain (rowsN es) (Ts.flatten.map Fin.val) ≤
        8 + gain (rowsN es) ((Ts ++ [cur]).flatten.map Fin.val) ∧
      (∀ B, B ≠ d + 12 → B ≠ d + 13 → B ≠ d + 20 → ρ'.arr B = ρ.arr B) ∧
      (∀ y, y ≠ v + 9 → y ≠ v + 40 → y ≠ v + 41 → (y < v + 46 ∨ v + 56 < y) →
        ρ'.var y = ρ.var y)) ρ := by
  set F := Ts.flatten.map Fin.val with hFdef
  have hFnd : F.Nodup := hF.nodup.map Fin.val_injective
  have hFlt : ∀ z ∈ F, z < n := fun z hz => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact y.2
  have hxF : x ∉ F := fun h => by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 h
    obtain rfl : y = ⟨x, hx⟩ := Fin.ext e
    exact hsF hy
  have hQ₀nd : (F ++ [x]).Nodup := List.nodup_append.2 ⟨hFnd, List.nodup_singleton x,
    fun a ha b hb e => by rw [List.mem_singleton] at hb; subst hb; subst e; exact hxF ha⟩
  have hQ₀lt : ∀ z ∈ F ++ [x], z < n := fun z hz => by
    rcases List.mem_append.1 hz with h | h
    · exact hFlt z h
    · rw [List.mem_singleton.1 h]; exact hx
  have hFn : F.length < n := by
    have := length_le_of_nodup hQ₀nd hQ₀lt
    simp at this; omega
  have hFlen : F.length = Ts.flatten.length := by rw [hFdef, List.length_map]
  have hTsF : Ts.length ≤ F.length := by
    rw [hFlen]; exact length_le_length_flatten fun T hT => hF.ne_nil hT
  rw [newComp]
  wp_simp [h9, hq.tl, h42, h1, h0]
  have h20l : (ρ.arr (d + 20)).length = n := by rw [hq.vis, length_tab]
  refine ⟨by omega, by omega, by omega, by rw [hq.len]; omega, by omega, by omega, by omega, ?_⟩
  refine (bfsLoop_wp (Q₀ := F ++ [x]) (f := F.length) (P := ReachN X I ⟨x, hx⟩)
    (mk := markFn I)
    (hR.of_eq
      (by simp only [HState.setVar_arr, HState.setArr_arr]; split_ifs <;> first | rfl | omega)
      (by simp only [HState.setVar_arr, HState.setArr_arr]; split_ifs <;> first | rfl | omega))
    (by simp) (by simp) (by simp)
    (by simp [h1]) (by simp [h4]) (fun z => by simp [hmk]) ⟨by simp, ?_, by simp [hq.len], ?_⟩
    hQ₀nd hQ₀lt ?_ (fun y hy z hz hm => reachN_step hes hs hy hz hm)
    (by rw [ofsR_rowsN]; omega) ha).mono fun c ρ' ⟨Q, hI, hc⟩ => ?_
  · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte, List.length_append,
      List.length_singleton]
    rw [take_set_succ (by rw [hq.len]; omega), hq.cells]
  · simp only [HState.setVar_arr, HState.setArr_arr, show d + 20 ≠ d + 12 by omega,
      ↓reduceIte, hq.vis, set_tab]
    refine tab_congr fun u _ => ?_
    rw [Function.update_apply]
    by_cases e : u = x
    · simp [e]
    · simp [e]
  · intro z hz
    rw [List.drop_left] at hz
    rw [List.mem_singleton.1 hz]
    exact ⟨hx, .refl _⟩
  · obtain ⟨hflat, hF'⟩ := comp_of_bfs hes hF hx hs hsF hI.pre hI.nodup hI.lt hI.prop
      (fun k hk₁ hk₂ => hI.closed k hk₁ hk₂ hk₂)
    rw [← hFdef] at hflat hF'
    set cur := toFin n (Q.drop F.length) with hcur
    have hQ : Q = F ++ Q.drop F.length := by
      obtain ⟨t, ht⟩ := hI.pre
      rw [← ht, List.append_assoc, List.drop_left]
    have e1 : (Ts.map fun T => T.map (·.val)).flatten.length = F.length := by
      rw [hFdef, List.map_flatten]
    have e13 := take_set_offs (A := ρ.arr (d + 13)) (ls := Ts.map fun T => T.map (·.val))
      (cur.map (·.val)) (by rw [List.length_map]; exact h13) (by rw [List.length_map]; omega)
    rw [List.length_map, e1] at e13
    refine ⟨cur, hF', by rw [hflat]; exact hI.queue, ?_, ?_, ?_, ?_, fun B h₁ h₂ h₃ => ?_,
      fun y h₁ h₂ h₃ h₄ => ?_⟩
    · rw [hI.var _ (by omega) (by omega) (by omega)]; simp
    · rw [hI.arr _ (by omega) (by omega)]
      simp only [HState.setVar_arr, HState.setArr_arr, show d + 13 ≠ d + 12 by omega,
        show d + 13 ≠ d + 20 by omega, ↓reduceIte, List.map_append, List.map_singleton]
      exact e13
    · rw [hI.arr _ (by omega) (by omega)]
      simp [h13l]
    · rw [hflat, hQ, gain_append, List.length_drop]
      omega
    · rw [hI.arr B h₁ h₃]
      simp only [HState.setVar_arr, HState.setArr_arr, h₁, h₂, h₃, ↓reduceIte]
    · rw [hI.var y h₂ h₃ (by omega)]
      simp only [HState.setVar_apply, HState.setArr_var]
      split_ifs <;> first | rfl | omega

end GraphLinear.Dense.Comp
