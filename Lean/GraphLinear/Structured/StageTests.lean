import GraphLinear.Structured.Stage

/-!
# Tests and guards as stages

Two stages without arrays: `testStage t x p` declines when the variable at the offset `x`, which
holds the bit of the proposition `p`, is zero; `guardStage t x y z p` declines when the variables
at the offsets `x` and `y` differ. Both are proved against their contracts. The module also has
the lemmas on lists of stages used to assemble a branch: `Specs.append`, `Stage.Spec.congr`
(change of the tables), `decOf_append`, `costOf_append`, and the tactic `mem_tac` for
membership in an explicit list.
-/

namespace GraphLinear.Structured

open Machine

variable {w : ℕ}

/-- The bit of a proposition. -/
noncomputable def bit (p : Prop) : ℕ := by classical exact if p then 1 else 0

theorem bit_eq_zero_iff {p : Prop} : bit p = 0 ↔ ¬ p := by
  unfold bit
  by_cases h : p <;> simp [h]

/-- **A test**: the branch declines when the variable at the offset `x`, which holds the bit of
`p`, is zero. -/
def testStage (t x : ℕ) (p : Prop) : Stage where
  needV := [x]
  prog := fun k kN => .ite (t + x) k kN
  dec := ¬ p
  cost := 1

theorem testStage_spec {t a x : ℕ} {p : Prop} {FL : List (ℕ × (List ℕ → Prop))}
    {VL : List (ℕ × ℕ)} (hx : (x, bit p) ∈ VL) : (testStage t x p).Spec w t a FL VL := by
  intro k kN Q σ hQ hp hN hk
  have hv : σ.var (t + x) = bit p := hp.1.var_eq hx (List.mem_singleton_self _)
  have hpost : Holds t a FL VL [] [] σ := ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  change WP w (.ite (t + x) k kN) _ σ
  rw [wp_ite, hv]
  by_cases h : p
  · have h0 : bit p ≠ 0 := fun h' => bit_eq_zero_iff.1 h' h
    simp only [h0, ↓reduceIte]
    exact (hk (not_not.2 h) σ ⟨hpost, rfl, Ext.refl σ⟩).mono fun c τ' hq =>
      hQ _ _ _ (le_of_eq (Nat.add_comm _ _)) hq
  · have h0 : bit p = 0 := bit_eq_zero_iff.2 h
    simp only [h0, ↓reduceIte]
    exact (hN h σ ⟨rfl, Ext.refl σ⟩).mono fun c τ' hq =>
      hQ _ _ _ (le_of_eq (Nat.add_comm _ _)) hq

/-- **A guard**: the branch declines when the variables at the offsets `x` and `y` differ; `z` is
the offset of a scratch variable. -/
def guardStage (t x y z : ℕ) (p : Prop) : Stage where
  needV := [x, y]
  vlo := z
  vhi := z + 1
  prog := fun k kN => .seq (.alu .eq (t + z) (t + x) (t + y)) (.ite (t + z) k kN)
  dec := ¬ p
  cost := 2

theorem guardStage_spec {t a x y z vx vy : ℕ} {p : Prop} {FL : List (ℕ × (List ℕ → Prop))}
    {VL : List (ℕ × ℕ)} (hx : (x, vx) ∈ VL) (hy : (y, vy) ∈ VL) (hp : p ↔ vx = vy)
    (hw : 1 < 2 ^ w) : (guardStage t x y z p).Spec w t a FL VL := by
  intro k kN Q σ hQ hpre hN hk
  have hvx : σ.var (t + x) = vx := hpre.1.var_eq hx (by simp [guardStage])
  have hvy : σ.var (t + y) = vy := hpre.1.var_eq hy (by simp [guardStage])
  change WP w (.seq (.alu .eq (t + z) (t + x) (t + y)) (.ite (t + z) k kN)) _ σ
  rw [wp_seq, wp_alu, hvx, hvy]
  simp only [AluOp.eval]
  refine ⟨by split_ifs <;> omega, ?_⟩
  set τ := σ.setVar (t + z) (if vx = vy then 1 else 0) with hτ
  have hext : Ext (win t z (z + 1)) ((guardStage t x y z p).arrs a) [] 0 σ τ :=
    ⟨fun v hv => by
        have hne : v ≠ t + z := by
          rintro rfl
          exact hv ⟨le_rfl, by omega⟩
        rw [hτ]
        simp [hne],
      fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpost : Holds t a FL VL [] [] τ := ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  rw [wp_ite]
  have hz : τ.var (t + z) = if vx = vy then 1 else 0 := by rw [hτ]; simp
  rw [hz]
  by_cases h : vx = vy
  · simp only [h, ↓reduceIte, one_ne_zero]
    exact (hk (not_not.2 (hp.2 h)) τ ⟨hpost, rfl, hext⟩).mono fun c τ' hq =>
      hQ _ _ _ (by show 1 + (c + 1) ≤ 2 + c; omega) hq
  · simp only [h, ↓reduceIte]
    exact (hN (fun h' => h (hp.1 h')) τ ⟨rfl, hext⟩).mono fun c τ' hq =>
      hQ _ _ _ (by show 1 + (c + 1) ≤ 2 + c; omega) hq

theorem Specs.append {t a : ℕ} {FL : List (ℕ × (List ℕ → Prop))} {VL : List (ℕ × ℕ)} :
    ∀ {Ss Ts : List Stage}, Specs w t a FL VL Ss → (¬ decOf Ss → Specs w t a FL VL Ts) →
      Specs w t a FL VL (Ss ++ Ts)
  | [], _, _, h => h (by simp [decOf])
  | S :: Ss, Ts, h, hT => ⟨h.1, fun hS => Specs.append (h.2 hS) fun hd => hT (by
      rintro ⟨T, hT', hd'⟩
      rcases List.mem_cons.1 hT' with rfl | hT'
      · exact hS hd'
      · exact hd ⟨T, hT', hd'⟩)⟩

/-- A contract of a stage for one pair of tables gives its contract for another pair with the
same entries at the offsets of the stage. -/
theorem Stage.Spec.congr {t a : ℕ} {FL FL' : List (ℕ × (List ℕ → Prop))}
    {VL VL' : List (ℕ × ℕ)} {S : Stage} (h : S.Spec w t a FL' VL')
    (hneed : ∀ σ, Holds t a FL VL S.needA S.needV σ → Holds t a FL' VL' S.needA S.needV σ)
    (hgive : ∀ τ, Holds t a FL' VL' S.giveA S.giveV τ → Holds t a FL VL S.giveA S.giveV τ) :
    S.Spec w t a FL VL := by
  intro k kN Q σ hQ hp hN hk
  exact h k kN Q σ hQ ⟨hneed σ hp.1, hp.2⟩ hN fun hd τ hτ => hk hd τ ⟨hgive τ hτ.1, hτ.2⟩

theorem decOf_append {Ss Ts : List Stage} : decOf (Ss ++ Ts) ↔ decOf Ss ∨ decOf Ts := by
  simp only [decOf, List.mem_append, or_and_right, exists_or]

theorem costOf_append (Ss Ts : List Stage) : costOf (Ss ++ Ts) = costOf Ss + costOf Ts := by
  simp [costOf]

/-- Entries of a table with distinct offsets are determined by their offsets. -/
theorem eq_of_fst_eq {α : Type*} {L : List (ℕ × α)} (hL : (L.map Prod.fst).Nodup) {p q : ℕ × α}
    (hp : p ∈ L) (hq : q ∈ L) (h : p.1 = q.1) : p = q :=
  List.inj_on_of_nodup_map hL hp hq h

/-- Membership in an explicit list, by position. -/
macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem))

end GraphLinear.Structured
