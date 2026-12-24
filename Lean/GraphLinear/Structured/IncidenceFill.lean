import GraphLinear.Structured.IncidenceSpec
import GraphLinear.Structured.ExampleWP

/-!
# The filling pass of the incidence lists

The second pass over the stored edges (`model lem::exact_comparison`: "a second pass over the
stored entries builds both directions of the adjacency lists"), with the names of
`GraphLinear.Structured.IncidencePasses`: for every stored edge `(u, v)` the entry `v` is placed
at the current position of `u` and `u` at the current position of `v` (`place`), and the
positions advance.

`Placed a n H P σ` is the invariant: the positions are `off H v + deg P v` and the entry list
`N` holds the rows of the prefix `P` of the incidences `H` at the offsets of `H`. One placement
extends `P` by one incidence (`place_wp`), one round by the two incidences of one edge, and the
pass places all incidences in `14 m + 3` operations (`fillPass_wp`).
-/

namespace GraphLinear.Structured.Incidence

open Machine

variable {w : ℕ}

/-- Place the entry `y` in the row of `x`: `p := D[x]; N[p] := y; D[x] := p + 1`. -/
def place (t a x y : ℕ) : Stmt :=
  .seq (.load (t + 7) (a + 1) x) <| .seq (.store (a + 2) (t + 7) y) <|
    .seq (.alu .add (t + 7) (t + 7) (t + 4)) (.store (a + 1) x (t + 7))

/-- The state of the filling pass when the incidences `P` (a prefix of `H`) are placed: the
positions are `off H v + deg P v` and `N` holds the rows of `P` at the offsets of `H`. -/
def Placed (a n : ℕ) (H P : List (ℕ × ℕ)) (σ : HState) : Prop :=
  σ.arr (a + 1) = tab n (fun v => off H v + deg P v) ∧ (σ.arr (a + 2)).length = H.length ∧
    ∀ v < n, ∀ k < deg P v, (σ.arr (a + 2))[off H v + k]? = (row P v)[k]?

@[simp] theorem placed_setVar {a n : ℕ} {H P : List (ℕ × ℕ)} (σ : HState) (x v : ℕ) :
    Placed a n H P (σ.setVar x v) ↔ Placed a n H P σ := Iff.rfl

theorem place_wp {t a n x y X Y : ℕ} {H P : List (ℕ × ℕ)} (hx7 : x ≠ t + 7) (hy7 : y ≠ t + 7)
    (hpre : P ++ [(X, Y)] <+: H) (hH : ∀ p ∈ H, p.1 < n) (hX : X < n)
    (hHw : H.length < 2 ^ w) {σ : HState} (hxv : σ.var x = X) (hyv : σ.var y = Y)
    (h4 : σ.var (t + 4) = 1) (hP : Placed a n H P σ) :
    WP w (place t a x y) (fun c σ' => c = 4 ∧ Placed a n H (P ++ [(X, Y)]) σ' ∧
      (∀ z, z ≠ t + 7 → σ'.var z = σ.var z) ∧
      ∀ A, A ≠ a + 1 → A ≠ a + 2 → σ'.arr A = σ.arr A) σ := by
  obtain ⟨hD, hN, hrows⟩ := hP
  obtain ⟨hlt, hrows'⟩ := place_step hpre hH hX hN hrows
  wp_simp [place, Placed, hxv, hyv, h4, hD, hx7, hy7, getD_tab _ hX, length_tab, set_tab]
  refine ⟨hX, hlt, by omega, hX, ⟨tab_congr fun v _ => ?_, hN, hrows'⟩, fun z hz => by simp [hz],
    fun A h1 h2 => by simp [h1, h2]⟩
  rw [Function.update_apply, deg_append, deg_singleton]
  by_cases hv : v = X
  · subst hv; simp; omega
  · simp [hv, Ne.symm hv]

theorem getElem?_flat_two_mul {es : List (ℕ × ℕ)} {i : ℕ} (hi : i < es.length) :
    (flat es)[2 * i]? = some es[i].1 ∧ (flat es)[2 * i + 1]? = some es[i].2 := by
  induction es generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero => simp [flat]
    | succ i =>
      have := ih (Nat.lt_of_succ_lt_succ hi)
      simp only [flat, List.flatMap_cons] at this ⊢
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, show 2 * i + 2 + 1 = 2 * i + 1 + 2 by ring]
      simpa using this

theorem half_take_prefix (es : List (ℕ × ℕ)) (i : ℕ) : half (es.take i) <+: half es :=
  ⟨half (es.drop i), by rw [← half_append, List.take_append_drop]⟩

/-- One round of the filling pass: read the edge `(u, v)` and place `v` in the row of `u` and
`u` in the row of `v`. -/
def fillRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 5) a (t + 2)) <| .seq (.alu .add (t + 2) (t + 2) (t + 4)) <|
    .seq (.load (t + 6) a (t + 2)) <| .seq (.alu .add (t + 2) (t + 2) (t + 4)) <|
      .seq (place t a (t + 5) (t + 6)) <| .seq (place t a (t + 6) (t + 5))
        (.alu .lt (t + 3) (t + 2) (t + 1))

/-- The filling pass: the incidences of all edges are placed. -/
def fillPass (t a : ℕ) : Stmt :=
  .seq (.const (t + 2) 0) <| .seq (.alu .lt (t + 3) (t + 2) (t + 1)) (.loop (t + 3) (fillRound t a))

theorem fillPass_wp {t a n : ℕ} {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hm : 2 * es.length < 2 ^ w) {σ : HState} (h0 : σ.var t = n)
    (h1 : σ.var (t + 1) = 2 * es.length) (h4 : σ.var (t + 4) = 1) (hE : σ.arr a = flat es)
    (hP : Placed a n (half es) [] σ) :
    WP w (fillPass t a)
      (fun c σ' => c = 14 * es.length + 3 ∧ Placed a n (half es) (half es) σ') σ := by
  have hH := fst_mem_half hes
  have hHw : (half es).length < 2 ^ w := by rw [length_half]; exact hm
  wp_simp [fillPass, h1]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const es.length (fun i σ' => σ'.var (t + 2) = 2 * i ∧
      σ'.var (t + 3) = (if 2 * i < 2 * es.length then 1 else 0) ∧ σ'.var t = n ∧
      σ'.var (t + 1) = 2 * es.length ∧ σ'.var (t + 4) = 1 ∧ σ'.arr a = flat es ∧
      Placed a n (half es) (half (es.take i)) σ') 13 ?_ ?_ ?_ ?_
  · rintro i σ' hi ⟨-, h3, -⟩
    rw [h3]; split_ifs <;> simp <;> omega
  · rintro i σ' hi ⟨h2, h3, h0, h1, h4, hE, hP⟩
    obtain ⟨g1, g2⟩ := getElem?_flat_two_mul hi
    have he := hes es[i] (List.getElem_mem hi)
    have hpre := half_take_prefix es (i + 1)
    rw [half_take_succ hi] at hpre
    wp_simp [fillRound, h2, h0, h1, h4, hE, g1, g2, length_flat]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    refine (place_wp (X := es[i].1) (Y := es[i].2) (P := half (es.take i)) (by simp) (by simp)
      ((List.prefix_append _ _).trans (by simpa using hpre)) hH he.1 hHw (by simp) (by simp)
      (by simp [h4]) (by simpa using hP)).mono fun c σ₁ ⟨hc, hP₁, hv₁, ha₁⟩ => ?_
    refine (place_wp (X := es[i].2) (Y := es[i].1) (P := half (es.take i) ++ [(es[i].1, es[i].2)])
      (by simp) (by simp) (by simpa using hpre) hH he.2 hHw (by rw [hv₁ _ (by simp)]; simp)
      (by rw [hv₁ _ (by simp)]; simp) (by rw [hv₁ _ (by simp)]; simp [h4]) hP₁).mono
      fun c' σ₂ ⟨hc', hP₂, hv₂, ha₂⟩ => ?_
    have e2 : σ₂.var (t + 2) = 2 * (i + 1) := by
      rw [hv₂ _ (by simp), hv₁ _ (by simp)]; simp; ring
    have e1 : σ₂.var (t + 1) = 2 * es.length := by rw [hv₂ _ (by simp), hv₁ _ (by simp)]; simp [h1]
    have e0 : σ₂.var t = n := by rw [hv₂ _ (by simp), hv₁ _ (by simp)]; simp [h0]
    have e4 : σ₂.var (t + 4) = 1 := by rw [hv₂ _ (by simp), hv₁ _ (by simp)]; simp [h4]
    have eE : σ₂.arr a = flat es := by
      rw [ha₂ _ (by simp) (by simp), ha₁ _ (by simp) (by simp)]; simp [hE]
    simp only [e2, e1, e0, e4, eE, hc, hc', placed_setVar, half_take_succ hi, List.append_assoc,
      List.cons_append, List.nil_append] at hP₂ ⊢
    exact ⟨by split_ifs <;> omega, by simp, trivial, trivial, trivial, trivial, trivial, trivial,
      hP₂⟩
  · rintro σ' ⟨-, -, -, -, -, -, hP⟩
    exact ⟨by ring, by simpa using hP⟩
  · simpa [h0, h1, h4, hE] using hP

end GraphLinear.Structured.Incidence
