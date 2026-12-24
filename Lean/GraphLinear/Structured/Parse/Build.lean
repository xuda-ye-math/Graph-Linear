import GraphLinear.Structured.Parse.Main
import GraphLinear.Structured.Incidence
import GraphLinear.Structured.WPTransfer

/-!
# Reading a graph and building its incidence lists

`readBuild fmt t a k` reads a presentation of a graph `G` in the grammar `fmt`, builds the
compressed incidence lists of the stored edge list (`Incidence.build`) and runs `k`
(`readBuild_wp`): the continuation starts in a state described by `Parse.Parsed` and
`Incidence.Built`, after at most `50 (n + |E(G)| + 1)` operations, on every presentation.
`readBuildCap fmt t a kf k` does the same for the second graph with the capacity in `t + 2` and
runs `kf` if the cutoff fires (`readBuildCap_wp`).

As a complete program for every grammar, `degSeq fmt` reads a presentation of `G`, builds the
incidence lists and writes the degrees `deg 0, …, deg (n - 1)` read off the offsets.
`degSeq_run`: on words of `wordSize κ n` bits for `κ ≥ 4`, on every presentation of every graph
followed by any words and from every initial memory, the compiled program halts within
`420 (n + |E(G)| + 1)` machine steps with the degree sequence of `G` as output;
`degSeq_time` bounds `T(G, H)` and `T(G)` accordingly.
-/

namespace GraphLinear.Structured.Parse

open Machine Input Incidence

variable {w : ℕ}

/-- Read a presentation of a graph in the grammar `fmt`, build its compressed incidence lists
and run `k`. Variables `t, …, t + 11`, arrays `a, …, a + 3`. -/
def readBuild (fmt : Format) (t a : ℕ) (k : Stmt) : Stmt := parse fmt t a (build t a k)

/-- **Reading and building.** On every presentation `x` of a graph `G` on `[n]` at the start of
the input, `k` runs from a state `τ` with `Built t a n (vals es) σ₁ τ` for an edge list `es` of
`G` and a state `σ₁` after the presentation (`Parsed`), within `50 (n + |E(G)| + 1)`
operations; the four arrays are released after `k`. -/
theorem readBuild_wp (fmt : Format) {t a n : ℕ} {G : Graph n} {x rest : List ℕ}
    (hx : Presents fmt n G x) {k : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (hw : 2 * (n + n * n + 1) < 2 ^ w) (hu : σ.used + 2 * n + 4 * edgeCount G + 1 < 2 ^ w)
    (hin : σ.inp = x ++ rest) (ha : a ∉ σ.live) (ha1 : a + 1 ∉ σ.live) (ha2 : a + 2 ∉ σ.live)
    (ha3 : a + 3 ∉ σ.live)
    (hk : ∀ σ₁ τ (es : List (Fin n × Fin n)) c₀, Parsed t a n G rest σ σ₁ → IsEdgeList G es →
      σ₁.arr a = flat (vals es) → Built t a n (vals es) σ₁ τ → c₀ ≤ 50 * (n + edgeCount G + 1) →
      WP w k (fun c τ' => Q (c₀ + c) ((((τ'.free (a + 3)).free (a + 2)).free (a + 1)).free a)) τ) :
    WP w (readBuild fmt t a k) Q σ := by
  refine parse_wp fmt hx hw (by omega) hin ha fun σ₁ c₀ hp hc₀ => ?_
  obtain ⟨es, hes, hE, h1⟩ := hp.edges
  have hlen := hes.length_eq
  have hl := hp.live
  refine build_wp (vals_lt es) (by rw [hp.used, length_vals]; omega) hp.order
    (by rw [h1, length_vals]) hE (by simp [hl, ha1]) (by simp [hl, ha2]) (by simp [hl, ha3])
    fun τ hb => (hk σ₁ τ es (c₀ + (12 * n + 30 * (vals es).length + 19)) hp hes hE hb
      (by rw [length_vals]; omega)).mono fun c τ' h => post_congr h (by omega)

/-- Read a presentation of the second graph with the capacity in `t + 2`: if the cutoff fires
run `kf`, otherwise build the compressed incidence lists and run `k`. -/
def readBuildCap (fmt : Format) (t a : ℕ) (kf k : Stmt) : Stmt :=
  parseCap fmt t a (.ite (t + 3) kf (build t a k))

/-- **Reading and building with a cutoff.** On every presentation `x` of a graph `G` on `[n]`
at the start of the input, with the capacity `cap ≤ n²` in `t + 2`: if `|E(G)| ≤ cap`, `k` runs
as after `readBuild`, within `51 (n + |E(G)| + 1)` operations; if `|E(G)| > cap`, `kf` runs from
a state after the cutoff fired (`Failed`), within `21 (n + cap + 1)` operations. -/
theorem readBuildCap_wp (fmt : Format) {t a n cap : ℕ} {G : Graph n} {x rest : List ℕ}
    (hx : Presents fmt n G x) {kf k : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (hw : 2 * (n + n * n + 1) < 2 ^ w) (hu : σ.used + 2 * n + 4 * edgeCount G + 1 < 2 ^ w)
    (hcap : cap ≤ n * n) (h2 : σ.var (t + 2) = cap) (hin : σ.inp = x ++ rest)
    (ha : a ∉ σ.live) (ha1 : a + 1 ∉ σ.live) (ha2 : a + 2 ∉ σ.live) (ha3 : a + 3 ∉ σ.live)
    (hk : edgeCount G ≤ cap → ∀ σ₁ τ (es : List (Fin n × Fin n)) c₀,
      Parsed t a n G rest σ σ₁ → IsEdgeList G es → σ₁.arr a = flat (vals es) →
      Built t a n (vals es) σ₁ τ → c₀ ≤ 51 * (n + edgeCount G + 1) →
      WP w k (fun c τ' => Q (c₀ + c) ((((τ'.free (a + 3)).free (a + 2)).free (a + 1)).free a)) τ)
    (hkf : cap < edgeCount G →
      FailCont w t a n (2 * (n + cap + 1)) (21 * (n + cap + 1)) σ kf Q) :
    WP w (readBuildCap fmt t a kf k) Q σ := by
  refine parseCap_wp fmt hx hw (by omega) hcap h2 hin ha (fun hc σ₁ c₀ hp hc₀ => ?_)
    (fun hc τ c₀ hf hc₀ => ?_)
  · rw [wp_ite]; simp only [hp.ok, ↓reduceIte]
    obtain ⟨es, hes, hE, h1⟩ := hp.edges
    have hlen := hes.length_eq
    have hl := hp.live
    refine build_wp (vals_lt es) (by rw [hp.used, length_vals]; omega) hp.order
      (by rw [h1, length_vals]) hE (by simp [hl, ha1]) (by simp [hl, ha2]) (by simp [hl, ha3])
      fun τ hb => (hk hc σ₁ τ es (c₀ + (12 * n + 30 * (vals es).length + 19) + 1) hp hes hE hb
        (by rw [length_vals]; omega)).mono fun c τ' h => post_congr h (by omega)
  · rw [wp_ite]; simp only [hf.fail, one_ne_zero, ↓reduceIte]
    exact (hkf hc τ (c₀ + 1) hf (by omega)).mono fun c τ' h => post_congr h (by omega)

/-! ### The degree sequence -/

/-- Write `O[v + 1] - O[v]` for `v < n`, with `n` in the variable `0`, the constant one in `4`
and the offsets `O` in the array `3`. Variables `12, …, 16`. -/
def outDegs : Stmt :=
  .seq (.const 12 0) <| .seq (.alu .lt 13 12 0) <| .loop 13 <|
    .seq (.load 14 3 12) <| .seq (.alu .add 12 12 4) <| .seq (.load 15 3 12) <|
      .seq (.alu .sub 16 15 14) <| .seq (.write 16) (.alu .lt 13 12 0)

theorem outDegs_wp {n : ℕ} {f : ℕ → ℕ} (hn : n < 2 ^ w) (h1w : 1 < 2 ^ w)
    (hf : ∀ v ≤ n, f v < 2 ^ w) {τ : HState} (h0 : τ.var 0 = n) (h4 : τ.var 4 = 1)
    (hO : τ.arr 3 = tab (n + 1) f) :
    WP w outDegs (fun c τ' => c = 7 * n + 3 ∧
      τ'.out = τ.out ++ (List.range n).map fun v => f (v + 1) - f v) τ := by
  wp_simp [outDegs, h0]
  refine ⟨ite_lt_two_pow _ h1w, ?_⟩
  refine wp_loop_count_const n (fun i ρ => ρ.var 0 = n ∧ ρ.var 4 = 1 ∧ ρ.var 12 = i ∧
      ρ.var 13 = (if i < n then 1 else 0) ∧ ρ.arr 3 = tab (n + 1) f ∧
      ρ.out = τ.out ++ (List.range i).map fun v => f (v + 1) - f v) 6 ?_ ?_ ?_ ?_
  · rintro i ρ hi ⟨-, -, -, g13, -⟩
    rw [g13]; by_cases hin : i < n <;> simp [hin] <;> omega
  · rintro i ρ hi ⟨g0, g4, g12, g13, g3, gout⟩
    wp_simp [g0, g4, g12, g3, getD_tab _ (show i < n + 1 by omega),
      getD_tab _ (show i + 1 < n + 1 by omega), gout]
    have := hf (i + 1) (by omega)
    refine ⟨by simp; omega, by omega, by simp; omega, by omega, ite_lt_two_pow _ h1w, ?_⟩
    simp [List.range_succ]
  · rintro ρ ⟨-, -, -, -, -, gout⟩
    exact ⟨by ring, gout⟩
  · simp [h0, h4, hO]

/-- Read a presentation in the grammar `fmt`, build the incidence lists and write the degree
of every vertex. -/
def degSeq (fmt : Format) : Stmt := readBuild fmt 0 0 outDegs

/-- For an edge list of `G`, the row of every vertex of the incidences has its degree as
length. -/
theorem deg_half_eq_degree {n : ℕ} {G : Graph n} {es : List (Fin n × Fin n)}
    (h : IsEdgeList G es) [DecidableRel G.Adj] (v : Fin n) :
    deg (half (vals es)) v = G.degree v := by
  rw [← (isNeighbourRows_rowsOf h).length_eq_degree, ← List.length_map Fin.val,
    map_val_rowsOf, deg]

/-- The degree sequence `deg 0, …, deg (n - 1)` of a graph. -/
noncomputable def degrees {n : ℕ} (G : Graph n) : List ℕ := by
  classical exact List.ofFn fun v => G.degree v

theorem degrees_eq {n : ℕ} {G : Graph n} {es : List (Fin n × Fin n)} (h : IsEdgeList G es) :
    degrees G = (List.range n).map (deg (half (vals es))) := by
  classical
  refine List.ext_getElem (by simp [degrees]) fun i h₁ h₂ => ?_
  simp only [degrees, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact (deg_half_eq_degree h ⟨i, by simpa [degrees] using h₁⟩).symm

/-- `degSeq` writes the degree sequence of `G` within `60 (n + |E(G)| + 1)` operations. -/
theorem degSeq_wp (fmt : Format) {n : ℕ} {G : Graph n} {x rest : List ℕ}
    (hx : Presents fmt n G x) (hw : 4 * (n + n * n + 1) < 2 ^ w) :
    WP w (degSeq fmt) (fun c σ' => c ≤ 60 * (n + edgeCount G + 1) ∧ σ'.out = degrees G)
      (HState.start (x ++ rest)) := by
  have hm := two_mul_edgeCount_add_le G
  refine readBuild_wp fmt (rest := rest) hx (by omega) (by simp; omega) (by simp) (by simp)
    (by simp) (by simp) (by simp) fun σ₁ τ es c₀ hp hes hE hb hc₀ => ?_
  have hlen := hes.length_eq
  have hoff : ∀ v ≤ n, off (half (vals es)) v ≤ 2 * edgeCount G := fun v hv => by
    have := off_le_length (fst_mem_half (vals_lt es)) hv
    rw [length_half, length_vals] at this; omega
  refine (outDegs_wp (n := n) (f := off (half (vals es))) (by omega) (by omega)
    (fun v hv => by have := hoff v hv; omega) (by rw [hb.var 0 (by omega), hp.order])
    (by simpa using hb.one) (by simpa using hb.offs)).mono fun c τ' ⟨hc, hout⟩ =>
      ⟨by omega, ?_⟩
  simp only [HState.free_out, hout, hb.out, hp.out, HState.start_out, List.nil_append,
    degrees_eq hes]
  exact List.map_congr_left fun v _ => by rw [off_succ]; omega

theorem four_mul_lt_two_pow_wordSize {κ : ℕ} (hκ : 4 ≤ κ) (n : ℕ) :
    4 * (n + n * n + 1) < 2 ^ wordSize κ n :=
  linear_lt_two_pow_wordSize (C := 4) (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ κ - 2))) le_rfl

/-- **The degree sequence on the word RAM, for every grammar.** With words of `wordSize κ n`
bits for `κ ≥ 4`, on every presentation `x` of every graph `G` on `[n]` in the grammar `fmt`,
followed by any words `y`, and from every initial memory, the compiled `degSeq fmt` halts within
`420 (n + |E(G)| + 1)` steps and outputs the degree sequence of `G`. -/
theorem degSeq_run (fmt : Format) {κ : ℕ} (hκ : 4 ≤ κ) {n : ℕ} {G : Graph n} {x : List ℕ}
    (hx : Presents fmt n G x) (y : List ℕ) (g : Garbage (wordSize κ n)) :
    ∃ t s, HaltsIn (wordSize κ n) (compile (degSeq fmt)) (init _ (x ++ y) g) t s ∧
      t ≤ 420 * (n + edgeCount G + 1) ∧ s.out = degrees G := by
  obtain ⟨c, σ', t, s, ⟨hc, hout⟩, ht, hle, hs⟩ :=
    (degSeq_wp fmt (rest := y) hx (four_mul_lt_two_pow_wordSize hκ n)).compile_run g
  exact ⟨t, s, ht, by omega, by rw [hs, hout]⟩

/-- **The degree sequence against `T(G, H)` and `T(G)`**, for every grammar. -/
theorem degSeq_time (fmt : Format) {κ : ℕ} (hκ : 4 ≤ κ) {n : ℕ} (G H : Graph n) :
    Time fmt κ (compile (degSeq fmt)) G H ≤ ((7 * (60 * (n + edgeCount G + 1)) : ℕ) : ℕ∞) ∧
      TimeSup fmt κ (compile (degSeq fmt)) G ≤
        ((7 * (60 * (n + edgeCount G + 1)) : ℕ) : ℕ∞) :=
  time_le_of_wp_edgeCount (fun n m => 60 * (n + m + 1)) (fun n _ _ _ y hx _ =>
    (degSeq_wp fmt (rest := y) hx (four_mul_lt_two_pow_wordSize hκ n)).mono
      fun _ _ h => h.1) G H

end GraphLinear.Structured.Parse
