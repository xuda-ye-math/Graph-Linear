import GraphLinear.Routines.TapeRelabel

/-!
# Writing the canonical copy and the numbering

`relabel v a` writes, for the permutation `π` in the array `P` (`a + 4`) and the incidence
lists of a graph `K` on `[u]` (entries `a + 2`, offsets `a + 3`), the sorted edge list of the
relabelled graph `π • K` followed by the marker `u` (`Input.edgeWords`, the first part of the
required output of `model def::input`), and then the images `π 0, …, π (u - 1)`
(`Input.permWords`). It inverts `π` into a scoped array `Q` (`a + 5`), and for every vertex
`i` marks the images of the neighbours of `π⁻¹ i` in a scoped array `M` (`a + 6`) and writes
the pairs `i < j` (`outEdges`). Its cost is exactly `10 u² + 24 u + 6 |H| + 12` for `|H|`
incidences (`relabel_wp`).

`canonOut W v a = canonize W v a (relabel v a)`: from the incidence lists of an edge list of
`K`, write the canonical copy `F u K` of the Wiebking hypothesis as a sorted edge list and the
numbering `π : K ≅ F u K` computed by the tape program, leaving the tape blank with the head at
`0` (`canonOut_wp`), in exactly `tapeTime w W K + regBound W + 31 u² + 53 u + 22 m + 38`
operations for `m` edges, where `tapeTime w W K ≤ f A j u`.
-/

namespace GraphLinear.Routines.Tape

open Machine External Structured Incidence

variable {w : ℕ}

/-! ### The edges -/

/-- One vertex of the relabelled graph: mark its neighbours, write its pairs, next vertex. -/
def outRow (v a : ℕ) : Stmt :=
  .seq (markPRow v a) <| .seq (scanOut v a) <|
    .seq (.alu .add (v + 4) (v + 4) (v + 1)) (.alu .lt (v + 3) (v + 4) v)

/-- Write the sorted edge list of the relabelled graph and the marker `u`. -/
def outEdges (v a : ℕ) : Stmt :=
  .seq (.const (v + 4) 0) <| .seq (.alu .lt (v + 3) (v + 4) v) <|
    .seq (.loop (v + 3) (outRow v a)) (.write v)

theorem outEdges_wp {v a u : ℕ} {H : List (ℕ × ℕ)} {π : Equiv.Perm (Fin u)}
    (hH : ∀ p ∈ H, p.1 < u ∧ p.2 < u) (hu : u < 2 ^ w) (hw : 1 < 2 ^ w)
    (hHw : H.length < 2 ^ w) {σ : HState} (h0 : σ.var v = u) (h1 : σ.var (v + 1) = 1)
    (h2 : σ.var (v + 2) = 0) (hO : σ.arr (a + 3) = tab (u + 1) (off H)) (hN : Placed a u H H σ)
    (hP : σ.arr (a + 4) = tab u (permTab π)) (hQ : σ.arr (a + 5) = tab u (permTab π⁻¹))
    (hM : σ.arr (a + 6) = tab u fun _ => 0) :
    WP w (outEdges v a) (fun c σ' => c = 6 * H.length + 10 * u * u + 12 * u + 4 ∧
      σ'.out = σ.out ++ (List.range u).flatMap (fun i => pairsFrom u i (relabelRow H π i)) ++
        [u]) σ := by
  wp_simp [outEdges, h0]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count u (fun i ρ => ρ.var (v + 4) = i ∧
      ρ.var (v + 3) = (if i < u then 1 else 0) ∧ ρ.var v = u ∧ ρ.var (v + 1) = 1 ∧
      ρ.var (v + 2) = 0 ∧ ρ.arr (a + 1) = σ.arr (a + 1) ∧ ρ.arr (a + 2) = σ.arr (a + 2) ∧
      ρ.arr (a + 3) = σ.arr (a + 3) ∧ ρ.arr (a + 4) = σ.arr (a + 4) ∧
      ρ.arr (a + 5) = σ.arr (a + 5) ∧ ρ.arr (a + 6) = (tab u fun _ => 0) ∧
      ρ.out = σ.out ++ (List.range i).flatMap (fun i => pairsFrom u i (relabelRow H π i)))
      (fun i => 6 * deg H (permTab π⁻¹ i) + 10 * u + 11) ?_ ?_ ?_ ?_
  · rintro i ρ hi ⟨-, g3, -⟩
    rw [g3]; split_ifs <;> simp <;> omega
  · rintro i ρ hi ⟨g4, g3, g0, g1, g2, gD, gN, gO, gP, gQ, gM, go⟩
    have hNρ : Placed a u H H ρ := by simp only [Placed, gN, gD]; exact hN
    rw [outRow, wp_seq]
    refine ((markPRow_wp (π := π) hH hu hHw hi (by rw [gO, hO]) hNρ (by rw [gP, hP])
      (by rw [gQ, hQ]) gM g1 g4).frame').mono fun c₁ ρ₁ ⟨⟨hc₁, hM₁⟩, hf₁⟩ => ?_
    have m1 : ∀ x, x ≠ v + 5 → x ≠ v + 6 → x ≠ v + 7 → x ≠ v + 8 → x ≠ v + 10 → x ≠ v + 11 →
        ρ₁.var x = ρ.var x := fun x h5 h6 h7 h8 h10 h11 =>
      hf₁.var x (by simp [markPRow, markPRound, Stmt.Assigns]; omega)
    have m2 : ∀ B, B ≠ a + 6 → ρ₁.arr B = ρ.arr B :=
      fun B hB => hf₁.arr B (by simp [markPRow, markPRound, Stmt.Writes]; omega)
    have mo : ρ₁.out = ρ.out := hf₁.out (by simp [markPRow, markPRound, Stmt.Prints])
    rw [wp_seq]
    refine ((scanOut_wp (i := i) hu hw
      (by rw [m1 v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g0])
      (by rw [m1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g1])
      (by rw [m1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g2])
      (by rw [m1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g4])
      hM₁).frame').mono fun c₂ ρ₂ ⟨⟨hc₂, hM₂, ho₂⟩, hf₂⟩ => ?_
    have n1 : ∀ x, x ≠ v + 7 → x ≠ v + 9 → x ≠ v + 10 → x ≠ v + 12 → ρ₂.var x = ρ₁.var x :=
      fun x h7 h9 h10 h12 => hf₂.var x (by simp [scanOut, scanOutRound, Stmt.Assigns]; omega)
    have n2 : ∀ B, B ≠ a + 6 → ρ₂.arr B = ρ₁.arr B :=
      fun B hB => hf₂.arr B (by simp [scanOut, scanOutRound, Stmt.Writes]; omega)
    have e : ∀ x, x = v ∨ x = v + 1 ∨ x = v + 2 ∨ x = v + 4 → ρ₂.var x = ρ.var x := by
      intro x hx
      rw [n1 x (by omega) (by omega) (by omega) (by omega),
        m1 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    wp_simp [e v (by omega), e (v + 1) (by omega), e (v + 2) (by omega), e (v + 4) (by omega),
      g4, g0, g1, g2]
    refine ⟨by omega, by split_ifs <;> omega, by rw [hc₁, hc₂]; ring,
      by rw [n2 _ (by omega), m2 _ (by omega), gD], by rw [n2 _ (by omega), m2 _ (by omega), gN],
      by rw [n2 _ (by omega), m2 _ (by omega), gO], by rw [n2 _ (by omega), m2 _ (by omega), gP],
      by rw [n2 _ (by omega), m2 _ (by omega), gQ], hM₂, ?_⟩
    rw [ho₂, mo, go, List.range_succ, List.flatMap_append, List.append_assoc]
    simp
  · rintro ρ ⟨-, -, g0, -, -, -, -, -, -, -, -, go⟩
    refine ⟨?_, by rw [g0, go]⟩
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      smul_eq_mul, sum_range_permTab π⁻¹ (deg H), sum_deg_eq_length hH]
    ring
  · simp [h0, h1, h2, hM]

/-! ### The numbering -/

/-- One image: write `P[r]`. -/
def permRound (v a : ℕ) : Stmt :=
  .seq (.load (v + 8) (a + 4) (v + 4)) <| .seq (.write (v + 8)) <|
    .seq (.alu .add (v + 4) (v + 4) (v + 1)) (.alu .lt (v + 3) (v + 4) v)

/-- Write `P[0], …, P[u - 1]`. -/
def permOut (v a : ℕ) : Stmt :=
  .seq (.const (v + 4) 0) <| .seq (.alu .lt (v + 3) (v + 4) v) (.loop (v + 3) (permRound v a))

theorem permOut_wp {v a u : ℕ} {p : ℕ → ℕ} (hu : u < 2 ^ w) {σ : HState} (h0 : σ.var v = u)
    (h1 : σ.var (v + 1) = 1) (hP : σ.arr (a + 4) = tab u p) :
    WP w (permOut v a) (fun c σ' => c = 5 * u + 3 ∧ σ'.out = σ.out ++ tab u p) σ := by
  wp_simp [permOut, h0]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const u (fun r ρ => ρ.var (v + 4) = r ∧
      ρ.var (v + 3) = (if r < u then 1 else 0) ∧ ρ.var v = u ∧ ρ.var (v + 1) = 1 ∧
      ρ.arr (a + 4) = tab u p ∧ ρ.out = σ.out ++ tab r p) 4 ?_ ?_ ?_ ?_
  · rintro r ρ hr ⟨-, g3, -⟩
    rw [g3]; split_ifs <;> simp <;> omega
  · rintro r ρ hr ⟨g4, g3, g0, g1, gP, go⟩
    wp_simp [permRound, g4, g0, g1, gP, go, getD_tab _ hr, length_tab]
    exact ⟨hr, by omega, by split_ifs <;> omega, by rw [tab_succ]; simp⟩
  · rintro ρ ⟨-, -, -, -, -, go⟩
    exact ⟨by ring, go⟩
  · simp [h0, h1, hP]

/-! ### The relabelled graph and the numbering -/

/-- Write the sorted edge list of `π • K`, the marker `u` and the images of `π`. -/
def relabel (v a : ℕ) : Stmt :=
  .scope (a + 5) v <| .seq (invPass v a) <| .scope (a + 6) v <|
    .seq (outEdges v a) (permOut v a)

/-- **Writing the relabelled graph and the numbering.** With `u` in `v`, one and zero in
`v + 1` and `v + 2`, the incidence lists of `H` on `[u]` in `a + 2` and `a + 3` and the
images of `π` in `P` (`a + 4`), `relabel v a` writes the sorted edge list of the relabelled
graph and the images of `π`, in exactly `10 u² + 24 u + 6 |H| + 12` operations. When the rows of
`H` hold the neighbours in `K` this is `edgeWords (π • K) ++ permWords π`. -/
theorem relabel_wp {v a u : ℕ} {H : List (ℕ × ℕ)} {π : Equiv.Perm (Fin u)}
    (hH : ∀ p ∈ H, p.1 < u ∧ p.2 < u) (hw : u + 1 < 2 ^ w) (hHw : H.length < 2 ^ w)
    {σ : HState} (hcap : σ.used + u + u < 2 ^ w) (h0 : σ.var v = u) (h1 : σ.var (v + 1) = 1)
    (h2 : σ.var (v + 2) = 0) (hO : σ.arr (a + 3) = tab (u + 1) (off H)) (hN : Placed a u H H σ)
    (hP : σ.arr (a + 4) = tab u (permTab π)) (hl5 : a + 5 ∉ σ.live) (hl6 : a + 6 ∉ σ.live) :
    WP w (relabel v a) (fun c σ' => c = 10 * u * u + 24 * u + 6 * H.length + 12 ∧
      σ'.out = σ.out ++ ((List.range u).flatMap (fun i => pairsFrom u i (relabelRow H π i)) ++
        [u]) ++ Input.permWords π ∧ σ'.arr (a + 5) = [] ∧ σ'.arr (a + 6) = []) σ := by
  wp_simp [relabel, h0, hl5]
  refine ⟨by omega, ?_⟩
  set τ := σ.alloc (a + 5) u with hτ
  have tA : ∀ B, B ≠ a + 5 → τ.arr B = σ.arr B := fun B hB => by simp [hτ, hB]
  refine ((((invPass_wp (π := π) (by omega) (by simp [hτ, h0]) (by simp [hτ, h1])
    (by rw [tA _ (by omega), hP]) (by simp [hτ, replicate_eq_tab])).frame').used_frame
    fun B _ => by simp [invPass, invRound, Stmt.Pushes]).mono
    fun c₁ ρ₁ ⟨⟨⟨hc₁, hQ₁⟩, hf₁⟩, hu₁⟩ => ?_)
  have m1 : ∀ x, x ≠ v + 3 → x ≠ v + 4 → x ≠ v + 8 → ρ₁.var x = σ.var x := fun x h3 h4 h8 => by
    rw [hf₁.var x (by simp [invPass, invRound, Stmt.Assigns]; omega)]; simp [hτ]
  have m2 : ∀ B, B ≠ a + 5 → ρ₁.arr B = σ.arr B := fun B hB => by
    rw [hf₁.arr B (by simp [invPass, invRound, Stmt.Writes]; omega), tA B hB]
  have e0 : ρ₁.var v = u := by rw [m1 _ (by omega) (by omega) (by omega), h0]
  have uτ : τ.used = σ.used + u := by rw [hτ, HState.used_alloc _ hl5]
  wp_simp [e0, hf₁.live, hl6]
  refine ⟨by simp [hτ, hl6], by omega, ?_⟩
  set τ₂ := ρ₁.alloc (a + 6) u with hτ₂
  have sA : ∀ B, B ≠ a + 6 → τ₂.arr B = ρ₁.arr B := fun B hB => by simp [hτ₂, hB]
  have sv : ∀ x, τ₂.var x = ρ₁.var x := fun x => by simp [hτ₂]
  refine ((outEdges_wp (π := π) hH (by omega) (by omega) hHw (by rw [sv, e0])
    (by rw [sv, m1 _ (by omega) (by omega) (by omega), h1])
    (by rw [sv, m1 _ (by omega) (by omega) (by omega), h2])
    (by rw [sA _ (by omega), m2 _ (by omega), hO])
    (by simp only [Placed, sA _ (show a + 1 ≠ a + 6 by omega), sA _ (show a + 2 ≠ a + 6 by omega),
      m2 _ (show a + 1 ≠ a + 5 by omega), m2 _ (show a + 2 ≠ a + 5 by omega)]; exact hN)
    (by rw [sA _ (by omega), m2 _ (by omega), hP]) (by rw [sA _ (by omega), hQ₁])
    (by simp [hτ₂, replicate_eq_tab])).frame').mono fun c₂ ρ₂ ⟨⟨hc₂, ho₂⟩, hf₂⟩ => ?_
  have n1 : ∀ x, x ≠ v + 3 → x ≠ v + 4 → x ≠ v + 5 → x ≠ v + 6 → x ≠ v + 7 → x ≠ v + 8 →
      x ≠ v + 9 → x ≠ v + 10 → x ≠ v + 11 → x ≠ v + 12 → ρ₂.var x = τ₂.var x :=
    fun x h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => hf₂.var x (by
      simp [outEdges, outRow, markPRow, markPRound, scanOut, scanOutRound, Stmt.Assigns]; omega)
  have hP₂ : ρ₂.arr (a + 4) = tab u (permTab π) := by
    rw [hf₂.arr _ (by simp [outEdges, outRow, markPRow, markPRound, scanOut, scanOutRound,
      Stmt.Writes]), sA _ (by omega), m2 _ (by omega), hP]
  refine (permOut_wp (by omega) (by rw [n1 _ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), sv, e0])
    (by rw [n1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), sv, m1 _ (by omega) (by omega) (by omega), h1])
    hP₂).mono fun c₃ ρ₃ ⟨hc₃, ho₃⟩ => ?_
  refine ⟨by rw [hc₁, hc₂, hc₃]; ring, ?_⟩
  have o1 : ρ₁.out = σ.out := by
    rw [hf₁.out (by simp [invPass, invRound, Stmt.Prints])]; simp [hτ]
  simp only [ho₃, ho₂, hτ₂, HState.alloc_out, o1, permWords_eq_tab,
    List.append_assoc]

/-! ### Canonization with output -/

/-- The edges of an edge list on `[u]` as pairs of numbers below `u`. -/
theorem vals_lt {u : ℕ} (es : List (Fin u × Fin u)) : ∀ e ∈ vals es, e.1 < u ∧ e.2 < u := by
  intro e he
  simp only [vals, List.mem_map] at he
  obtain ⟨f, -, rfl⟩ := he
  exact ⟨f.1.2, f.2.2⟩

/-- For an edge list of `K`, the rows of its incidences hold the neighbours in `K`. -/
theorem mem_row_half_vals {u : ℕ} {K : Graph u} {es : List (Fin u × Fin u)}
    (h : Input.IsEdgeList K es) (a b : Fin u) : (b : ℕ) ∈ row (half (vals es)) a ↔ K.Adj a b := by
  rw [mem_row_half_iff_adj h]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨b.2, h⟩⟩

/-- Canonize the graph of the incidence lists with the tape program `W`, then write its
canonical copy as a sorted edge list and the numbering. -/
def canonOut (W : Program) (v a : ℕ) : Stmt := canonize W v a (relabel v a)

variable {A j κW : ℕ} {F : ∀ u, Graph u → Graph u} {W : Program}

/-- **Canonization by the tape program, with output.** Let the arrays `a + 2` and `a + 3` hold
the compressed incidence lists of an edge list `es` of `K` on `[u]` (as built by
`Incidence.build`), `u` be in `v`, the arrays `a + 4, a + 5, a + 6` be dead, the tape blank with
the head at `0`, and the word length admissible for `W`. Then `canonOut W v a` appends to the
output the sorted edge list of the canonical copy `F u K` of the Wiebking hypothesis, with its
marker `u`, and the images of the isomorphism `K ≅ F u K` computed by `W`; it leaves the tape
blank with the head at `0`. The cost is exactly
`tapeTime w W K + regBound W + 31 u² + 53 u + 22 |es| + 38`, with `tapeTime w W K ≤ f A j u`. -/
theorem canonOut_wp (hW : WiebkingSpec A j W κW F) {v a u : ℕ} {K : Graph u}
    {es : List (Fin u × Fin u)} (hK : Input.IsEdgeList K es) (hwW : κW * Scales.b u ≤ w)
    (hw : u * u + u + 1 < 2 ^ w) (hm : 2 * es.length < 2 ^ w) {σ : HState}
    (hcap : σ.used + u + u + u < 2 ^ w) (h0 : σ.var v = u)
    (hO : σ.arr (a + 3) = tab (u + 1) (off (half (vals es))))
    (hP : Placed a u (half (vals es)) (half (vals es)) σ) (hl4 : a + 4 ∉ σ.live)
    (hl5 : a + 5 ∉ σ.live) (hl6 : a + 6 ∉ σ.live) (hM : σ.arr (a + 6) = [])
    (hT : σ.tape = fun _ => false) (hh : σ.head = 0) :
    WP w (canonOut W v a) (fun c σ' => c = tapeTime w W K + Program.regBound W + 31 * u * u +
        53 * u + 22 * es.length + 38 ∧
      σ'.out = σ.out ++ Input.edgeWords (F u K) ++ Input.permWords (hW.labelIso hwW K) ∧
      σ'.tape = (fun _ => false) ∧ σ'.head = 0) σ := by
  have hH := mem_half_lt (vals_lt es)
  have hHl : (half (vals es)).length = 2 * es.length := by rw [length_half]; simp [vals]
  refine canonize_wp hW hK hwW hw hm (by omega) h0 hO hP hl4 hl6 hM hT hh fun τ hD => ?_
  have hlive : τ.live = (a + 4) :: σ.live := hD.live
  refine ((relabel_wp (π := tapeLabel w W K) hH (by nlinarith) (by omega)
    (by rw [hD.used]; omega) (by rw [hD.var v (by omega), h0]) hD.one hD.zero
    (by rw [hD.arr _ (by omega), hO])
    (by simp only [Placed, hD.arr _ (show a + 1 ≠ a + 4 by omega),
      hD.arr _ (show a + 2 ≠ a + 4 by omega)]; exact hP) hD.perm
    (by rw [hlive]; simp [hl5]) (by rw [hlive]; simp [hl6])).frame').mono
    fun c τ' ⟨⟨hc, ho, _, _⟩, hf⟩ => ?_
  have ht := hf.tape (by simp [relabel, invPass, invRound, outEdges, outRow, markPRow,
    markPRound, scanOut, scanOutRound, permOut, permRound, Stmt.Moves])
  refine ⟨by rw [hc, hHl]; ring, ?_, by simp [ht.1, hD.tape], by simp [ht.2, hD.head]⟩
  simp only [HState.free_out, ho, hD.out, ← edgeWords_smul hH (mem_row_half_vals hK),
    (hW.writes hwW K).2.2, List.append_assoc]
  rfl

end GraphLinear.Routines.Tape
