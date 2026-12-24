import GraphLinear.Routines.LocalCanon
import GraphLinear.Structured.WPTransfer

/-!
# The local canonization as a program of the word RAM

A complete program built from the routines of the structured layer: `localProg W` reads a
coloured structure `X` on `[u]` from the input as the words
`u, vc 0, …, vc (u - 1), pc 0 0, pc 0 1, …, pc (u - 1) (u - 1)`, computes its canonical
labelling by `localCall` (compression of the colours, the gadget of `model lem::relations`
and one call of the tape program `W` of the Wiebking hypothesis), and writes the labels
`ρ 0, …, ρ (u - 1)` of `ρ = Relations.localCanon C X`, where `C = hW.canonizerAt w` is the
canonizer of the word length.

* `localProg_wp`: at most `localCost A j W u + 6 u² + 12 u + 15` structured operations;
* `localProg_run`: on words of `wordSize κ n` bits with `u ≤ n`, `κ ≥ 18` and `κ ≥ 9 κW`, for
  every structure whose colours are words, on its input followed by any words and from every
  initial memory, the compiled program halts within
  `7 (localCost A j W u + 6 u² + 12 u + 15)` machine steps with the output `permWords ρ`.

Variables `0, …, 5` serve the reading and writing (`0` holds `u`, `1` holds `u²`, `2` the
constant one) and `6, …, 80` the local canonization; the arrays are `0` (vertex colours), `1`
(pair colours), `2` (the labels) and `3, …, 17` (the local canonization).
-/

namespace GraphLinear.Routines.Local

open Machine Structured Relations Tape

variable {w : ℕ}

/-! ### Reading and writing an array -/

/-- Read `A[0], A[1], …` from the input; the number of words is in the variable `lv`. -/
def readArr (A lv : ℕ) : Stmt :=
  .seq (.const 3 0) <| .seq (.alu .lt 4 3 lv) <| .loop 4 <|
    .seq (.read 5) <| .seq (.store A 3 5) <| .seq (.alu .add 3 3 2) (.alu .lt 4 3 lv)

/-- Write `A[0], A[1], …`; the number of words is in the variable `lv`. -/
def writeArr (A lv : ℕ) : Stmt :=
  .seq (.const 3 0) <| .seq (.alu .lt 4 3 lv) <| .loop 4 <|
    .seq (.load 5 A 3) <| .seq (.write 5) <| .seq (.alu .add 3 3 2) (.alu .lt 4 3 lv)

theorem drop_tab {L i : ℕ} (f : ℕ → ℕ) (hi : i < L) :
    (tab L f).drop i = f i :: (tab L f).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi)]
  simp [tab]

theorem readArr_wp {A lv L : ℕ} {f : ℕ → ℕ} {rest : List ℕ} (hlv : lv ≤ 1)
    (hf : ∀ i < L, f i < 2 ^ w) (hw : L + 1 < 2 ^ w) {σ : HState} (h0 : σ.var lv = L)
    (h2 : σ.var 2 = 1) (hA : (σ.arr A).length = L) (hin : σ.inp = tab L f ++ rest) :
    WP w (readArr A lv) (fun c σ' => c = 5 * L + 3 ∧ σ'.arr A = tab L f ∧ σ'.inp = rest) σ := by
  have n3 : lv ≠ 3 := by omega
  have n4 : lv ≠ 4 := by omega
  have n5 : lv ≠ 5 := by omega
  have n2 : lv ≠ 2 := by omega
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ → ℕ, σ.arr A = tab L r₀ := ⟨_, eq_tab hA⟩
  wp_simp [readArr, h0, n3]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const L (fun i ρ => ρ.var 3 = i ∧
      ρ.var 4 = (if i < L then 1 else 0) ∧ ρ.var lv = L ∧ ρ.var 2 = 1 ∧
      ρ.arr A = tab L (fun x => if x < i then f x else r₀ x) ∧
      ρ.inp = (tab L f).drop i ++ rest) 4 ?_ ?_ ?_ ?_
  · rintro i ρ hi ⟨-, g4, -⟩
    rw [g4]; split_ifs <;> simp <;> omega
  · rintro i ρ hi ⟨g3, g4, g0, g2, gA, gin⟩
    have hfi := hf i hi
    wp_simp [g3, g0, g2, gA, gin, drop_tab f hi, n3, n4, n5, length_tab, set_tab,
      List.cons_append]
    refine ⟨hfi, hi, by omega, by split_ifs <;> omega, tab_congr fun x _ => ?_⟩
    rw [Function.update_apply]
    split_ifs with h1 h2 h3 <;> first | rfl | omega | (subst h1; rfl)
  · rintro ρ ⟨-, -, -, -, gA, gin⟩
    refine ⟨by ring, gA.trans (tab_congr fun x hx => by simp [hx]), ?_⟩
    rw [gin, List.drop_of_length_le (by simp)]
    rfl
  · simp [h0, h2, hr₀, hin, n3, n4]

theorem writeArr_wp {A lv L : ℕ} {f : ℕ → ℕ} (hlv : lv ≤ 1) (hw : L + 1 < 2 ^ w)
    {σ : HState} (h0 : σ.var lv = L) (h2 : σ.var 2 = 1) (hA : σ.arr A = tab L f) :
    WP w (writeArr A lv) (fun c σ' => c = 5 * L + 3 ∧ σ'.out = σ.out ++ tab L f) σ := by
  have n3 : lv ≠ 3 := by omega
  have n4 : lv ≠ 4 := by omega
  have n5 : lv ≠ 5 := by omega
  wp_simp [writeArr, h0, n3]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const L (fun i ρ => ρ.var 3 = i ∧
      ρ.var 4 = (if i < L then 1 else 0) ∧ ρ.var lv = L ∧ ρ.var 2 = 1 ∧
      ρ.arr A = tab L f ∧ ρ.out = σ.out ++ tab i f) 4 ?_ ?_ ?_ ?_
  · rintro i ρ hi ⟨-, g4, -⟩
    rw [g4]; split_ifs <;> simp <;> omega
  · rintro i ρ hi ⟨g3, g4, g0, g2, gA, go⟩
    wp_simp [g3, g0, g2, gA, go, n3, n4, n5, length_tab, getD_tab _ hi]
    refine ⟨hi, by omega, by split_ifs <;> omega, ?_⟩
    rw [tab_succ, List.append_assoc]
  · rintro ρ ⟨-, -, -, -, -, go⟩
    exact ⟨by ring, go⟩
  · simp [h0, h2, hA, n3, n4]

/-! ### The program -/

/-- Read a coloured structure, canonize it locally with the tape program `W`, and write the
canonical labelling. -/
def localProg (W : Program) : Stmt :=
  .seq (.read 0) <| .seq (.alu .mul 1 0 0) <| .seq (.const 2 1) <|
    .scope 0 0 <| .seq (readArr 0 0) <| .scope 1 1 <| .seq (readArr 1 1) <|
      .scope 2 0 <| .seq (localCall W 6 0 0 1 2 3) (writeArr 2 0)

/-- The words that present a coloured structure: its order, its vertex colours and its pair
colours row by row. -/
def colouredWords {u : ℕ} (X : Coloured u) : List ℕ :=
  u :: (tab u (vcN X) ++ tab (u * u) (pcTab X))

/-- The memory needed besides the three arrays is available when `N² + N + 9` is a word. -/
theorem cells_le (u : ℕ) :
    u * u + 2 * u + 8 * gadgetOrder u + 1 ≤ gadgetOrder u * gadgetOrder u + gadgetOrder u + 9 := by
  have h := le_gadgetOrder u
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp [gadgetOrder_eq]
  · have h36 : 36 ≤ gadgetOrder u := by nlinarith
    have : 36 * gadgetOrder u ≤ gadgetOrder u * gadgetOrder u := Nat.mul_le_mul_right _ h36
    nlinarith

variable {A j κW : ℕ} {F : ∀ u, Graph u → Graph u} {W : Program}

theorem localProg_wp (hW : WiebkingSpec A j W κW F) {u : ℕ} (X : Coloured u) (rest : List ℕ)
    (hwW : κW * Scales.b (gadgetOrder u) ≤ w)
    (hw : gadgetOrder u * gadgetOrder u + gadgetOrder u + 9 < 2 ^ w)
    (hvc : ∀ x < u, vcN X x < 2 ^ w) (hpc : ∀ t < u * u, pcTab X t < 2 ^ w) :
    WP w (localProg W) (fun c σ' => c ≤ localCost A j W u + 6 * (u * u) + 12 * u + 15 ∧
      σ'.out = Input.permWords (localCanon (hW.canonizerAt w) X))
      (HState.start (colouredWords X ++ rest)) := by
  have hge := le_gadgetOrder u
  have hcell := cells_le u
  have hcost := tapeTime_add_le_localCost hW X hwW
  have hin : colouredWords X ++ rest =
      u :: (tab u (vcN X) ++ (tab (u * u) (pcTab X) ++ rest)) := by simp [colouredWords]
  wp_simp [localProg, hin]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  refine (((readArr_wp (A := 0) (lv := 0) (L := u) (f := vcN X)
    (rest := tab (u * u) (pcTab X) ++ rest) (by omega) hvc (by omega) (by simp) (by simp)
    (by simp) (by simp)).frame').used_frame fun B _ => by simp [readArr, Stmt.Pushes]).mono
    fun c₁ σ₁ ⟨⟨⟨hc₁, hA₁, hin₁⟩, hf₁⟩, hu₁⟩ => ?_
  have a0 : σ₁.var 0 = u := by rw [hf₁.var 0 (by simp [readArr, Stmt.Assigns])]; simp
  have a1 : σ₁.var 1 = u * u := by rw [hf₁.var 1 (by simp [readArr, Stmt.Assigns])]; simp
  have a2 : σ₁.var 2 = 1 := by rw [hf₁.var 2 (by simp [readArr, Stmt.Assigns])]; simp
  have aL : σ₁.live = [0] := by rw [hf₁.live]; simp
  have aU : σ₁.used = u := by rw [hu₁]; simp [HState.used_alloc]
  have a9 : σ₁.arr 9 = [] := by rw [hf₁.arr 9 (by simp [readArr, Stmt.Writes])]; simp
  have aT := hf₁.tape (by simp [readArr, Stmt.Moves])
  have aO : σ₁.out = [] := by rw [hf₁.out (by simp [readArr, Stmt.Prints])]; simp
  wp_simp [a0, a1, aL, aU]
  refine ⟨by omega, ?_⟩
  refine (((readArr_wp (A := 1) (lv := 1) (L := u * u) (f := pcTab X) (rest := rest)
    le_rfl hpc (by omega) (by simp [a1]) (by simp [a2]) (by simp)
    (by simp [hin₁])).frame').used_frame fun B _ => by simp [readArr, Stmt.Pushes]).mono
    fun c₂ σ₂ ⟨⟨⟨hc₂, hA₂, hin₂⟩, hf₂⟩, hu₂⟩ => ?_
  have b0 : σ₂.var 0 = u := by rw [hf₂.var 0 (by simp [readArr, Stmt.Assigns])]; simp [a0]
  have b2 : σ₂.var 2 = 1 := by rw [hf₂.var 2 (by simp [readArr, Stmt.Assigns])]; simp [a2]
  have bL : σ₂.live = [1, 0] := by rw [hf₂.live]; simp [aL]
  have bU : σ₂.used = u + u * u := by
    rw [hu₂, HState.used_alloc _ (by simp [aL]), aU]
  have b9 : σ₂.arr 9 = [] := by rw [hf₂.arr 9 (by simp [readArr, Stmt.Writes])]; simp [a9]
  have bV : σ₂.arr 0 = tab u (vcN X) := by
    rw [hf₂.arr 0 (by simp [readArr, Stmt.Writes])]; simp [hA₁]
  have bT := hf₂.tape (by simp [readArr, Stmt.Moves])
  have bO : σ₂.out = [] := by rw [hf₂.out (by simp [readArr, Stmt.Prints])]; simp [aO]
  wp_simp [b0, bL, bU]
  refine ⟨by omega, ?_⟩
  refine (localCall_wp hW X hwW hw (t := 6) (uv := 0) (VC := 0) (PC := 1) (RES := 2) (a := 3)
    (by omega) (by omega) (by omega) (by omega)
    (by rw [HState.used_alloc _ (by simp [bL]), bU]; omega)
    (fun B h1 h2 => by
      simp only [HState.alloc_live, bL, List.mem_cons, List.not_mem_nil, or_false]
      omega)
    (by simp [b9]) (by simp [b0]) (by simp [bV]) (by simp [hA₂]) (by simp)
    (by rw [HState.alloc_tape, bT.1, HState.alloc_tape, aT.1]; rfl)
    (by rw [HState.alloc_head, bT.2, HState.alloc_head, aT.2]; rfl)).mono
    fun c₃ σ₃ ⟨hc₃, hres, hkp, _, _⟩ => ?_
  have d0 : σ₃.var 0 = u := by rw [hkp.var 0 (by omega)]; simp [b0]
  have d2 : σ₃.var 2 = 1 := by rw [hkp.var 2 (by omega)]; simp [b2]
  have dO : σ₃.out = [] := by rw [hkp.out]; simp [bO]
  refine (writeArr_wp (A := 2) (lv := 0) (L := u) (by omega) (by omega) d0 d2 hres).mono
    fun c₄ σ₄ ⟨hc₄, ho⟩ => ?_
  refine ⟨by omega, ?_⟩
  simp [ho, dO, permWords_eq_tab]

/-- **The local canonization on the word RAM.** With words of `wordSize κ n` bits for
`κ ≥ 18` and `κ ≥ 9 κW`, for every coloured structure `X` on `[u]` with `u ≤ n` whose colours
are words, on its input words followed by any words `y` and from every initial memory, the
compiled `localProg W` halts within `7 (localCost A j W u + 6 u² + 12 u + 15)` steps, and its
output is the canonical labelling `Relations.localCanon C X` for the canonizer
`C = hW.canonizerAt (wordSize κ n)`. -/
theorem localProg_run (hW : WiebkingSpec A j W κW F) {κ n u : ℕ} (hu : u ≤ n) (hκ : 18 ≤ κ)
    (hκW : 9 * κW ≤ κ) (X : Coloured u) (hvc : ∀ x, X.vc x < 2 ^ wordSize κ n)
    (hpc : ∀ x y, X.pc x y < 2 ^ wordSize κ n) (y : List ℕ) (g : Garbage (wordSize κ n)) :
    ∃ t s, HaltsIn (wordSize κ n) (compile (localProg W))
        (init _ (colouredWords X ++ y) g) t s ∧
      t ≤ 7 * (localCost A j W u + 6 * (u * u) + 12 * u + 15) ∧
      s.out = Input.permWords (localCanon (hW.canonizerAt (wordSize κ n)) X) := by
  obtain ⟨hwW, hw⟩ := localCall_wordSize (κW := κW) hu hκ hκW
  obtain ⟨c, σ', t, s, ⟨hc, hout⟩, ht, hle, hs⟩ := (localProg_wp hW X y hwW hw
    (fun x hx => by rw [vcN_of_lt X hx]; exact hvc _)
    (fun x hx => by rw [pcTab_of_lt X hx]; exact hpc _ _)).compile_run g
  exact ⟨t, s, ht, hle.trans (Nat.mul_le_mul_left _ hc), by rw [hs, hout]⟩

end GraphLinear.Routines.Local
