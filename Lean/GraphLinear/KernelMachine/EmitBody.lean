import GraphLinear.KernelMachine.EmitLoops

/-!
# The labelling of the kernel procedure: the program

The program `emitP` of the stage `emit` allocates the array of the labels `a + 1037` (`n` cells)
and runs `body`, which walks over the five pieces of the traversal of the kernel procedure in
order: the branch list (array `a + 1031`), the attached trees of the branch vertices without
their roots (the family of the traversals of the decorated trees, offsets `a + 1032`,
concatenation `a + 1033`), the paths (`paths`), the block of the pure cycles (`a + 1035`) and
the block of the free trees (`a + 1036`). `body_wp`: the labels of the concatenation of the five
pieces are written, in at most `20 |B| + 11 |P| + 13 I + 7 N + 15` operations for `|B|` branch
vertices, `|P|` paths with `I` internal vertices in all and `N` labelled vertices.
-/

namespace GraphLinear.KernelMachine.Emit

open Structured Routines

variable {w : ℕ}

/-- The five pieces of the traversal, one after the other. -/
def body (t a : ℕ) : Stmt :=
  .seq (seg t a (a + 1031) (t + 3540) (t + 1001)) <|
  .seq (trees t a (a + 1031) (t + 3540) (t + 1001) (t + 4)) <|
  .seq (paths t a) <|
  .seq (seg t a (a + 1035) (t + 3540) (t + 2900)) (seg t a (a + 1036) (t + 3540) (t + 3200))

/-- The traversal written by `body`, from the lists stored in the arrays. -/
def travOf (ls is : List (List ℕ)) (Bs Ps C D : List ℕ) : List ℕ :=
  Bs ++ (Bs.map fun u => (ls.getD u []).drop 1).flatten ++ pathTrees ls is Ps ++ C ++ D

theorem seg_wp_zero {t a F lim n W : ℕ} {L S : List ℕ} {σ : HState}
    (hF : F ≠ a + 1037) (hlim : ¬ (t + 3510 ≤ lim ∧ lim < t + 3515))
    (h1 : σ.var (t + 4) = 1) (h0 : σ.var (t + 3540) = 0) (hN : σ.var lim = S.length)
    (hS : σ.arr F = S) (hSn : ∀ v ∈ S, v < n)
    (hP : σ.arr (a + 1037) = tab n (labOf L)) (hpos : σ.var (t + 3510) = L.length)
    (hW : L.length + S.length ≤ W) (hw : W + 1 < 2 ^ w) :
    WP w (seg t a F (t + 3540) lim) (fun c τ => c ≤ 7 * S.length + 3 ∧
      τ.arr (a + 1037) = tab n (labOf (L ++ S)) ∧ τ.var (t + 3510) = L.length + S.length ∧
      (∀ x, ¬ (t + 3510 ≤ x ∧ x < t + 3515) → τ.var x = σ.var x) ∧
      ∀ B, B ≠ a + 1037 → τ.arr B = σ.arr B) σ :=
  seg_wp hF (by omega) hlim h1 hN (fun k _ => by rw [h0, hS, Nat.zero_add]) hSn hP hpos
    (by omega) hW hw

/-- **The five pieces.** -/
theorem body_wp {t a n A W : ℕ} {Bs Ps C D : List ℕ} {ls is : List (List ℕ)} {σ : HState}
    (h1 : σ.var (t + 4) = 1) (h0 : σ.var (t + 3540) = 0) (hpos : σ.var (t + 3510) = 0)
    (hNB : σ.var (t + 1001) = Bs.length) (hNP : σ.var (t + 3541) = Ps.length)
    (hNC : σ.var (t + 2900) = C.length) (hND : σ.var (t + 3200) = D.length)
    (hB : σ.arr (a + 1031) = Bs) (hPs : σ.arr (a + 1034) = Ps) (hC : σ.arr (a + 1035) = C)
    (hD : σ.arr (a + 1036) = D) (hBn : ∀ v ∈ Bs, v < n) (hCn : ∀ v ∈ C, v < n)
    (hDn : ∀ v ∈ D, v < n) (hPA : ∀ p ∈ Ps, p < A)
    (his : is.length = A) (hisn : ∀ l ∈ is, ∀ u ∈ l, u < n)
    (hO : σ.arr (a + 1008) = tab (A + 1) (offs is)) (hI : σ.arr (a + 1009) = is.flatten)
    (hls : ls.length = n) (hlsn : ∀ l ∈ ls, ∀ v ∈ l, v < n)
    (hT : σ.arr (a + 1032) = tab (n + 1) (offs ls)) (hE : σ.arr (a + 1033) = ls.flatten)
    (hP : σ.arr (a + 1037) = tab n fun _ => 0)
    (hW : Bs.length + Ps.length + A + is.flatten.length + ls.flatten.length + n + 1 +
      (travOf ls is Bs Ps C D).length ≤ W) (hw : W + 1 < 2 ^ w) :
    WP w (body t a) (fun c τ => c ≤ 20 * Bs.length + 11 * Ps.length +
        13 * (Ps.map fun p => is.getD p []).flatten.length +
        7 * (travOf ls is Bs Ps C D).length + 15 ∧
      τ.arr (a + 1037) = tab n (labOf (travOf ls is Bs Ps C D)) ∧
      (∀ x, ¬ (t + 3510 ≤ x ∧ x < t + 3540) → τ.var x = σ.var x) ∧
      ∀ B, B ≠ a + 1037 → τ.arr B = σ.arr B) σ := by
  have hlen : (travOf ls is Bs Ps C D).length =
      Bs.length + (Bs.map fun u => (ls.getD u []).drop 1).flatten.length +
        (pathTrees ls is Ps).length + C.length + D.length := by
    simp only [travOf, List.length_append]
  rw [hlen] at hW ⊢
  rw [body, wp_seq]
  refine (seg_wp_zero (L := []) (S := Bs) (n := n) (W := W) (by omega) (by omega) h1 h0 hNB hB
    hBn (by simpa [labOf_nil] using hP) (by simpa using hpos) (by simp; omega) hw).mono
    fun c₁ σ₁ ⟨hc₁, hA₁, hp₁, hV₁, hB₁⟩ => ?_
  rw [wp_seq]
  refine (trees_wp (L := Bs) (U := Bs) (ls := ls) (n := n) (W := W) (dv := 1) (by omega)
    (by omega) (by omega) (by omega) (by rw [hV₁ _ (by omega), h1])
    (by rw [hV₁ _ (by omega), hNB]) (by rw [hV₁ _ (by omega), h1])
    (fun k _ => by rw [hV₁ _ (by omega), h0, hB₁ _ (by omega), hB, Nat.zero_add]) hBn hls hlsn
    (by rw [hB₁ _ (by omega), hT]) (by rw [hB₁ _ (by omega), hE]) (by simpa using hA₁)
    (by simpa using hp₁) (by rw [hV₁ _ (by omega), h0]; omega) (by omega) (by omega)
    (by omega) hw).mono fun c₂ σ₂ ⟨hc₂, hA₂, hp₂, hV₂, hB₂⟩ => ?_
  have hV₂₁ : ∀ x, ¬ (t + 3510 ≤ x ∧ x < t + 3540) → σ₂.var x = σ.var x := fun x hx =>
    (hV₂ x (by omega)).trans (hV₁ x (by omega))
  have hB₂₁ : ∀ B, B ≠ a + 1037 → σ₂.arr B = σ.arr B := fun B hB' =>
    (hB₂ B hB').trans (hB₁ B hB')
  rw [wp_seq]
  refine (paths_wp (L := Bs ++ (Bs.map fun u => (ls.getD u []).drop 1).flatten) (Ps := Ps)
    (ls := ls) (is := is) (n := n) (A := A) (W := W)
    (by rw [hV₂₁ _ (by omega), h1]) (by rw [hV₂₁ _ (by omega), hNP])
    (by rw [hV₂₁ _ (by omega), h0]) (by rw [hB₂₁ _ (by omega), hPs]) hPA his hisn
    (by rw [hB₂₁ _ (by omega), hO]) (by rw [hB₂₁ _ (by omega), hI]) hls hlsn
    (by rw [hB₂₁ _ (by omega), hT]) (by rw [hB₂₁ _ (by omega), hE]) hA₂
    (by rw [hp₂, List.length_append]) (by omega) (by rw [List.length_append]; omega) hw).mono
    fun c₃ σ₃ ⟨hc₃, hA₃, hp₃, hV₃, hB₃⟩ => ?_
  have hV₃₁ : ∀ x, ¬ (t + 3510 ≤ x ∧ x < t + 3540) → σ₃.var x = σ.var x := fun x hx =>
    (hV₃ x hx).trans (hV₂₁ x hx)
  have hB₃₁ : ∀ B, B ≠ a + 1037 → σ₃.arr B = σ.arr B := fun B hB' =>
    (hB₃ B hB').trans (hB₂₁ B hB')
  rw [wp_seq]
  refine (seg_wp_zero (L := Bs ++ (Bs.map fun u => (ls.getD u []).drop 1).flatten ++
    pathTrees ls is Ps) (S := C) (n := n) (W := W) (by omega) (by omega)
    (by rw [hV₃₁ _ (by omega), h1]) (by rw [hV₃₁ _ (by omega), h0])
    (by rw [hV₃₁ _ (by omega), hNC]) (by rw [hB₃₁ _ (by omega), hC]) hCn hA₃
    (by rw [hp₃]; simp only [List.length_append]) (by simp only [List.length_append]; omega)
    hw).mono
    fun c₄ σ₄ ⟨hc₄, hA₄, hp₄, hV₄, hB₄⟩ => ?_
  have hV₄₁ : ∀ x, ¬ (t + 3510 ≤ x ∧ x < t + 3540) → σ₄.var x = σ.var x := fun x hx =>
    (hV₄ x (by omega)).trans (hV₃₁ x hx)
  have hB₄₁ : ∀ B, B ≠ a + 1037 → σ₄.arr B = σ.arr B := fun B hB' =>
    (hB₄ B hB').trans (hB₃₁ B hB')
  refine (seg_wp_zero (L := Bs ++ (Bs.map fun u => (ls.getD u []).drop 1).flatten ++
    pathTrees ls is Ps ++ C) (S := D) (n := n) (W := W) (by omega)
    (by omega) (by rw [hV₄₁ _ (by omega), h1]) (by rw [hV₄₁ _ (by omega), h0])
    (by rw [hV₄₁ _ (by omega), hND]) (by rw [hB₄₁ _ (by omega), hD]) hDn hA₄
    (by rw [hp₄]; simp only [List.length_append])
    (by simp only [List.length_append]; omega) hw).mono
    fun c₅ σ₅ ⟨hc₅, hA₅, hp₅, hV₅, hB₅⟩ => ⟨?_, ?_, fun x hx => ?_, fun B hB' => ?_⟩
  · omega
  · rw [hA₅]
    rfl
  · exact (hV₅ x (by omega)).trans (hV₄₁ x hx)
  · exact (hB₅ B hB').trans (hB₄₁ B hB')

end GraphLinear.KernelMachine.Emit
