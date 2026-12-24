import GraphLinear.Dense.RefinePasses
import GraphLinear.Routines.SortWithin

/-!
# Refinement by a marked set: grouping the incidences by target

From the targets (array `e`) and the colours (array `e + 1`) of the `D` incidences of the marked
vertices, `groupStage t v e` sorts the indices of the incidences stably by colour and then by
target (`Routines.radix2Prog`, arrays `e + 2, …, e + 6`), reads the colours in this order into
the array `e + 7` (`Routines.gatherPass`) and writes the offsets of the groups into the array
`e + 8` (`offPass`, from the ends of the counting sort by target). The two arrays hold the
family `fam` of the sorted lists of colours of every target, as the shortlex ranking routine
reads it (`groupStage_wp`), in at most `47 D + 20 n + 38` operations.
-/

namespace GraphLinear.Dense.RefineStage

open Machine Structured Routines

variable {w : ℕ}

/-! ### The offsets -/

/-- `OFF[i + 1] := C[i]` for `i < n` (variables `v + 65, …, v + 68`). -/
def offPass (t v C OFF : ℕ) : Stmt :=
  forLoop (v + 65) t (v + 66) (t + 4) (.seq (.load (v + 67) C (v + 65)) <|
    .seq (.alu .add (v + 68) (v + 65) (t + 4)) (.store OFF (v + 68) (v + 67)))

theorem offPass_core {t v C OFF n : ℕ} {g : ℕ → ℕ} {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (hC : σ.arr C = tab n g)
    (hO : σ.arr OFF = tab (n + 1) fun _ => 0) (hCO : C ≠ OFF) (hw : n + 1 < 2 ^ w) :
    WP w (offPass t v C OFF) (fun k τ => k ≤ 6 * n + 3 ∧
      τ.arr OFF = tab (n + 1) fun i => if i = 0 then 0 else g (i - 1)) σ := by
  have htv : ∀ i, i < 200 → (t = v + i ↔ False) := fun i hi => t_ne ht hi
  refine forLoop_wp_const n (fun k ρ => ρ.arr C = tab n g ∧
      ρ.arr OFF = tab (n + 1) fun i => if 0 < i ∧ i ≤ k then g (i - 1) else 0) 3
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega) (by simp [Stmt.Assigns]; omega)
    hn h1 hw (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨hC, by rw [hO]; exact tab_congr fun i _ => by simp; omega⟩
    (fun k ρ hk ⟨hC', hO'⟩ hi _ ho => ?_) (fun c ρ hc ⟨_, hO'⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · wp_simp [hi, ho, hC', hO', getD_tab _ hk, hCO, Ne.symm hCO, length_tab, set_tab, htv,
      Nat.reduceLT]
    refine ⟨by simpa using hk, by omega, by omega, by omega, ?_⟩
    refine tab_congr fun i _ => ?_
    rw [Function.update_apply]
    by_cases h : i = k + 1
    · subst h; simp
    · simp only [h, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · rw [hO']
    refine tab_congr fun i hi => ?_
    by_cases h : i = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      split_ifs <;> first | rfl | omega

/-- The pass `offPass` with its frame: it changes only the variables `v + 65, …, v + 68` and the
array `OFF`. -/
theorem offPass_wp {t v C OFF n : ℕ} {g : ℕ → ℕ} {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (hC : σ.arr C = tab n g)
    (hO : σ.arr OFF = tab (n + 1) fun _ => 0) (hCO : C ≠ OFF) (hw : n + 1 < 2 ^ w) :
    WP w (offPass t v C OFF) (fun k τ => k ≤ 6 * n + 3 ∧
      (τ.arr OFF = tab (n + 1) fun i => if i = 0 then 0 else g (i - 1)) ∧
      Keeps (win v 65 69) (· = OFF) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ :=
  (((offPass_core ht hn h1 hC hO hCO hw).frame').used_frame
    fun B _ => by simp [offPass, forLoop, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hO'⟩, hf⟩, hu⟩ => ⟨hc, hO', hf.keeps (fun x h => by
        simp only [offPass, forLoop, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by simpa [offPass, forLoop, Stmt.Writes] using h)
      (by simp [offPass, forLoop, Stmt.Reads]) (by simp [offPass, forLoop, Stmt.Prints])
      (by simp [offPass, forLoop, Stmt.Moves]), hf.live, hu⟩

/-! ### Grouping the incidences -/

/-- Sort the incidences by colour and then by target, read their colours in this order into
`e + 7` and the offsets of the groups into `e + 8`. -/
def groupStage (t v e : ℕ) : Stmt :=
  radix2Prog (v + 36) (v + 20) t t e (e + 1) (e + 2) (e + 3) (e + 4) (e + 5) (e + 6)
    (.seq (gatherPass (v + 60) (v + 20) (e + 1) (e + 6) (e + 7)) (offPass t v (e + 5) (e + 8)))

theorem length_srt {P : List (ℕ × ℕ)} {n : ℕ} (hP : ∀ i < P.length, tgt P i < n ∧ clr P i < n) :
    (srt P n).length = P.length := by
  rw [srt, length_csort fun x hx => ?_, length_sortIdx fun i hi => (hP i hi).2]
  exact (hP x (List.mem_range.1 ((sortIdx_perm fun i hi => (hP i hi).2).mem_iff.1 hx))).1

theorem lt_of_mem_srt {P : List (ℕ × ℕ)} {n x : ℕ} (hx : x ∈ srt P n) : x < P.length := by
  rw [srt, mem_csort, sortIdx, mem_csort, List.mem_range] at hx
  exact hx.1.1

/-- **Grouping the incidences**: the arrays `e + 7` and `e + 8` receive the concatenation and
the offsets of the family `fam` of the sorted colours of every target, in at most
`47 D + 20 n + 38` operations; only the variables `v + 36, …, v + 68` and the arrays
`e + 2, …, e + 8` change. -/
theorem groupStage_wp {t v e n : ℕ} {P : List (ℕ × ℕ)} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hD : σ.var (v + 20) = P.length) (hP : ∀ i < P.length, tgt P i < n ∧ clr P i < n)
    (hT : σ.arr e = tab P.length (tgt P)) (hC : σ.arr (e + 1) = tab P.length (clr P))
    (hE : (σ.arr (e + 7)).length = P.length) (hO : σ.arr (e + 8) = tab (n + 1) fun _ => 0)
    (hl : ∀ i, 2 ≤ i → i ≤ 6 → e + i ∉ σ.live)
    (hcap : σ.used + 3 * P.length + 2 * n + 1 < 2 ^ w) :
    WP w (groupStage t v e) (fun k τ => k ≤ 47 * P.length + 20 * n + 38 ∧
      τ.arr (e + 7) = (fam P n).flatten ∧ τ.arr (e + 8) = tab (n + 1) (offs (fam P n)) ∧
      Keeps (win v 36 69) (fun B => e + 2 ≤ B ∧ B ≤ e + 8) σ τ ∧ τ.live = σ.live ∧
      τ.used = σ.used) σ := by
  set D := P.length with hDdef
  have hlen := length_srt hP
  refine radix2Prog_wp (m := D) (N := D) (K₁ := n) (K₂ := n) (k₁ := tgt P) (k₂ := clr P)
    (fun i hi => ⟨hi, (hP i hi).1, (hP i hi).2⟩) (by omega) (by omega) (by omega) (by omega)
    (by simp) (by simp) (by simp) (by omega)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro A (rfl | rfl | rfl | rfl | rfl)
      exacts [hl 2 le_rfl (by omega), hl 3 (by omega) (by omega), hl 4 (by omega) (by omega),
        hl 5 (by omega) (by omega), hl 6 (by omega) le_rfl])
    hD hn hn hT hC fun τ hτ => ?_
  have vτ : ∀ x, x < v + 36 ∨ v + 41 < x → τ.var x = σ.var x := fun x hx =>
    hτ.keeps.var x (by unfold Scratch; omega)
  have aτ : ∀ B, B < e + 2 ∨ e + 6 < B → τ.arr B = σ.arr B := fun B hB =>
    hτ.keeps.arr B (by omega)
  rw [wp_seq]
  refine (gatherPass_wp (t := v + 60) (lv := v + 20) (E := e + 1) (SRT := e + 6) (OUTE := e + 7)
    (L := D) (srt := srt P n) (v := clr P) hlen (fun x hx => lt_of_mem_srt hx) (by omega)
    (by omega) (by omega) (by omega) (by rw [vτ _ (by omega), hD]) hτ.out₂
    (by rw [aτ _ (by omega), hC]) (by rw [aτ _ (by omega), hE])).mono
    fun c₁ τ₁ ⟨hc₁, hE₁, K₁, hL₁, hU₁⟩ => ?_
  refine (offPass_wp (C := e + 5) (OFF := e + 8) (n := n) (g := fun c =>
      Incidence.off (keyed (tgt P) (sortIdx (clr P) n D)) (c + 1)) ht
    (by rw [K₁.var _ (by omega), vτ _ (by omega), hn])
    (by rw [K₁.var _ (by omega), vτ _ (by omega), h1])
    (by rw [K₁.arr _ (by omega)]; exact hτ.ends₂)
    (by rw [K₁.arr _ (by omega), aτ _ (by omega), hO]) (by omega) (by omega)).mono
    fun c₂ τ₂ ⟨hc₂, hO₂, K₂, hL₂, hU₂⟩ => ?_
  set ρ := ((((τ₂.free (e + 5)).free (e + 6)).free (e + 3)).free (e + 4)).free (e + 2) with hρ
  have K : Keeps (win v 36 69) (fun B => e + 2 ≤ B ∧ B ≤ e + 8) σ ρ :=
    (((((((hτ.keeps.mono (fun x h => by unfold Scratch at h; simp only [win]; omega)
      fun B h => by omega).trans
      (K₁.mono (fun x h => by simp only [win]; omega) fun B h => by omega)).trans
      (K₂.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by omega)).free
      (by omega)).free (by omega)).free (by omega)).free (by omega)).free (by omega)
  have hLρ : ρ.live = σ.live := by simp [hρ, hL₂, hL₁, hτ.live]
  have hfr : ∀ B, e + 6 < B → ρ.arr B = τ₂.arr B := fun B hB => by
    simp only [hρ, HState.free_arr]
    split_ifs <;> first | omega | rfl
  have hE₂ : ρ.arr (e + 7) = (fam P n).flatten := by
    rw [hfr _ (by omega), K₂.arr _ (by omega), hE₁, map_clr_srt]
  have hO₂' : ρ.arr (e + 8) = tab (n + 1) (offs (fam P n)) := by
    rw [hfr _ (by omega), hO₂]
    refine tab_congr fun i hi => ?_
    rw [← off_keyed_eq_offs P (by omega)]
    by_cases h : i = 0
    · simp [h, Incidence.off]
    · simp only [h, ↓reduceIte]
      congr 1; omega
  refine ⟨by omega, hE₂, hO₂', K, hLρ, ?_⟩
  simp only [HState.used, hLρ]
  refine usedOf_congr fun B hB => ?_
  by_cases h7 : B = e + 7
  · subst h7; rw [hE₂, hE, ← map_clr_srt, List.length_map, hlen]
  by_cases h8 : B = e + 8
  · subst h8; rw [hO₂', hO, length_tab, length_tab]
  have hB' : B < e + 2 ∨ e + 8 < B := by
    by_contra h
    exact hl (B - e) (by omega) (by omega) (by rwa [show e + (B - e) = B by omega])
  rw [K.arr B (by omega)]

end GraphLinear.Dense.RefineStage
