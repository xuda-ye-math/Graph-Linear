import GraphLinear.NamingMachine.Frames
import GraphLinear.NamingMachine.SendFacts

/-!
# The end of the send on the word RAM: ranks, sort and new cells

The last three steps of `Procs.send`, inside the scope of the ranks `d + 38`: the shortlex ranks
of the family of the words (`listRankBody`), the stable sort of the receivers by their rank
(`sortIdxProg`) and the new cells (`writeCells`). `tail_wp`: from a family `fam` of `nr` words
with `np` entries below `M` and the receivers `RV`, the new cells `CellsOut` result, in at most
`161 (nr + np + M + 1) + 60 nr + 38` operations. The frames of the library routines as frames
of the naming: `frm_keeps`, `frm_sortIdx`.
-/

namespace GraphLinear.NamingMachine.SendTail

open Finset Input Structured Structured.Incidence Routines GraphLinear.NamingMachine

/-- The new cells on the machine, from the receivers `RV` and the ranks `RES` of their words:
the classes of equal rank in increasing order of the rank, their number in `v + 25`, their
concatenation in `QV`, their offsets in `QO`; `seen` is zero. -/
def CellsOut (v d n : ℕ) (RV RES : List ℕ) (τ : HState) : Prop :=
  (∃ cl : List (List ℕ), cl = ((List.range RV.length).map fun k =>
      RV.filter fun y => RES.getD (RV.idxOf y) 0 = k).filter (· ≠ []) ∧
    τ.var (v + 25) = cl.length ∧ (τ.arr (d + 25)).take RV.length = cl.flatten ∧
    (τ.arr (d + 26)).take (cl.length + 1) = tab (cl.length + 1) (offs cl)) ∧
  τ.arr (d + 24) = List.replicate n 0

theorem CellsOut.free {v d n A : ℕ} {RV RES : List ℕ} {τ : HState}
    (h : CellsOut v d n RV RES τ) (hA : d + 24 ≠ A ∧ d + 25 ≠ A ∧ d + 26 ≠ A) :
    CellsOut v d n RV RES (τ.free A) := by
  obtain ⟨⟨cl, hcl, h25, hqv, hqo⟩, h24⟩ := h
  exact ⟨⟨cl, hcl, by simpa using h25, by simpa [hA.2.1] using hqv,
    by simpa [hA.2.2] using hqo⟩, by simpa [hA.1] using h24⟩

/-- A `Keeps` relation with the same live arrays and the lengths of the changed arrays kept is a
frame of the naming. -/
theorem frm_keeps {V A : ℕ → Prop} {σ τ : HState} (hk : Keeps V A σ τ) (hl : τ.live = σ.live)
    (hlen : ∀ B, A B → (τ.arr B).length = (σ.arr B).length) : Frm V A σ τ := by
  have hlen' : ∀ B, (τ.arr B).length = (σ.arr B).length := fun B => by
    by_cases hB : A B
    · exact hlen B hB
    · rw [hk.arr B hB]
  refine ⟨⟨hk.var, hk.arr, hl, ?_, hk.out, hk.tape, hk.head⟩, hk.inp, hlen'⟩
  show usedOf τ.arr τ.live = usedOf σ.arr σ.live + 0
  rw [hl, Nat.add_zero]
  exact usedOf_congr fun B _ => hlen' B

/-- The frame of `sortIdxProg` around a continuation with a frame of the naming: the scratch
variables and the three arrays of the sort are added, and the arrays are freed. -/
theorem frm_sortIdx {t IN C OUT K N : ℕ} {key : ℕ → ℕ} {V As : ℕ → Prop} {σ τ τ' : HState}
    (hs : IdxSorted t IN C OUT K N key σ τ) (hf : Frm V As τ τ')
    (h0 : σ.arr IN = [] ∧ σ.arr C = [] ∧ σ.arr OUT = []) :
    Frm (fun x => V x ∨ Scratch t x) (fun B => As B ∨ B = IN ∨ B = C ∨ B = OUT) σ
      (((τ'.free C).free OUT).free IN) := by
  set ρ := ((τ'.free C).free OUT).free IN with hρ
  have hlive : ρ.live = σ.live := by
    simp only [hρ, HState.free_live, hf.ext.live, List.nil_append, hs.live, List.tail_cons]
  have harr : ∀ B, B ≠ IN → B ≠ C → B ≠ OUT → ρ.arr B = τ'.arr B := fun B h1 h2 h3 => by
    simp [hρ, h1, h2, h3]
  have hkeep : ∀ B, B ≠ IN → B ≠ C → B ≠ OUT → τ.arr B = σ.arr B := fun B h1 h2 h3 =>
    hs.keeps.arr B (by rintro (h | h | h) <;> contradiction)
  have hlen : ∀ B, (ρ.arr B).length = (σ.arr B).length := by
    intro B
    by_cases h1 : B = IN
    · subst h1; simp [hρ, h0.1]
    by_cases h2 : B = C
    · subst h2; simp [hρ, h0.2.1]
    by_cases h3 : B = OUT
    · subst h3; simp [hρ, h0.2.2]
    rw [harr B h1 h2 h3, hf.len, hkeep B h1 h2 h3]
  refine ⟨⟨fun x hx => ?_, fun B hB => ?_, hlive, ?_, ?_, ?_, ?_⟩, ?_, hlen⟩
  · simp only [hρ, HState.free_var]
    rw [hf.ext.var x fun h => hx (Or.inl h), hs.keeps.var x fun h => hx (Or.inr h)]
  · have h1 : B ≠ IN := fun h => hB (Or.inr (Or.inl h))
    have h2 : B ≠ C := fun h => hB (Or.inr (Or.inr (Or.inl h)))
    have h3 : B ≠ OUT := fun h => hB (Or.inr (Or.inr (Or.inr h)))
    rw [harr B h1 h2 h3, hf.ext.arr B fun h => hB (Or.inl h), hkeep B h1 h2 h3]
  · show usedOf ρ.arr ρ.live = usedOf σ.arr σ.live + 0
    rw [hlive, Nat.add_zero]
    exact usedOf_congr fun B _ => hlen B
  · simp only [hρ, HState.free_out]; rw [hf.ext.out, hs.keeps.out]
  · simp only [hρ, HState.free_tape]; rw [hf.ext.tape, hs.keeps.tape]
  · simp only [hρ, HState.free_head]; rw [hf.ext.head, hs.keeps.head]
  · simp only [hρ, HState.free_inp]; rw [hf.inp, hs.keeps.inp]

variable {w : ℕ}

/-- The variables written by the end of the send. -/
def TailVar (v x : ℕ) : Prop :=
  x = v + 25 ∨ v + 46 ≤ x ∧ x < v + 60 ∨ v + 120 ≤ x ∧ x ≤ v + 145

/-- The arrays written by the end of the send. -/
def TailArr (d B : ℕ) : Prop :=
  d + 24 ≤ B ∧ B ≤ d + 26 ∨ d + 38 ≤ B ∧ B ≤ d + 41 ∨ d + 80 ≤ B ∧ B ≤ d + 99

/-- The code of the end of the send. -/
def tailCode (P : Procs) (t v d : ℕ) : Stmt :=
  .seq (listRankBody (v + 120) (v + 41) (v + 42) (v + 37) (d + 37) (d + 36) (d + 80) (d + 38)) <|
    sortIdxProg (v + 140) (v + 41) (v + 41) (d + 38) (d + 39) (d + 40) (d + 41) <|
    P.writeCells t v d

/-- **The end of the send**: the shortlex ranks of the family `fam` of the words into `d + 38`,
the receivers `RV` sorted by their rank, and the new cells. -/
theorem tail_wp {P : Procs} (hW : WriteCellsSpec P.writeCells) {t v d n nr np M : ℕ}
    {fam : List (List ℕ)} {RV : List ℕ} {ρ : HState}
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (hone : ρ.var (t + 4) = 1)
    (h41 : ρ.var (v + 41) = nr) (h42 : ρ.var (v + 42) = np) (h37 : ρ.var (v + 37) = M)
    (hfl : fam.length = nr) (hff : fam.flatten.length = np) (hM : ∀ l ∈ fam, ∀ x ∈ l, x < M)
    (hOFF : ρ.arr (d + 37) = tab (nr + 1) (offs fam)) (hE : ρ.arr (d + 36) = fam.flatten)
    (hRES : (ρ.arr (d + 38)).length = nr)
    (hlive : ∀ i, 39 ≤ i → i < 100 → d + i ∉ ρ.live)
    (hdead : ∀ i, 39 ≤ i → i < 100 → ρ.arr (d + i) = [])
    (hcap : ρ.used + 16 * (nr + np + M + 1) + 3 * nr < 2 ^ w)
    (hRV : RV.length = nr) (hRVn : ∀ y ∈ RV, y < n) (hRVd : RV.Nodup)
    (h32 : (ρ.arr (d + 32)).take nr = RV) (h25 : nr ≤ (ρ.arr (d + 25)).length)
    (h26 : nr + 1 ≤ (ρ.arr (d + 26)).length) (h24 : (ρ.arr (d + 24)).length = n)
    (hseen : ∀ y < n, y ∉ RV → (ρ.arr (d + 24))[y]? = some 0) :
    WP w (tailCode P t v d) (fun c τ =>
      c ≤ 161 * (nr + np + M + 1) + 60 * nr + 38 ∧
      CellsOut v d n RV (tab nr (lsRank fam)) τ ∧ Frm (TailVar v) (TailArr d) ρ τ) ρ := by
  set RES := tab nr (lsRank fam) with hRESd
  rw [tailCode, wp_seq]
  refine ((listRankBody_wp (t := v + 120) (nv := v + 41) (lv := v + 42) (mv := v + 37)
    (OFF := d + 37) (E := d + 36) (a := d + 80) (RES := d + 38) (M := M) (ls := fam) hM
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (σ := ρ)
    (fun B h1 h2 => by
      have := hlive (B - d) (by omega) (by omega)
      rwa [show d + (B - d) = B by omega] at this)
    (by rw [hfl, hff]; omega) (by rw [h41, hfl]) (by rw [h42, hff]) h37
    (by rw [hOFF, hfl]) hE (by rw [hRES, hfl])).dead_nil).mono
    fun c₁ ρ₁ ⟨⟨hc₁, hRES₁, hK₁, hl₁, hu₁⟩, hdn₁⟩ => ?_
  rw [hfl, hff] at hc₁
  rw [hfl] at hRES₁
  have hdn : ∀ B, d + 80 ≤ B → B ≤ d + 99 → ρ₁.arr B = [] := fun B h1 h2 => by
    have hl := hlive (B - d) (by omega) (by omega)
    have h0 := hdead (B - d) (by omega) (by omega)
    rw [show d + (B - d) = B by omega] at hl h0
    exact hdn₁ B hl h0
  have hF₁ : Frm (fun x => v + 120 ≤ x ∧ x ≤ v + 120 + 19)
      (fun B => B = d + 38 ∨ d + 80 ≤ B ∧ B ≤ d + 80 + 19) ρ ρ₁ :=
    frm_keeps hK₁ hl₁ fun B hB => by
      rcases hB with rfl | hB
      · rw [hRES₁, hRES, length_tab]
      · have h0 := hdead (B - d) (by omega) (by omega)
        rw [show d + (B - d) = B by omega] at h0
        rw [hdn B (by omega) (by omega), h0]
  have hv₁ : ∀ x, x < v + 120 ∨ v + 139 < x → ρ₁.var x = ρ.var x := fun x hx =>
    hF₁.ext.var x (by omega)
  have ha₁ : ∀ B, B ≠ d + 38 → (B < d + 80 ∨ d + 99 < B) → ρ₁.arr B = ρ.arr B :=
    fun B h1 h2 => hF₁.ext.arr B (by omega)
  have hkey : ∀ i < nr, i < nr ∧ RES.getD i 0 < nr := fun i hi => by
    refine ⟨hi, ?_⟩
    rw [hRESd, List.getD_eq_getElem?_getD, getD_tab _ hi]
    have := rankBy_lt_length (key := fun j => Lists.shortlexKey (fam.getD j []))
      (List.mem_range.2 (show i < fam.length by omega))
    rw [List.length_range] at this
    exact lt_of_lt_of_eq this hfl
  have hRESt : ρ₁.arr (d + 38) = tab nr fun k => RES.getD k 0 := by
    rw [hRES₁]
    exact tab_congr fun i hi => by rw [hRESd, List.getD_eq_getElem?_getD, getD_tab _ hi]
  have hl39 : ∀ i, 39 ≤ i → i ≤ 41 → d + i ∉ ρ₁.live := fun i h1 h2 => by
    rw [hl₁]; exact hlive i h1 (by omega)
  refine sortIdxProg_wp (t := v + 140) (nv := v + 41) (kv := v + 41) (KEY := d + 38)
    (IN := d + 39) (C := d + 40) (OUT := d + 41) (m := nr) (N := nr) (K := nr)
    (key := fun k => RES.getD k 0) (σ := ρ₁) hkey (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [hu₁]; omega) (hl39 39 le_rfl (by omega)) (hl39 41 (by omega) le_rfl)
    (hl39 40 (by omega) (by omega)) (by rw [hv₁ _ (by omega), h41])
    (by rw [hv₁ _ (by omega), h41]) hRESt fun τ hτ => ?_
  have hvτ : ∀ x, x < v + 120 ∨ v + 145 < x → τ.var x = ρ.var x := fun x hx => by
    rw [hτ.keeps.var x (by unfold Scratch; omega), hv₁ x (by omega)]
  have haτ : ∀ B, B ≠ d + 38 → B ≠ d + 39 → B ≠ d + 40 → B ≠ d + 41 →
      (B < d + 80 ∨ d + 99 < B) → τ.arr B = ρ.arr B := fun B h1 h2 h3 h4 h5 => by
    rw [hτ.keeps.arr B (by omega), ha₁ B h1 h5]
  refine (hW w t v d n nr RV RES τ (by rw [hvτ _ (by omega), h41])
    (by rw [hvτ _ (by omega), hone]) hsep (by omega) (fun k hk => (hkey k hk).2)
    (by rw [hRESd, length_tab]) hRV hRVn hRVd
    (by rw [hτ.keeps.arr _ (by omega), hRES₁]) (by rw [haτ _ (by omega) (by omega) (by omega)
      (by omega) (by omega), h32]) hτ.out hτ.ends
    (by rw [haτ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h25)
    (by rw [haτ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h26)
    (by rw [haτ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h24)
    (fun y hy hyR => by
      rw [haτ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hseen y hy hyR)).mono fun c₂ τ' ⟨hc₂, hcl, h24', hF₂⟩ => ?_
  have hc : c₁ + (c₂ + (23 * nr + 7 * nr + 18)) ≤ 161 * (nr + np + M + 1) + 60 * nr + 38 := by
    omega
  refine ⟨hc, ?_, ?_⟩
  · have h : CellsOut v d n RV RES τ' := ⟨by rw [hRV]; exact hcl, h24'⟩
    exact ((h.free ⟨by omega, by omega, by omega⟩).free ⟨by omega, by omega, by omega⟩).free
      ⟨by omega, by omega, by omega⟩
  · have hF₃ := frm_sortIdx hτ hF₂
      ⟨hdn₁ _ (hlive 39 le_rfl (by omega)) (hdead 39 le_rfl (by omega)),
        hdn₁ _ (hlive 40 (by omega) (by omega)) (hdead 40 (by omega) (by omega)),
        hdn₁ _ (hlive 41 (by omega) (by omega)) (hdead 41 (by omega) (by omega))⟩
    refine (hF₁.trans hF₃).mono (fun x hx => ?_) (fun B hB => ?_)
    · simp only [TailVar, Scratch] at hx ⊢; omega
    · simp only [TailArr] at hB ⊢; omega

end GraphLinear.NamingMachine.SendTail
