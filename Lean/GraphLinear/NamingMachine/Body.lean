import GraphLinear.NamingMachine.Side
import GraphLinear.NamingMachine.Compare
import GraphLinear.Residual.RestCard

/-!
# The stages of the naming on the word RAM

anchors def::sides (Algorithm name): the sides pass with the outer test, the side `0`, the
side `1` if the first one returns names, the compared data on success, and the comparison
(`namingBody_wp`, from the contracts, `side_wp` and `compare_wp`).
-/

namespace GraphLinear.NamingMachine

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open Naming (sideOf sideSet sideNames sides sidesData sidesWork sideWork batchesWork sendWork
  sent schedule prefixCells etaInv r₀ h₀ ParamOK stepCost roundCost large_N
  batches_eq_of_large sum_roundCost_le length_last_le sidesData_isSome)

open scoped Classical

variable {n : ℕ}

variable (P : Procs)

/-- **The stages of the naming** (proved from the contracts of the sides pass, `side_wp`, the
record pass and `compare_wp`), on the allocated arrays `VS, …, seen`. -/
theorem namingBody_wp (hC : Contracts P) (hSend : SendSpec P.send)
    {w t a v d vref dref n : ℕ} {X : Graph n}
    {es : List (Fin n × Fin n)} {R : Option (ℕ × ℕ)} {σ : HState}
    (hes : IsEdgeList X es) (hW : Dense.Words w n)
    (hrows : HasRows t a n (Incidence.vals es) σ) (hsep : Dense.Sep t a v d)
    (hlen : (σ.arr d).length = n) (hlen3 : (σ.arr (d + 3)).length = n)
    (hlen4 : (σ.arr (d + 4)).length = n) (hlog : (σ.arr (d + 7)).length = b n + 1)
    (hglob : ∀ j, 20 ≤ j → j ≤ 24 → σ.arr (d + j) = List.replicate n 0)
    (hdead : ∀ j, 25 ≤ j → j < 100 → d + j ∉ σ.live ∧ σ.arr (d + j) = [])
    (hcap : σ.used + (5 * n + 2) + 100 * (n + es.length + 1) < 2 ^ w)
    (hM : RefMode v d vref dref X R σ) :
    WP w (P.namingBody t a v d vref dref) (fun c τ => c ≤ 4900 * (sidesWork X + 1) ∧
      NOut v d X R τ ∧ Frm (fun x => v + 4 ≤ x ∧ x < v + 200) (fun B => d ≤ B ∧ B < d + 100) σ τ)
      σ := by
  have hs1 := hsep.1
  have hs2 := hsep.2
  have hm := hes.length_eq
  have hdeg := Refine.sum_deg_eq X
  have hc01 := Naming.card_sideSet_add X
  rw [Procs.namingBody, wp_seq]
  refine (hC.sidesPass w t a v d n X es σ hes hrows hsep hW hlen hlen4
    (by rw [hglob 20 le_rfl (by norm_num)]; simp) (fun j h1 h2 => hdead j (by omega) h2)
    (by omega)).mono fun c₁ σ₁ ⟨hc₁, hside, hvs, hv0, hv6, hmarks, hfl₁, hf₁⟩ => ?_
  have hI₁ : Ins w t a v d n X es (5 * n + 2) σ₁ :=
    { rows := hrows.ext hf₁.ext (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      sep := hsep
      words := hW
      edges := hes
      side := hside
      vs := hvs
      v0 := hv0
      lenN := fun j h1 h2 => by rw [hf₁.len, hglob j (by omega) h2]; simp
      lenNames := by rw [hf₁.len]; exact hlen3
      lenMarks := by rw [hf₁.len]; exact hlen4
      lenLog := by rw [hf₁.len]; exact hlog
      scratch := fun j h1 h2 => by rw [hf₁.ext.live]; exact (hdead j (by omega) h2).1
      dead := fun j h1 h2 => List.eq_nil_of_length_eq_zero (by
        rw [hf₁.len, (hdead j (by omega) h2).2]; rfl)
      cap := by rw [hf₁.ext.used]; exact hcap }
  have hcl₁ : Clean d n σ₁ := fun j h1 h2 => by
    rw [hf₁.ext.arr _ (by omega)]; exact hglob j (by omega) h2
  have hK₁ : NamesAt v d ([] : List (Fin n)) σ₁ := ⟨by simpa using hv6, by simp, by
    rw [hmarks]; apply List.ext_getElem <;> simp⟩
  have hd₁ : ∀ j, 25 ≤ j → j ≤ 28 → d + j ∉ σ₁.live ∧ σ₁.arr (d + j) = [] := fun j h1 h2 =>
    ⟨by rw [hf₁.ext.live]; exact (hdead j h1 (by omega)).1,
      List.eq_nil_of_length_eq_zero (by rw [hf₁.len, (hdead j h1 (by omega)).2]; rfl)⟩
  have hM₁ := hM.of_frm hf₁ (fun x hx => by omega) (fun B hB => by omega)
  have hw2 : 2 < 2 ^ w := by have := hW.1; omega
  have hsw0 : n + ∑ x, deg X x ≤ sidesWork X := Nat.le_add_right _ _
  -- the comparison ends every branch
  have fin : ∀ (c : ℕ) (ρ : HState),
      Frm (fun x => v + 4 ≤ x ∧ x < v + 200) (fun B => d ≤ B ∧ B < d + 100) σ ρ →
      ρ.var (v + 4) = (if (sides X).isSome then 1 else 0) →
      (∀ I, sides X = some I → Dense.Named v d I ρ) → DataAt d X ρ →
      WP w (compare v d vref dref) (fun c' τ => c + c' ≤ c + 12 ∧ NOut v d X R τ ∧
        Frm (fun x => v + 4 ≤ x ∧ x < v + 200) (fun B => d ≤ B ∧ B < d + 100) σ τ) ρ := by
    intro c ρ hF hfl hnam hdat
    refine (compare_wp hw2 (hM.of_frm hF (fun x hx => by omega) (fun B hB => by omega))
      (by rw [hfl, sidesData_isSome]) hdat).mono fun c' τ ⟨hc', hok, hf'⟩ => ?_
    refine ⟨by omega, ⟨?_, fun I hI => Named.of_frm (hnam I hI) hf' (by omega) (by simp),
      fun p hp => ?_, hok⟩, (hF.trans hf').mono (fun x hx => by omega)
        (fun B hB => by simp at hB; omega)⟩
    · rw [hf'.ext.var _ (by omega)]; exact hfl
    · rw [hf'.ext.arr _ (by simp)]; exact hdat p hp
  have hF₁ : Frm (fun x => v + 4 ≤ x ∧ x < v + 200) (fun B => d ≤ B ∧ B < d + 100) σ σ₁ :=
    hf₁.mono (fun x hx => by omega) (fun B hB => by omega)
  rw [wp_seq]
  by_cases hO : Naming.OuterOK X
  · have h1 : σ₁.var (v + 4) = 1 := by rw [hfl₁]; simp [hO]
    refine wp_ite_of_ne (by rw [h1]; exact one_ne_zero) ?_
    have hc0 := Naming.sideSet_subset_card X 0
    rw [wp_seq]
    refine (side_wp P hC hSend (i := 0) (by norm_num) hI₁ le_rfl hcl₁ hd₁ hK₁ (by simp)
      (by simp; omega)).mono fun c₂ σ₂ ⟨hc₂, hfl₂, hK₂, hcl₂, hf₂⟩ => ?_
    have hF₂ : Frm (fun x => v + 4 ≤ x ∧ x < v + 200) (fun B => d ≤ B ∧ B < d + 100) σ σ₂ :=
      hF₁.trans' (hf₂.mono (fun x hx => by simp only [SideVar] at hx; omega)
        (fun B hB => by simp only [SideArr] at hB; omega))
    have hd₂' : σ₂.arr d = sideTab X := by
      rw [hf₂.ext.arr _ (by simp only [SideArr]; omega)]; exact hside
    rcases hs0 : sideNames X (sideSet X 0) with _ | K₀
    · have hsn : sides X = none := by simp [Naming.sides, hO, hs0]
      have hsw : sidesWork X = (n + ∑ x, deg X x) + sideWork X (sideSet X 0) := by
        simp [Naming.sidesWork, hO, hs0]
      refine wp_ite_of_eq (by rw [hfl₂, hs0]; rfl) ?_
      rw [wp_skip]
      refine (fin (c₁ + (c₂ + 1) + 1) σ₂ hF₂ (by rw [hfl₂, hs0, hsn]; rfl)
        (fun I hI => by simp [hsn] at hI)
        (fun p hp => by simp [Naming.sidesData, hsn] at hp)).mono fun c' τ h => ⟨?_, h.2⟩
      have := h.1
      omega
    · have h2 : σ₂.var (v + 4) = 1 := by rw [hfl₂, hs0]; rfl
      refine wp_ite_of_ne (by rw [h2]; exact one_ne_zero) ?_
      obtain ⟨hn0, hw0, -⟩ := Naming.sideNames_spec hs0
      have hK0s : ∀ x ∈ K₀, sideOf X x = 0 := fun x hx => by
        have := Naming.sideW_subset X _ (hw0 x hx)
        simpa [Naming.sideSet] using this
      have hK0l : K₀.length ≤ #(sideSet X 0) := by
        rw [← List.toFinset_card_of_nodup hn0]
        exact card_le_card fun x hx => Naming.sideW_subset X _ (hw0 x (List.mem_toFinset.1 hx))
      have hI₂ := hI₁.of_frm hf₂ (fun x hx => by simp only [SideVar, RoutVar] at hx ⊢; omega)
        (fun B hB => by simp only [SideArr, RoutArr] at hB ⊢; omega)
      have hd₂ : ∀ j, 25 ≤ j → j ≤ 28 → d + j ∉ σ₂.live ∧ σ₂.arr (d + j) = [] :=
        fun j h1 h2 => ⟨by rw [hf₂.ext.live]; exact (hd₁ j h1 h2).1,
          List.eq_nil_of_length_eq_zero (by rw [hf₂.len, (hd₁ j h1 h2).2]; rfl)⟩
      have hK₂' : NamesAt v d K₀ σ₂ := by simpa using hK₂ K₀ hs0
      rw [wp_seq]
      refine (side_wp P hC hSend (i := 1) (by norm_num) hI₂ le_rfl hcl₂ hd₂ hK₂'
        (fun x hx => by rw [hK0s x hx]; norm_num) (by omega)).mono
        fun c₃ σ₃ ⟨hc₃, hfl₃, hK₃, hcl₃, hf₃⟩ => ?_
      have hF₃ : Frm (fun x => v + 4 ≤ x ∧ x < v + 200) (fun B => d ≤ B ∧ B < d + 100) σ σ₃ :=
        hF₂.trans' (hf₃.mono (fun x hx => by simp only [SideVar] at hx; omega)
          (fun B hB => by simp only [SideArr] at hB; omega))
      have hd₃' : σ₃.arr d = sideTab X := by
        rw [hf₃.ext.arr _ (by simp only [SideArr]; omega)]; exact hd₂'
      rcases hs1 : sideNames X (sideSet X 1) with _ | K₁
      · have hsn : sides X = none := by simp [Naming.sides, hO, hs0, hs1]
        have hsw : sidesWork X = (n + ∑ x, deg X x) + (sideWork X (sideSet X 0) +
            sideWork X (sideSet X 1)) := by
          simp [Naming.sidesWork, hO, hs0, hs1]
        refine wp_ite_of_eq (by rw [hfl₃, hs1]; rfl) ?_
        rw [wp_skip]
        refine (fin (c₁ + (c₂ + (c₃ + 1) + 1) + 1) σ₃ hF₃ (by rw [hfl₃, hs1, hsn]; rfl)
          (fun I hI => by simp [hsn] at hI)
          (fun p hp => by simp [Naming.sidesData, hsn] at hp)).mono fun c' τ h => ⟨?_, h.2⟩
        have := h.1
        omega
      · have h3 : σ₃.var (v + 4) = 1 := by rw [hfl₃, hs1]; rfl
        refine wp_ite_of_ne (by rw [h3]; exact one_ne_zero) ?_
        set I : Residual.Input n := ⟨K₀ ++ K₁, sideOf X⟩ with hIdef
        have hsI : sides X = some I := Naming.sides_eq_some_iff.2 ⟨hO, K₀, K₁, hs0, hs1, rfl⟩
        have hnd : (K₀ ++ K₁).Nodup := Naming.sides_names_nodup hsI
        have hsw : sidesWork X = (n + ∑ x, deg X x) + (sideWork X (sideSet X 0) +
            (sideWork X (sideSet X 1) + (n + ∑ x, deg X x))) := by
          simp [Naming.sidesWork, hO, hs0, hs1]
        have hI₃ := hI₂.of_frm hf₃ (fun x hx => by simp only [SideVar, RoutVar] at hx ⊢; omega)
          (fun B hB => by simp only [SideArr, RoutArr] at hB ⊢; omega)
        have hK₃' := hK₃ K₁ hs1
        have hlog₃ : 3 ≤ (σ₃.arr (d + 7)).length := by
          rw [hI₃.lenLog]
          have := two_le_b (n := n) (by have := Naming.two_le_of_sides hsI; omega)
          omega
        refine (hC.recordPass w t a v d n (5 * n + 2) X es (K₀ ++ K₁) σ₃ hI₃ hK₃' hnd
          hlog₃).mono fun c₄ σ₄ ⟨hc₄, hd0, hd1, hd2, hf₄⟩ => ?_
        have hF₄ : Frm (fun x => v + 4 ≤ x ∧ x < v + 200) (fun B => d ≤ B ∧ B < d + 100) σ σ₄ :=
          hF₃.trans' (hf₄.mono (fun x hx => by omega) (fun B hB => by omega))
        have hfl₄ : σ₄.var (v + 4) = 1 := by rw [hf₄.ext.var _ (by omega)]; exact h3
        have hK₄ : NamesAt v d (K₀ ++ K₁) σ₄ := hK₃'.of_frm hf₄ (by omega) (by omega)
        have hd₄' : σ₄.arr d = sideTab X := by rw [hf₄.ext.arr _ (by omega)]; exact hd₃'
        have hrest : #(Residual.rest I) = n - (K₀ ++ K₁).length := Residual.card_rest_eq I hnd
        refine (fin (c₁ + (c₂ + (c₃ + (c₄ + 1) + 1) + 1)) σ₄ hF₄ (by rw [hfl₄, hsI]; rfl)
          (fun I' hI' => ?_) (fun p hp => ?_)).mono fun c' τ h => ⟨?_, h.2⟩
        · rw [hsI] at hI'
          obtain rfl := Option.some.inj hI'
          exact hK₄.named hd₄'
        · simp only [Naming.sidesData, hsI, Option.map_some, Option.some.injEq] at hp
          subst hp
          exact ⟨hd0, by rw [hd1, hrest], hd2⟩
        · have := h.1
          omega
  · have hsn : sides X = none := by simp [Naming.sides, hO]
    refine wp_ite_of_eq (by rw [hfl₁]; simp [hO]) ?_
    rw [wp_skip]
    refine (fin (c₁ + 1) σ₁ hF₁ (by rw [hfl₁, hsn]; simp [hO])
      (fun I hI => by simp [hsn] at hI)
      (fun p hp => by simp [Naming.sidesData, hsn] at hp)).mono fun c' τ h => ⟨?_, h.2⟩
    have := h.1
    omega

end GraphLinear.NamingMachine
