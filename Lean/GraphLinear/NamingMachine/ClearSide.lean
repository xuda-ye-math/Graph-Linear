import GraphLinear.NamingMachine.GlueFacts

/-!
# Clearing the marks of a side on the word RAM

`clearSideImpl` reads the vertices of the side `i` from `VS` at the start `v + 21` and sets the
marks `mB`, `mB0`, `um` of each of them to `0`; with the marks clean outside the side
(`CleanOff`) all marks are clean afterwards (`Clean`). At most `8 |V_i| + 4` operations
(`clearSideImpl_spec`).
-/

namespace GraphLinear.NamingMachine

open Finset Machine Structured Routines
open Naming (sideOf sideSet)

variable {w n : ℕ}

namespace ClearSide

/-- One vertex: `x := VS[start + j]`, then `mB[x] := 0`, `mB0[x] := 0`, `um[x] := 0`. -/
def clearRound (v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 45) (v + 21) (v + 40)) <| .seq (.load (v + 46) (d + 20) (v + 45)) <|
  .seq (.store (d + 21) (v + 46) (v + 44)) <| .seq (.store (d + 22) (v + 46) (v + 44))
    (.store (d + 23) (v + 46) (v + 44))

/-- The marks of an array are zero outside `S` and on the first `k` vertices of `L`. -/
def ZeroOn (S : Finset (Fin n)) (L : List (Fin n)) (k : ℕ) (A : List ℕ) : Prop :=
  A.length = n ∧ ∀ x : Fin n, (x ∉ S ∨ x ∈ L.take k) → A[x.val]? = some 0

theorem ZeroOn.step {S : Finset (Fin n)} {L : List (Fin n)} {k : ℕ} {A : List ℕ}
    (h : ZeroOn S L k A) (hk : k < L.length) : ZeroOn S L (k + 1) (A.set (L[k]).val 0) := by
  refine ⟨by rw [List.length_set, h.1], fun x hx => ?_⟩
  by_cases hxk : x = L[k]
  · subst hxk
    rw [List.getElem?_set_self (by rw [h.1]; exact (L[k]).isLt)]
  · rw [List.getElem?_set_ne (fun e => hxk (Fin.ext e.symm))]
    refine h.2 x (hx.imp_right fun hm => ?_)
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
      List.mem_singleton] at hm
    exact hm.resolve_right hxk

theorem eq_replicate_of {A : List ℕ} (hl : A.length = n) (h : ∀ x : Fin n, A[x.val]? = some 0) :
    A = List.replicate n 0 := by
  refine List.eq_replicate_iff.2 ⟨hl, fun b hb => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have := h ⟨j, hl ▸ hj⟩
  rw [List.getElem?_eq_getElem hj] at this
  exact Option.some.inj this

/-- After all the vertices of the side every mark is zero. -/
theorem ZeroOn.full {X : Graph n} {i : ℕ} {A : List ℕ}
    (h : ZeroOn (sideSet X i) (sideList X i) #(sideSet X i) A) : A = List.replicate n 0 := by
  refine eq_replicate_of h.1 fun x => h.2 x ?_
  rw [← length_sideList, List.take_length]
  by_cases hx : x ∈ sideSet X i
  · exact Or.inr (by rw [← toFinset_sideList] at hx; exact List.mem_toFinset.1 hx)
  · exact Or.inl hx

end ClearSide

open ClearSide

/-- Clearing the marks `mB`, `mB0`, `um` on the vertices of a side. -/
def clearSideImpl (t v d : ℕ) : Stmt :=
  .seq (.const (v + 44) 0) (forLoop (v + 40) (v + 20) (v + 41) (t + 4) (clearRound v d))

/-- Clearing the marks of a side costs at most `8 |V_i| + 4` operations. -/
theorem clearSideImpl_spec : ClearSideSpec clearSideImpl := by
  intro w t a v d n r i X es σ hi hI hN hst hC
  obtain ⟨hs1, hs2⟩ := hI.sep
  set S := sideSet X i with hS
  set L := sideList X i with hL
  set N := #S with hNdef
  have hLN : L.length = N := length_sideList X i
  have hNn : N ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hW := hI.words.2.1
  have hnw : n + 2 < 2 ^ w := by nlinarith
  have h1 : σ.var (t + 4) = 1 := hI.rows.var_one
  have hVS : σ.arr (d + 20) = sideOrder X := hI.vs
  have hz : ∀ j, 21 ≤ j → j ≤ 23 → ZeroOn S L 0 (σ.arr (d + j)) := fun j h₁ h₂ =>
    ⟨(hC.1 j h₁ h₂).1, fun x hx => by
      rcases hx with hx | hx
      · exact (hC.1 j h₁ h₂).2 x hx
      · simp at hx⟩
  suffices hres : WP w (clearSideImpl t v d) (fun c τ => c ≤ 20 * (N + 1) ∧
      ∀ j, 21 ≤ j → j ≤ 24 → τ.arr (d + j) = List.replicate n 0) σ by
    refine (GlueFacts.wp_frm (Q := fun c τ => c ≤ 20 * (N + 1) ∧ Clean d n τ)
      (V := fun x => v + 40 ≤ x ∧ x < v + 60) (As := fun B => d + 21 ≤ B ∧ B ≤ d + 24)
      (hres.mono fun c τ h => ⟨h, fun B hB => by
        simp only [clearSideImpl, clearRound, forLoop, Stmt.Writes, false_or, or_false]
          at hB
        rcases hB with rfl | rfl | rfl
        · rw [h.2 21 le_rfl (by omega), List.length_replicate, (hC.1 21 le_rfl (by omega)).1]
        · rw [h.2 22 (by omega) (by omega), List.length_replicate,
            (hC.1 22 (by omega) (by omega)).1]
        · rw [h.2 23 (by omega) (by omega), List.length_replicate,
            (hC.1 23 (by omega) le_rfl).1]⟩)
      (fun x hx => by simp [clearSideImpl, clearRound, forLoop, Stmt.Assigns] at hx; omega)
      (fun B hB => by simp [clearSideImpl, clearRound, forLoop, Stmt.Writes] at hB; omega)
      (by simp [clearSideImpl, clearRound, forLoop, Stmt.Reads])
      (by simp [clearSideImpl, clearRound, forLoop, Stmt.Prints])
      (by simp [clearSideImpl, clearRound, forLoop, Stmt.Moves])).mono
        fun c τ ⟨⟨hc, hk⟩, hf⟩ => ⟨hc, hk, hf⟩
  rw [clearSideImpl, wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  refine forLoop_wp_const N (fun k ρ => ρ.var (v + 44) = 0 ∧ ρ.var (v + 21) = sideStart X i ∧
      ρ.arr (d + 20) = sideOrder X ∧ ZeroOn S L k (ρ.arr (d + 21)) ∧
      ZeroOn S L k (ρ.arr (d + 22)) ∧ ZeroOn S L k (ρ.arr (d + 23)) ∧
      ρ.arr (d + 24) = List.replicate n 0) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [clearRound, Stmt.Assigns]) (by simp [clearRound, Stmt.Assigns])
    (by simp [clearRound, Stmt.Assigns]; omega)
    (by simp [HState.setVar_apply, hN])
    (by simp [HState.setVar_apply, show t ≠ v + 40 by omega, h1]) (by omega)
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h) ?_
    (fun k ρ hk ⟨h44, h21, h20, z1, z2, z3, h24⟩ hj hl ho => ?_)
    (fun c ρ hc ⟨_, _, _, z1, z2, z3, h24⟩ _ _ _ _ => ⟨by omega, fun j h₁ h₂ => ?_⟩)
  · exact ⟨by simp, by simp [hst], by simp [hVS], by simpa using hz 21 le_rfl (by omega),
      by simpa using hz 22 (by omega) (by omega), by simpa using hz 23 (by omega) le_rfl,
      by simpa using hC.2⟩
  · have hkL : k < L.length := by rw [hLN]; exact hk
    have hget := GlueFacts.sideOrder_getElem? X hi (show k < #(sideSet X i) from hk)
    have hlt : sideStart X i + k < (sideOrder X).length :=
      (List.getElem?_eq_some_iff.1 hget).1
    have hlen := GlueFacts.length_sideOrder X
    have hval : (sideOrder X)[sideStart X i + k]?.getD 0 = (L[k]).val := by
      rw [hget]; rfl
    wp_simp [clearRound, hj, h21, h20, h44, hval]
    refine ⟨by omega, hlt, by rw [z1.1]; exact (L[k]).isLt, by rw [z2.1]; exact (L[k]).isLt,
      by rw [z3.1]; exact (L[k]).isLt, by omega, z1.step hkL, z2.step hkL, z3.step hkL, h24⟩
  · interval_cases j
    · exact z1.full
    · exact z2.full
    · exact z3.full
    · exact h24

end GraphLinear.NamingMachine
