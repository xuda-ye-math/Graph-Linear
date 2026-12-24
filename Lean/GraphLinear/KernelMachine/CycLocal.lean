import GraphLinear.Forest.CanonTrav
import GraphLinear.Forest.Rooting
import GraphLinear.Necklace.Presentation

/-!
# Rooted forests restricted to a closed part

A rooted forest `F'` on `Fin k` is the restriction of a rooted forest `F` on `Fin n` along an
injective enumeration `ι` (`IsPull`) when the parents correspond and the listed vertices are
closed under parents and children. Then `F'` is acyclic with `F`, its children are the
preimages of the children, and when the marks of the two forests compare alike (for example two
constant marks), so do the codes (`IsPull.code_lt_iff`): this is the statement that the codes of
a forest with all marks `0` and of the same forest with all marks `1` are order-isomorphic.
Hence canonical traversals of `F` at listed vertices are canonical traversals of `F'` read
through `ι` (`IsPull.isCanonTrav`).
-/

namespace GraphLinear.KernelMachine.CycLocal

open Finset Forest Forest.RForest

variable {n k : ℕ}

/-- `F'` is the restriction of `F` along the injective enumeration `ι` of a part of the vertices
closed under parents and children. -/
structure IsPull (F : RForest n) (F' : RForest k) (ι : Fin k → Fin n) : Prop where
  /-- The enumeration is injective. -/
  inj : Function.Injective ι
  /-- The parents correspond. -/
  par : ∀ a b, F'.parent a = some b ↔ F.parent (ι a) = some (ι b)
  /-- The part is closed under parents. -/
  up : ∀ a p, F.parent (ι a) = some p → ∃ b, ι b = p
  /-- The part is closed under children. -/
  down : ∀ a c, F.parent c = some (ι a) → ∃ b, ι b = c

variable {F : RForest n} {F' : RForest k} {ι : Fin k → Fin n}

namespace IsPull

theorem parent_map (h : IsPull F F' ι) (a : Fin k) : (F'.parent a).map ι = F.parent (ι a) := by
  cases hp : F'.parent a with
  | some b => exact ((h.par a b).1 hp).symm
  | none =>
    cases hq : F.parent (ι a) with
    | none => rfl
    | some p =>
      obtain ⟨b, rfl⟩ := h.up a p hq
      rw [(h.par a b).2 hq] at hp
      cases hp

theorem parent_eq_none_iff (h : IsPull F F' ι) (a : Fin k) :
    F'.parent a = none ↔ F.parent (ι a) = none := by
  rw [← h.parent_map a, Option.map_eq_none_iff]

theorem anc_map (h : IsPull F F' ι) (a : Fin k) : ∀ j, (F'.anc a j).map ι = F.anc (ι a) j
  | 0 => rfl
  | j + 1 => by
    rw [anc_succ, anc_succ, ← anc_map h a j]
    cases F'.anc a j with
    | none => rfl
    | some b => exact h.parent_map b

/-- The descendants of a listed vertex are listed. -/
theorem mem_range_of_mem_desc (h : IsPull F F' ι) {a : Fin k} {x : Fin n}
    (hx : x ∈ F.desc (ι a)) : ∃ b, ι b = x := by
  obtain ⟨j, -, hj⟩ := RForest.mem_desc.1 hx
  clear hx
  induction j generalizing x with
  | zero =>
    rw [anc_zero] at hj
    exact ⟨a, (Option.some_injective _ hj).symm⟩
  | succ j ih =>
    rw [anc_succ'] at hj
    cases hp : F.parent x with
    | none => rw [hp] at hj; cases hj
    | some p =>
      rw [hp, Option.bind_some] at hj
      obtain ⟨b, rfl⟩ := ih hj
      exact h.down b x hp

theorem card_desc_le (h : IsPull F F' ι) (a : Fin k) : #(F.desc (ι a)) ≤ k := by
  calc #(F.desc (ι a)) ≤ #((univ : Finset (Fin k)).image ι) := by
        refine card_le_card fun x hx => ?_
        obtain ⟨b, rfl⟩ := h.mem_range_of_mem_desc hx
        exact mem_image_of_mem _ (mem_univ b)
    _ ≤ k := card_image_le.trans (by simp)

/-- The restriction of an acyclic forest is acyclic. -/
theorem acyclic (h : IsPull F F' ι) (hF : F.Acyclic) : F'.Acyclic := by
  refine RForest.acyclic_of_lt (fun a => k - #(F.desc (ι a))) (fun a => ?_) fun v w hvw => ?_
  · have : 0 < #(F.desc (ι a)) := card_pos.2 ⟨_, mem_desc_self (ι a)⟩
    have := h.card_desc_le a
    omega
  · have h1 := Necklace.Necklaces.card_desc_lt hF ((h.par v w).1 hvw)
    have h2 := h.card_desc_le w
    omega

/-- The children of a listed vertex are the images of the children in the restriction. -/
theorem children_eq (h : IsPull F F' ι) (a : Fin k) :
    F.children (ι a) = (F'.children a).map ⟨ι, h.inj⟩ := by
  ext x
  simp only [mem_children, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro hx
    obtain ⟨b, rfl⟩ := h.down a x hx
    exact ⟨b, (h.par b a).2 hx, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact (h.par b a).1 hb

theorem card_children (h : IsPull F F' ι) (a : Fin k) :
    #(F.children (ι a)) = #(F'.children a) := by
  rw [h.children_eq a, card_map]

theorem children_val (h : IsPull F F' ι) (a : Fin k) :
    (F.children (ι a)).val = (F'.children a).val.map ι := by
  rw [h.children_eq a, map_val]
  rfl

/-- Lists of elements of a set listed along a code order that agrees with another. -/
theorem pairwise_le_iff_of_lt_iff {α β γ : Type*} [LinearOrder β] [LinearOrder γ] {f : α → β}
    {g : α → γ} {S : Set α} (hfg : ∀ x ∈ S, ∀ y ∈ S, f x < f y ↔ g x < g y) {l : List α}
    (hl : ∀ x ∈ l, x ∈ S) : (l.map f).Pairwise (· ≤ ·) ↔ (l.map g).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map, List.pairwise_map]
  refine List.Pairwise.iff_of_mem fun {x y} hx hy => ?_
  rw [← not_lt, ← not_lt, hfg y (hl y hy) x (hl x hx)]

variable (hF : F.Acyclic)
include hF

/-- **Codes compare alike** along a restriction whose marks compare alike. -/
theorem code_lt_iff (h : IsPull F F' ι)
    (hm : ∀ a b, F'.mark a < F'.mark b ↔ F.mark (ι a) < F.mark (ι b)) (a b : Fin k) :
    F'.code a < F'.code b ↔ F.code (ι a) < F.code (ι b) := by
  have hF' := h.acyclic hF
  have hme : ∀ a b, F'.mark a = F'.mark b ↔ F.mark (ι a) = F.mark (ι b) := fun a b =>
    eq_iff_eq_of_lt_iff (S := Set.univ) (fun x _ y _ => hm x y) trivial trivial
  suffices key : ∀ d, ∀ a b, #(F'.desc a) ≤ d → #(F'.desc b) ≤ d →
      (F'.code a < F'.code b ↔ F.code (ι a) < F.code (ι b)) from
    key k a b (card_le_univ _ |>.trans (by simp)) (card_le_univ _ |>.trans (by simp))
  intro d
  induction d with
  | zero =>
    intro a b ha
    have : 0 < #(F'.desc a) := card_pos.2 ⟨_, mem_desc_self a⟩
    omega
  | succ d ih =>
    intro a b ha hb
    set S : Set (Fin k) := {x | x ∈ F'.children a ∨ x ∈ F'.children b}
    have hS : ∀ x ∈ S, ∀ y ∈ S, F'.code x < F'.code y ↔ F.code (ι x) < F.code (ι y) := by
      have hd : ∀ x ∈ S, #(F'.desc x) ≤ d := by
        rintro x (hx | hx)
        · have := Necklace.Necklaces.card_desc_lt hF' (mem_children.1 hx)
          omega
        · have := Necklace.Necklaces.card_desc_lt hF' (mem_children.1 hx)
          omega
      exact fun x hx y hy => ih x y (hd x hx) (hd y hy)
    obtain ⟨la, hla, hsa⟩ := exists_list_pairwise_map (F'.children a) F'.code
    obtain ⟨lb, hlb, hsb⟩ := exists_list_pairwise_map (F'.children b) F'.code
    have hlaS : ∀ x ∈ la, x ∈ S := fun x hx => Or.inl (by
      rw [← Finset.mem_val, ← hla]; exact hx)
    have hlbS : ∀ x ∈ lb, x ∈ S := fun x hx => Or.inr (by
      rw [← Finset.mem_val, ← hlb]; exact hx)
    have hsa' := (pairwise_le_iff_of_lt_iff hS hlaS).1 hsa
    have hsb' := (pairwise_le_iff_of_lt_iff hS hlbS).1 hsb
    have e1 : ∀ x, F'.code x = node (F'.mark x) ((F'.children x).val.map F'.code) :=
      code_eq_node hF'
    have e2 : ∀ x, F.code x = node (F.mark x) ((F.children x).val.map F.code) := code_eq_node hF
    have ha' : ((F'.children a).val.map F'.code).sort (· ≤ ·) = la.map F'.code :=
      sort_map_eq_map _ hla hsa
    have hb' : ((F'.children b).val.map F'.code).sort (· ≤ ·) = lb.map F'.code :=
      sort_map_eq_map _ hlb hsb
    have ha'' : ((F.children (ι a)).val.map F.code).sort (· ≤ ·) =
        la.map (fun x => F.code (ι x)) := by
      rw [h.children_val, Multiset.map_map]
      exact sort_map_eq_map (fun x => F.code (ι x)) hla hsa'
    have hb'' : ((F.children (ι b)).val.map F.code).sort (· ≤ ·) =
        lb.map (fun x => F.code (ι x)) := by
      rw [h.children_val, Multiset.map_map]
      exact sort_map_eq_map (fun x => F.code (ι x)) hlb hsb'
    have hla_len : la.length = #(F'.children a) := by rw [← Multiset.coe_card, hla, card_val]
    have hlb_len : lb.length = #(F'.children b) := by rw [← Multiset.coe_card, hlb, card_val]
    have hca : Multiset.card ((F'.children a).val.map F'.code) = la.length := by
      rw [Multiset.card_map, card_val, hla_len]
    have hcb : Multiset.card ((F'.children b).val.map F'.code) = lb.length := by
      rw [Multiset.card_map, card_val, hlb_len]
    have hca' : Multiset.card ((F.children (ι a)).val.map F.code) = la.length := by
      rw [Multiset.card_map, card_val, h.card_children, hla_len]
    have hcb' : Multiset.card ((F.children (ι b)).val.map F.code) = lb.length := by
      rw [Multiset.card_map, card_val, h.card_children, hlb_len]
    have hcd : ∀ x, IsCode (F'.code x) := isCode_code hF'
    have hcd' : ∀ x, IsCode (F.code x) := isCode_code hF
    rw [e1 a, e1 b, e2 (ι a), e2 (ι b), node, node, node, node, ha', hb', ha'', hb'', hca,
      hcb, hca', hcb']
    simp only [List.cons_lt_cons_iff]
    by_cases hlen : la.length = lb.length
    · rw [flatten_lt_flatten_iff (by simpa using fun x _ => hcd x)
        (by simpa using fun x _ => hcd x) (by simpa using hlen),
        flatten_lt_flatten_iff (by simpa using fun x _ => hcd' _)
        (by simpa using fun x _ => hcd' _) (by simpa using hlen),
        map_lt_map_iff_of_lt_iff hS hlaS hlbS, hm, hme]
    · simp [hlen, hm, hme]

theorem code_le_iff (h : IsPull F F' ι)
    (hm : ∀ a b, F'.mark a < F'.mark b ↔ F.mark (ι a) < F.mark (ι b)) (a b : Fin k) :
    F'.code a ≤ F'.code b ↔ F.code (ι a) ≤ F.code (ι b) := by
  rw [← not_lt, ← not_lt, h.code_lt_iff hF hm]

/-- **Canonical traversals restrict**: a canonical traversal (with any fuel) of `F` at a listed
vertex is a canonical traversal of `F'` read through `ι`, given enough fuel. -/
theorem travAux_lift (h : IsPull F F' ι)
    (hm : ∀ a b, F'.mark a < F'.mark b ↔ F.mark (ι a) < F.mark (ι b)) :
    ∀ (j : ℕ) (a : Fin k) (τ : List (Fin n)) (j' : ℕ), F.travAux j (ι a) τ →
      #(F'.desc a) ≤ j' → ∃ τ' : List (Fin k), τ'.map ι = τ ∧ F'.travAux j' a τ' := by
  have hF' := h.acyclic hF
  intro j
  induction j with
  | zero => intro a τ j' h0; exact h0.elim
  | succ j ih =>
    intro a τ j' ht hj'
    obtain ⟨cs, ts, hnd, hmem, hsort, hts, rfl⟩ := ht
    obtain ⟨j'', rfl⟩ : ∃ j'', j' = j'' + 1 := ⟨j' - 1, by
      have : 0 < #(F'.desc a) := card_pos.2 ⟨_, mem_desc_self a⟩
      omega⟩
    -- the children are listed
    have hcs : ∀ c ∈ cs, ∃ b, ι b = c := fun c hc =>
      h.down a c (mem_children.1 ((hmem c).1 hc))
    obtain ⟨cs', rfl⟩ : ∃ cs' : List (Fin k), cs'.map ι = cs := by
      clear hnd hmem hsort hts
      induction cs with
      | nil => exact ⟨[], rfl⟩
      | cons c cs ihc =>
        obtain ⟨b, rfl⟩ := hcs c (by simp)
        obtain ⟨cs', rfl⟩ := ihc fun x hx => hcs x (by simp [hx])
        exact ⟨b :: cs', rfl⟩
    have hmem' : ∀ c, c ∈ cs' ↔ c ∈ F'.children a := fun c => by
      rw [mem_children, h.par, ← mem_children, ← hmem, List.mem_map]
      exact ⟨fun hc => ⟨c, hc, rfl⟩, fun ⟨x, hx, e⟩ => h.inj e ▸ hx⟩
    -- the traversals of the children lift
    have hlift : ∀ {cs' : List (Fin k)} {ts : List (List (Fin n))},
        (∀ c ∈ cs', c ∈ F'.children a) → List.Forall₂ (F.travAux j) (cs'.map ι) ts →
        ∃ ts' : List (List (Fin k)), ts'.map (List.map ι) = ts ∧
          List.Forall₂ (F'.travAux j'') cs' ts' := by
      intro cs' ts hc hf
      induction cs' generalizing ts with
      | nil =>
        rw [List.map_nil, List.forall₂_nil_left_iff] at hf
        exact ⟨[], by simp [hf], .nil⟩
      | cons c cs' ihl =>
        rw [List.map_cons, List.forall₂_cons_left_iff] at hf
        obtain ⟨t, ts, ht, hf, rfl⟩ := hf
        have hcd := Necklace.Necklaces.card_desc_lt hF' (mem_children.1 (hc c (by simp)))
        obtain ⟨t', rfl, ht'⟩ := ih c t j'' ht (by omega)
        obtain ⟨ts', rfl, hts'⟩ := ihl (fun x hx => hc x (by simp [hx])) hf
        exact ⟨t' :: ts', rfl, .cons ht' hts'⟩
    obtain ⟨ts', rfl, hts'⟩ := hlift (fun c hc => (hmem' c).1 hc) hts
    refine ⟨a :: ts'.flatten, by simp [List.map_flatten], cs', ts', List.Nodup.of_map ι hnd,
      hmem', ?_, hts', rfl⟩
    rw [List.map_map] at hsort
    refine (pairwise_le_iff_of_lt_iff (S := Set.univ)
      (fun x _ y _ => h.code_lt_iff hF hm x y) (fun _ _ => trivial)).2 hsort

/-- **Canonical traversals restrict** (`IsCanonTrav`). -/
theorem isCanonTrav (h : IsPull F F' ι)
    (hm : ∀ a b, F'.mark a < F'.mark b ↔ F.mark (ι a) < F.mark (ι b)) {a : Fin k}
    {τ : List (Fin n)} (ht : F.IsCanonTrav (ι a) τ) :
    ∃ τ' : List (Fin k), τ'.map ι = τ ∧ F'.IsCanonTrav a τ' :=
  h.travAux_lift hF hm n a τ k ht (card_le_univ _ |>.trans (by simp))

end IsPull

end GraphLinear.KernelMachine.CycLocal
