import Mathlib.Data.List.Lex
import Mathlib.Data.Multiset.Sort

/-!
# Codes of marked rooted trees

The code format of records lem::forest, shared by attached trees, free trees and the balls of
the kernel: the code of a marked rooted tree is its mark, its number of children, then the codes
of the subtrees of the children in increasing lexicographic order, concatenated (`node`). Codes
are compared in the lexicographic order of `List ℕ`.

The codes are the lists that parse (`IsCode`). They are prefix free: a code followed by a tail
parses uniquely (`IsCode.append_inj`). Hence `node` is injective on multisets of codes, which is
the one-step form of the statement that equal codes mean isomorphic marked rooted trees.

On `List ℕ` the strict order `<` is core's lexicographic `List.lt`, while `≤` and `min` come from
Mathlib's linear order on lists. They agree (`List.lt_iff_lex_lt`, and `l < l'` unfolds to
`List.Lex (· < ·) l l'`), but rewriting with general order lemmas may need a conversion.
-/

namespace GraphLinear.Forest

/-- The code of a marked rooted tree from the mark of its root and the multiset of the codes of
the subtrees of its children: the mark, the number of children, then the child codes in
increasing lexicographic order, concatenated. -/
def node (m : ℕ) (cs : Multiset (List ℕ)) : List ℕ :=
  m :: Multiset.card cs :: (cs.sort (· ≤ ·)).flatten

/-- The lists that parse as codes of marked rooted trees: a mark, a number `k`, then `k` codes. -/
inductive IsCode : List ℕ → Prop
  | mk (m : ℕ) (cs : List (List ℕ)) : (∀ c ∈ cs, IsCode c) → IsCode (m :: cs.length :: cs.flatten)

theorem node_eq (m : ℕ) (cs : Multiset (List ℕ)) :
    node m cs = m :: (cs.sort (· ≤ ·)).length :: (cs.sort (· ≤ ·)).flatten := by
  rw [node, Multiset.length_sort]

theorem isCode_node {m : ℕ} {cs : Multiset (List ℕ)} (h : ∀ c ∈ cs, IsCode c) :
    IsCode (node m cs) := by
  rw [node_eq]
  exact IsCode.mk m _ fun c hc => h c ((Multiset.mem_sort _).1 hc)

theorem IsCode.ne_nil {c : List ℕ} (hc : IsCode c) : c ≠ [] := by
  cases hc
  simp

/-- A list of codes followed by a tail parses uniquely, given unique parsing of each code. -/
theorem flatten_append_inj_of_forall : ∀ (cs cs' : List (List ℕ)) (l l' : List ℕ),
    (∀ c ∈ cs, ∀ (c' t t' : List ℕ), IsCode c' → c ++ t = c' ++ t' → c = c' ∧ t = t') →
    (∀ c ∈ cs', IsCode c) → cs.length = cs'.length →
    cs.flatten ++ l = cs'.flatten ++ l' → cs = cs' ∧ l = l'
  | [], [], l, l', _, _, _, h => by simpa using h
  | c :: cs, c' :: cs', l, l', ih, hcs', hlen, h => by
    simp only [List.flatten_cons, List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := ih c (by simp) c' _ _ (hcs' c' (by simp)) h
    obtain ⟨rfl, rfl⟩ := flatten_append_inj_of_forall cs cs' l l'
      (fun d hd => ih d (by simp [hd])) (fun d hd => hcs' d (by simp [hd]))
      (by simpa using hlen) h'
    exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _ => by simp at hlen

/-- Codes are prefix free: a code followed by a tail parses uniquely. -/
theorem IsCode.append_inj {c c' l l' : List ℕ} (hc : IsCode c) (hc' : IsCode c')
    (h : c ++ l = c' ++ l') : c = c' ∧ l = l' := by
  induction hc generalizing c' l l' with
  | mk m cs _ ih =>
    cases hc' with
    | mk m' cs' hcs' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hlen, h⟩ := h
      obtain ⟨rfl, rfl⟩ := flatten_append_inj_of_forall cs cs' l l'
        (fun d hd d' t t' hd' h => ih d hd hd' h) hcs' hlen h
      exact ⟨rfl, rfl⟩

/-- Lists of codes of the same length with equal concatenations are equal. -/
theorem flatten_inj_of_isCode {cs cs' : List (List ℕ)} (hcs : ∀ c ∈ cs, IsCode c)
    (hcs' : ∀ c ∈ cs', IsCode c) (hlen : cs.length = cs'.length)
    (h : cs.flatten = cs'.flatten) : cs = cs' :=
  (flatten_append_inj_of_forall cs cs' [] []
    (fun c hc _ _ _ hc' h => (hcs c hc).append_inj hc' h) hcs' hlen (by simpa using h)).1

/-- The code of a node determines its mark and the multiset of the codes of its children. -/
theorem node_inj {m m' : ℕ} {cs cs' : Multiset (List ℕ)} (hcs : ∀ c ∈ cs, IsCode c)
    (hcs' : ∀ c ∈ cs', IsCode c) : node m cs = node m' cs' ↔ m = m' ∧ cs = cs' := by
  constructor
  · intro h
    rw [node_eq, node_eq] at h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, hlen, h⟩ := h
    have hs := flatten_inj_of_isCode (fun c hc => hcs c ((Multiset.mem_sort _).1 hc))
      (fun c hc => hcs' c ((Multiset.mem_sort _).1 hc)) hlen h
    refine ⟨rfl, ?_⟩
    calc cs = ↑(cs.sort (· ≤ ·)) := by rw [Multiset.sort_eq]
      _ = ↑(cs'.sort (· ≤ ·)) := by rw [hs]
      _ = cs' := by rw [Multiset.sort_eq]
  · rintro ⟨rfl, rfl⟩
    rfl

end GraphLinear.Forest
