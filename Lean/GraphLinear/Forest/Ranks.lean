import GraphLinear.Forest.Ancestors
import GraphLinear.Forest.CodeOrder

/-!
# Level ranks order the vertices of a level as their codes

The level ranks of records lem::forest are computed from the deepest level up. If the ranks one
level deeper order the vertices as their codes, then the level keys (mark, number of children,
sorted child ranks) order the vertices of the level as their codes: the sorted child ranks are
the sorted child codes read through a strictly monotone map, and nodes with one mark and the same
number of children compare as their sorted child codes. By induction from the deepest level, the
order of the level ranks at one depth is the order of the codes, equal ranks mean equal codes,
ordering siblings by rank is ordering them by code, and the level rank of a vertex is the rank of
its code among the codes of its level.
-/

namespace GraphLinear.Forest

open Finset

namespace RForest

variable {N : ℕ} {F : RForest N}

/-- If a ranking `r` orders a set `S` of vertices as their codes, then the level keys of two
vertices whose children lie in `S` compare as their codes. -/
theorem levelKey_lt_iff (hF : F.Acyclic) {r : Fin N → ℕ} {S : Set (Fin N)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, r x < r y ↔ F.code x < F.code y) {v w : Fin N}
    (hv : ∀ c ∈ F.children v, c ∈ S) (hw : ∀ c ∈ F.children w, c ∈ S) :
    F.levelKey r v < F.levelKey r w ↔ F.code v < F.code w := by
  have hsorted : ∀ u, (∀ c ∈ F.children u, c ∈ S) → ∃ l : List (Fin N),
      (l : Multiset (Fin N)) = (F.children u).val ∧ (∀ x ∈ l, x ∈ S) ∧
        ((F.children u).val.map r).sort (· ≤ ·) = l.map r ∧
        ((F.children u).val.map F.code).sort (· ≤ ·) = l.map F.code := by
    intro u hu
    obtain ⟨l, hl, hls⟩ := exists_list_pairwise_map (F.children u) F.code
    have hlS : ∀ x ∈ l, x ∈ S := fun x hx => by
      have : x ∈ (l : Multiset (Fin N)) := Multiset.mem_coe.2 hx
      rw [hl] at this
      exact hu x this
    have hlr : (l.map r).Pairwise (· ≤ ·) := by
      rw [List.pairwise_map] at hls ⊢
      refine hls.imp_of_mem fun {a b} ha hb hab => ?_
      exact not_lt.1 fun h => not_lt.2 hab ((hS b (hlS b hb) a (hlS a ha)).1 h)
    exact ⟨l, hl, hlS, sort_map_eq_map r hl hlr, sort_map_eq_map F.code hl hls⟩
  obtain ⟨l, hl, hlS, hlr, hlc⟩ := hsorted v hv
  obtain ⟨l', hl', hl'S, hl'r, hl'c⟩ := hsorted w hw
  have hlen : ∀ {u} {m : List (Fin N)}, (m : Multiset (Fin N)) = (F.children u).val →
      m.length = #(F.children u) := fun {u m} hm => by
    rw [← Multiset.coe_card, hm, card_val]
  have key : #(F.children v) = #(F.children w) →
      (((F.children v).val.map r).sort (· ≤ ·) < ((F.children w).val.map r).sort (· ≤ ·) ↔
        (((F.children v).val.map F.code).sort (· ≤ ·)).flatten <
          (((F.children w).val.map F.code).sort (· ≤ ·)).flatten) := by
    intro hvw
    rw [hlr, hl'r, hlc, hl'c, flatten_lt_flatten_iff, map_lt_map_iff_of_lt_iff hS hlS hl'S]
    · intro c hc
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
      exact isCode_code hF x
    · intro c hc
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
      exact isCode_code hF x
    · rw [List.length_map, List.length_map, hlen hl, hlen hl', hvw]
  have hcard : ∀ u, Multiset.card ((F.children u).val.map F.code) = #(F.children u) := fun u => by
    rw [Multiset.card_map, card_val]
  rw [code_eq_node hF v, code_eq_node hF w]
  simp only [levelKey, Prod.Lex.toLex_lt_toLex, node, List.cons_lt_cons_iff, hcard]
  exact or_congr Iff.rfl (and_congr_right fun _ => or_congr Iff.rfl (and_congr_right key))

/-- At depth `d` with fuel `k`, where `N ≤ d + k`, the ranks order the vertices as their
codes. -/
theorem rankAux_lt_iff (hF : F.Acyclic) : ∀ (k d : ℕ), N ≤ d + k → ∀ v w : Fin N,
    F.depth v = d → F.depth w = d → (F.rankAux k v < F.rankAux k w ↔ F.code v < F.code w)
  | 0, d, h, v, _, hv, _ => absurd (depth_lt hF v) (by omega)
  | k + 1, d, h, v, w, hv, hw => by
    have ih := rankAux_lt_iff hF k (d + 1) (by omega)
    have hlev : (univ.filter fun x => F.depth x = F.depth w) =
        univ.filter fun x => F.depth x = F.depth v := by
      rw [hv, hw]
    rw [rankAux, rankAux, hlev, Rank.rankIn_lt_rankIn_iff (mem_image_of_mem _ (by simp))]
    refine levelKey_lt_iff hF (S := {x | F.depth x = d + 1}) (fun x hx y hy => ih x y hx hy)
      (fun c hc => ?_) (fun c hc => ?_)
    · show F.depth c = d + 1
      rw [depth_of_parent hF (mem_children.1 hc), hv]
    · show F.depth c = d + 1
      rw [depth_of_parent hF (mem_children.1 hc), hw]

/-- At one depth, the order of the level ranks is the intrinsic order of the codes; only the
numbers depend on the forest. -/
theorem levelRank_lt_iff (hF : F.Acyclic) {v w : Fin N} (hd : F.depth v = F.depth w) :
    F.levelRank v < F.levelRank w ↔ F.code v < F.code w :=
  rankAux_lt_iff hF N (F.depth v) (by omega) v w rfl hd.symm

/-- At one depth, equal level ranks identify isomorphic subtrees. -/
theorem levelRank_eq_iff (hF : F.Acyclic) {v w : Fin N} (hd : F.depth v = F.depth w) :
    F.levelRank v = F.levelRank w ↔ F.code v = F.code w :=
  eq_iff_eq_of_lt_iff (f := F.levelRank) (g := F.code) (S := {x | F.depth x = F.depth v})
    (fun _ hx _ hy => levelRank_lt_iff hF (hx.trans hy.symm)) rfl hd.symm

/-- Ordering siblings by level rank is ordering them by code. -/
theorem pairwise_code_iff_levelRank (hF : F.Acyclic) (cs : List (Fin N))
    (hcs : ∀ c ∈ cs, ∀ c' ∈ cs, F.depth c = F.depth c') :
    (cs.map F.code).Pairwise (· ≤ ·) ↔ (cs.map F.levelRank).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map, List.pairwise_map]
  refine List.Pairwise.iff_of_mem fun {a b} ha hb => ?_
  rw [← not_lt, ← not_lt, levelRank_lt_iff hF (hcs b hb a ha)]

/-- The level rank is the rank of the code among the codes of the level. -/
theorem levelRank_eq_rankIn (hF : F.Acyclic) (v : Fin N) :
    F.levelRank v =
      Rank.rankIn ((univ.filter fun w => F.depth w = F.depth v).image F.code) (F.code v) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := v.pos; omega⟩
  have h : ∀ x ∈ univ.filter (fun w => F.depth w = F.depth v),
      ∀ y ∈ univ.filter (fun w => F.depth w = F.depth v),
        F.levelKey (F.rankAux n) x < F.levelKey (F.rankAux n) y ↔ F.code x < F.code y := by
    intro x hx y hy
    have hx' : F.depth x = F.depth v := (mem_filter.1 hx).2
    have hy' : F.depth y = F.depth v := (mem_filter.1 hy).2
    refine levelKey_lt_iff hF (S := {c | F.depth c = F.depth v + 1})
      (fun a ha b hb => rankAux_lt_iff hF n _ (by omega) a b ha hb) (fun c hc => ?_)
      (fun c hc => ?_)
    · show F.depth c = F.depth v + 1
      rw [depth_of_parent hF (mem_children.1 hc), hx']
    · show F.depth c = F.depth v + 1
      rw [depth_of_parent hF (mem_children.1 hc), hy']
  have key := Rank.rankIn_image_eq_of_lt_iff (S := univ.filter fun w => F.depth w = F.depth v)
    (f := F.levelKey (F.rankAux n)) (g := F.code) h (v := v) (by simp)
  show Rank.rankIn ((univ.filter fun w => F.depth w = F.depth v).image
    (F.levelKey (F.rankAux n))) (F.levelKey (F.rankAux n) v) = _
  convert key using 3

end RForest

end GraphLinear.Forest
