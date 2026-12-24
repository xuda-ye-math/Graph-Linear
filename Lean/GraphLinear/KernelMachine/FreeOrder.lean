import GraphLinear.Forest.Ranks
import GraphLinear.KernelMachine.FreeRoots

/-!
# The order of the free trees

The first `freeNT` vertices of `freeOrd` are the lead centres, each once (`mem_leads_iff`,
`nodup_leads`), in nondecreasing order of their keys (`pairwise_key_leads`). When the forest of
the parents computed from the rounds is the rooted forest of `freeMG G`, the centres of the tree
of a lead centre come in nondecreasing order of their codes, the lead first
(`pairwise_code_blk`), and the order of the keys of two lead centres is the order of the free
codes of their trees (`node_le_node_of_key_le`): one centre comes before two since `node 0`
starts with the number of centres, and at one depth the order of the level ranks is the order
of the codes.
-/

namespace GraphLinear.KernelMachine

open Finset Decomp Kernel Routines Forest Forest.RForest

namespace FreeOrder

variable {n : ℕ} {R : ℕ → List ℕ} {kd : ℕ → ℕ}

/-- The lead centres in the order of their trees: the first `freeNT` vertices of `freeOrd`. -/
def leads (n : ℕ) (R : ℕ → List ℕ) (kd par rk : ℕ → ℕ) : List ℕ :=
  (freeOrd n R kd par rk).take (freeNT n R kd par rk)

/-- The key of a vertex in the sort of the trees. -/
def key (n : ℕ) (R : ℕ → List ℕ) (kd par rk : ℕ → ℕ) (i : ℕ) : ℕ :=
  freeKey1 n R kd par rk i * (n + 1) + freeKey2 R kd par rk i

/-- The centres of the tree of a lead centre, as vertices. -/
def blk (n : ℕ) (R : ℕ → List ℕ) (kd par : ℕ → ℕ) (v : ℕ) : List (Fin n) :=
  Peel.finList n (freeBlk (freePt R kd par) v)

variable {par rk : ℕ → ℕ} (hR : ∀ v < n, ∀ u ∈ R v, u < n) (hrk : ∀ v < n, rk v < n)
include hR hrk

theorem nodup_leads : (leads n R kd par rk).Nodup :=
  ((freeOrd_perm (kd := kd) hR (par := par) hrk).nodup_iff.2 List.nodup_range).sublist
    (List.take_sublist _ _)

/-- The first `freeNT` vertices of `freeOrd` are the lead centres. -/
theorem mem_leads_iff (v : ℕ) :
    v ∈ leads n R kd par rk ↔ v < n ∧ freeLead R kd par rk v = true := by
  refine ⟨fun h => (freeLead_of_mem_take hR hrk h).symm, fun ⟨hv, hl⟩ => ?_⟩
  classical
  set L := freeOrd n R kd par rk
  have hperm := freeOrd_perm (kd := kd) hR (par := par) hrk
  have hLnd : L.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hT : (leads n R kd par rk).toFinset ⊆ (L.filter (freeLead R kd par rk)).toFinset :=
    fun x hx => by
      rw [List.mem_toFinset] at hx ⊢
      exact List.mem_filter.2 ⟨List.mem_of_mem_take hx, (freeLead_of_mem_take hR hrk hx).1⟩
  have hcard : (L.filter (freeLead R kd par rk)).toFinset.card ≤
      (leads n R kd par rk).toFinset.card := by
    rw [List.toFinset_card_of_nodup (hLnd.filter _),
      List.toFinset_card_of_nodup (nodup_leads (kd := kd) hR hrk), leads, List.length_take,
      hperm.length_eq, List.length_range, ← List.countP_eq_length_filter, hperm.countP_eq,
      List.countP_eq_length_filter]
    exact le_min le_rfl (freeNT_le _ _)
  have := (eq_of_subset_of_card_le hT hcard).symm ▸
    (List.mem_toFinset.2 (List.mem_filter.2 ⟨hperm.mem_iff.2 (List.mem_range.2 hv), hl⟩))
  exact List.mem_toFinset.1 this

omit hR hrk in
/-- The lead centres come in nondecreasing order of their keys. -/
theorem pairwise_key_leads :
    (leads n R kd par rk).Pairwise fun x y => key n R kd par rk x ≤ key n R kd par rk y :=
  (pairwise_sortIdx.imp fun {x y} h => by
    simp only [ByKey] at h
    rcases h with h | ⟨h, -⟩ <;> simp only [key] <;> omega).sublist (List.take_sublist _ _)

end FreeOrder

namespace FreeOrder

/-- Comparison of keys `a (m) + b` with digits below `m`. -/
theorem digits_le {a b c d m : ℕ} (hd : d < m) (h : a * m + b ≤ c * m + d) :
    a < c ∨ (a = c ∧ b ≤ d) := by
  rcases lt_trichotomy a c with hac | rfl | hca
  · exact Or.inl hac
  · exact Or.inr ⟨rfl, by omega⟩
  · exfalso
    have : (c + 1) * m ≤ a * m := Nat.mul_le_mul_right _ hca
    nlinarith

/-- A list sorted by `≤` is the sorted list of its multiset. -/
theorem sort_coe_of_pairwise {l : List (List ℕ)} (h : l.Pairwise (· ≤ ·)) :
    (l : Multiset (List ℕ)).sort (· ≤ ·) = l :=
  List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) h (by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq])

theorem node_coe_of_pairwise {l : List (List ℕ)} (h : l.Pairwise (· ≤ ·)) :
    node 0 (l : Multiset (List ℕ)) = 0 :: l.length :: l.flatten := by
  rw [node, sort_coe_of_pairwise h, Multiset.coe_card]

end FreeOrder

open FreeOrder

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

section Codes

variable (hR : Peel.IsRowsOf G R)
  (hF : fForest n R (ext0 (kind G)) = rootedForest (freeMG G))
include hR hF

omit hR in
theorem fRk_eq_levelRank (v : Fin n) :
    fRk n R (ext0 (kind G)) v = (rootedForest (freeMG G)).levelRank v := by
  simp [fRk, ext0, v.2, hF]

omit hR in
/-- At the centres, the order of the level ranks is the order of the codes. -/
theorem fRk_lt_iff_code {c c' : Fin n} (hc : c ∈ forestCentre (freeGraph G))
    (hc' : c' ∈ forestCentre (freeGraph G)) :
    fRk n R (ext0 (kind G)) c < fRk n R (ext0 (kind G)) c' ↔
      (rootedForest (freeMG G)).code c < (rootedForest (freeMG G)).code c' := by
  obtain ⟨hac, hroots⟩ := rootedForest_spec (X := freeMG G) freeGraph_isAcyclic
  have hd : ∀ x ∈ forestCentre (freeGraph G), (rootedForest (freeMG G)).depth x = 0 :=
    fun x hx => depth_eq_zero_iff.2 (mem_roots.1 (hroots ▸ hx))
  rw [fRk_eq_levelRank hF, fRk_eq_levelRank hF,
    levelRank_lt_iff hac ((hd c hc).trans (hd c' hc').symm)]

/-- The centres of the tree of a lead centre as vertices: the lead alone, or the lead and its
partner. -/
theorem blk_spec {l : Fin n}
    (hl : freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G))) l =
      true) :
    (freePt R (ext0 (kind G)) (fPar n R (ext0 (kind G))) l = 0 ∧
        blk n R (ext0 (kind G)) (fPar n R (ext0 (kind G))) l = [l]) ∨
      ∃ w : Fin n, w ≠ l ∧ w ∈ forestCentre (freeGraph G) ∧
        freePt R (ext0 (kind G)) (fPar n R (ext0 (kind G))) l = w.val + 1 ∧
        fRk n R (ext0 (kind G)) l ≤ fRk n R (ext0 (kind G)) w ∧
        blk n R (ext0 (kind G)) (fPar n R (ext0 (kind G))) l = [l, w] := by
  have hl' := (freeLead_iff hR hF l).1 hl
  rcases freePt_spec hR hF hl'.1 hl'.2.1 with ⟨h0, -⟩ | ⟨w, hwl, hpw, h2⟩
  · refine Or.inl ⟨h0, ?_⟩
    simp [blk, freeBlk, h0, Peel.finList, l.2]
  · have hw : w ∈ centresOf (freeGraph G) l := by rw [h2]; simp
    refine Or.inr ⟨w, hwl, (mem_centresOf.1 hw).1, hpw, ?_, ?_⟩
    · obtain ⟨-, -, h | h | h⟩ := hl' <;>
        simp only [hpw, Nat.add_sub_cancel, Nat.add_one_ne_zero] at h <;> omega
    · simp [blk, freeBlk, hpw, Peel.finList, l.2, w.2]

/-- **The centres of a tree come in nondecreasing order of their codes.** -/
theorem pairwise_code_blk {l : Fin n}
    (hl : freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G))) l =
      true) :
    ((blk n R (ext0 (kind G)) (fPar n R (ext0 (kind G))) l).map
      (rootedForest (freeMG G)).code).Pairwise (· ≤ ·) := by
  have hlc := ((freeLead_iff hR hF l).1 hl).2.1
  rcases blk_spec hR hF hl with ⟨-, hb⟩ | ⟨w, -, hwc, -, hle, hb⟩
  · simp [hb]
  · rw [hb]
    simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton,
      forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_true]
    exact not_lt.1 fun h => absurd hle (not_le.2 ((fRk_lt_iff_code hF hwc hlc).2 h))

/-- **The order of the keys of two lead centres is the order of the free codes of their
trees.** -/
theorem node_le_node_of_key_le {x y : Fin n}
    (hx : freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G))) x =
      true)
    (hy : freeLead R (ext0 (kind G)) (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G))) y =
      true)
    (hk : key n R (ext0 (kind G)) (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G))) x ≤
      key n R (ext0 (kind G)) (fPar n R (ext0 (kind G))) (fRk n R (ext0 (kind G))) y) :
    node 0 (((blk n R (ext0 (kind G)) (fPar n R (ext0 (kind G))) x).map
        (rootedForest (freeMG G)).code : List (List ℕ)) : Multiset (List ℕ)) ≤
      node 0 (((blk n R (ext0 (kind G)) (fPar n R (ext0 (kind G))) y).map
        (rootedForest (freeMG G)).code : List (List ℕ)) : Multiset (List ℕ)) := by
  set F := rootedForest (freeMG G)
  obtain ⟨hac, -⟩ := rootedForest_spec (X := freeMG G) freeGraph_isAcyclic
  have hrk : ∀ v : Fin n, fRk n R (ext0 (kind G)) v < n := fun v => fRk_lt v.2
  have hxc := ((freeLead_iff hR hF x).1 hx).2.1
  have hyc := ((freeLead_iff hR hF y).1 hy).2.1
  have hS : ∀ a ∈ (forestCentre (freeGraph G) : Set (Fin n)),
      ∀ b ∈ (forestCentre (freeGraph G) : Set (Fin n)),
      F.code a < F.code b ↔ (fun v : Fin n => fRk n R (ext0 (kind G)) v) a <
        (fun v : Fin n => fRk n R (ext0 (kind G)) v) b :=
    fun a ha b hb => (fRk_lt_iff_code hF ha hb).symm
  have hcode : ∀ a, IsCode (F.code a) := isCode_code hac
  rw [node_coe_of_pairwise (pairwise_code_blk hR hF hx),
    node_coe_of_pairwise (pairwise_code_blk hR hF hy), ← not_lt]
  intro hlt
  simp only [List.cons_lt_cons_iff, lt_irrefl, false_or, true_and, List.length_map] at hlt
  have key1 : ∀ {kd par rk : ℕ → ℕ} (v : ℕ), freeLead R kd par rk v = true →
      freeKey1 n R kd par rk v = (if freePt R kd par v = 0 then 0 else n) + rk v :=
    fun v hv => by simp [freeKey1, hv]
  have key2 : ∀ {kd par rk : ℕ → ℕ} (v : ℕ), freeLead R kd par rk v = true →
      freeKey2 R kd par rk v = if freePt R kd par v = 0 then 0 else
        rk (freePt R kd par v - 1) + 1 := fun {kd par rk} v hv => by
    unfold freeKey2
    by_cases h0 : freePt R kd par v = 0 <;> simp [hv, h0]
  simp only [key, key1 x hx, key1 y hy, key2 x hx, key2 y hy] at hk
  have hxn := hrk x
  have hyn := hrk y
  rcases blk_spec hR hF hx with ⟨hx0, hbx⟩ | ⟨wx, -, hwx, hpx, hlex, hbx⟩ <;>
    rcases blk_spec hR hF hy with ⟨hy0, hby⟩ | ⟨wy, -, hwy, hpy, hley, hby⟩
  · rw [hbx, hby] at hlt
    simp only [hx0, hy0, ↓reduceIte, zero_add, add_zero] at hk
    have h1 : fRk n R (ext0 (kind G)) x ≤ fRk n R (ext0 (kind G)) y := by
      exact Nat.le_of_mul_le_mul_right hk (by omega)
    simp only [List.length_singleton, lt_irrefl, true_and, false_or, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at hlt
    exact absurd h1 (not_le.2 ((hS y hyc x hxc).1 hlt))
  · rw [hbx, hby] at hlt
    simp at hlt
  · exfalso
    simp only [hpx, hy0, ↓reduceIte, Nat.add_sub_cancel, add_zero, zero_add,
      Nat.add_one_ne_zero] at hk
    have h1 : fRk n R (ext0 (kind G)) y * (n + 1) < n * (n + 1) :=
      Nat.mul_lt_mul_of_pos_right hyn (by omega)
    have h2 : n * (n + 1) ≤ (n + fRk n R (ext0 (kind G)) x) * (n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [hbx, hby] at hlt
    simp only [hpx, hpy, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hk
    have hwxn := hrk wx
    have hwyn := hrk wy
    simp only [List.length_cons, List.length_nil, lt_irrefl, true_and, false_or] at hlt
    rw [flatten_lt_flatten_iff (by simpa using ⟨hcode y, hcode wy⟩)
      (by simpa using ⟨hcode x, hcode wx⟩) (by simp),
      map_lt_map_iff_of_lt_iff hS (by simpa using ⟨hyc, hwy⟩)
        (by simpa using ⟨hxc, hwx⟩)] at hlt
    simp only [List.map_cons, List.map_nil, List.cons_lt_cons_iff, List.not_lt_nil,
      and_false, or_false] at hlt
    rcases digits_le (m := n + 1) (by omega) hk with h | h <;> omega

end Codes

end GraphLinear.KernelMachine
