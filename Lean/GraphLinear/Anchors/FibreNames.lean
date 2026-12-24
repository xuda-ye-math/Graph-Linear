import GraphLinear.Anchors.Law

/-!
# The naming procedure on one fibre of the auxiliary bits (`anchors lem::success`, step S8)

The fibre of an outcome `x` along the auxiliary bits of the pairs of a block `K` consists of
the outcomes `setAux K x b`: `x` with the auxiliary bit of every pair `e` of `K` set to `b e`.
The fibre sums are sums over the bit vectors `b` supported on `K` (`fibreSum_eq_sum_bits`), and
one-bit conditional bounds of a weight on the outcomes give one-bit conditional bounds of the
weight `X ↦ w (setAux K x X)` on the subgraphs of `K` (`condBounded_fibreWeight`). For two
vertices of a pair of `K` the graph of `setAux K x b` is `F xor X` with `X` the graph of `b` and
`F` the graph of the outcome with these auxiliary bits cleared (`graphOf_setAux_adj`), because
the auxiliary bit is added modulo two. With `K` the pairs inside `W`, the hypothesis
`NamesDecline` bounds the weight of a decline on the fibre (`fibre_names_le`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

namespace FibreNames

/-- The outcome `x` with the auxiliary bit of every pair `e` of `K` set to `b e`. -/
noncomputable def setAux (K : Graph n) (x : Bits n) (b : Pair n → Bool) : Bits n :=
  fun z => if z ∈ layerPos Layer.aux K then b z.2 else x z

/-- The auxiliary bits of `y` on the pairs of `K`, and `false` elsewhere. -/
noncomputable def auxOn (K : Graph n) (y : Bits n) : Pair n → Bool :=
  fun e => decide (e.1 ∈ K.edgeSet) && y (Layer.aux, e)

/-- The bit vector `b` vanishes outside the pairs of `K`. -/
def Supp (K : Graph n) (b : Pair n → Bool) : Prop := ∀ e, b e = true → e.1 ∈ K.edgeSet

/-- The graph of a bit vector is a subgraph of `K` exactly when the vector vanishes outside the
pairs of `K`. -/
theorem ofBits_le_iff {K : Graph n} {b : Pair n → Bool} : ofBits b ≤ K ↔ Supp K b := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet]
  constructor
  · intro h e he
    exact h ((mem_edgeSet_ofBits b e).2 he)
  · intro h f hf
    have hd : ¬ f.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeSet _ hf
    exact h ⟨f, hd⟩ ((mem_edgeSet_ofBits b ⟨f, hd⟩).1 hf)

/-- **The fibre sum is a sum over the bit vectors supported on `K`.** -/
theorem fibreSum_eq_sum_bits (K : Graph n) (g : Bits n → ℝ) (x : Bits n) :
    fibreSum (layerPos Layer.aux K) g x =
      ∑ b : Pair n → Bool, if Supp K b then g (setAux K x b) else 0 := by
  unfold fibreSum
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (auxOn K) (setAux K x) ?_ ?_ ?_ ?_ ?_
  · intro y _
    rw [mem_filter]
    refine ⟨mem_univ _, fun e he => ?_⟩
    simp only [auxOn, Bool.and_eq_true, decide_eq_true_eq] at he
    exact he.1
  · intro b _
    rw [mem_filter]
    refine ⟨mem_univ _, fun z hz => ?_⟩
    simp only [setAux, ite_eq_right hz]
  · intro y hy
    have hy' := (mem_filter.1 hy).2
    funext z
    unfold setAux
    split_ifs with hz
    · obtain ⟨h1, h2⟩ := mem_layerPos.1 hz
      obtain ⟨l, e⟩ := z
      dsimp only at h1 h2 ⊢
      subst h1
      simp [auxOn, h2]
    · exact (hy' z hz).symm
  · intro b hb
    have hb' : Supp K b := (mem_filter.1 hb).2
    funext e
    unfold auxOn
    by_cases he : e.1 ∈ K.edgeSet
    · have hz : (Layer.aux, e) ∈ layerPos Layer.aux K := mem_layerPos.2 ⟨rfl, he⟩
      simp [setAux, hz, he]
    · have hbe : b e = false := by
        cases hbv : b e
        · rfl
        · exact absurd (hb' e hbv) he
      simp [he, hbe]
  · intro y hy
    have hy' := (mem_filter.1 hy).2
    congr 1
    funext z
    unfold setAux
    split_ifs with hz
    · obtain ⟨h1, h2⟩ := mem_layerPos.1 hz
      obtain ⟨l, e⟩ := z
      dsimp only at h1 h2 ⊢
      subst h1
      simp [auxOn, h2]
    · exact hy' z hz

/-- Setting one auxiliary bit of `K` is an update of the outcome. -/
theorem setAux_update {K : Graph n} (x : Bits n) (b : Pair n → Bool) {i : Pair n}
    (hi : i.1 ∈ K.edgeSet) (t : Bool) :
    setAux K x (Function.update b i t) = Function.update (setAux K x b) (Layer.aux, i) t := by
  funext z
  by_cases hz : z = (Layer.aux, i)
  · subst hz
    have hm : (Layer.aux, i) ∈ layerPos Layer.aux K := mem_layerPos.2 ⟨rfl, hi⟩
    simp [setAux, hm]
  · rw [Function.update_of_ne hz]
    unfold setAux
    split_ifs with hm
    · have h1 := (mem_layerPos.1 hm).1
      have h2 : z.2 ≠ i := by
        intro h
        apply hz
        obtain ⟨l, e⟩ := z
        dsimp only at h1 h
        rw [h1, h]
      rw [Function.update_of_ne h2]
    · rfl

/-- The support condition does not depend on the value of one bit of `K`. -/
theorem supp_update_iff {K : Graph n} {b : Pair n → Bool} {i : Pair n} (hi : i.1 ∈ K.edgeSet)
    (t t' : Bool) : Supp K (Function.update b i t) ↔ Supp K (Function.update b i t') := by
  have key : ∀ t : Bool, Supp K (Function.update b i t) ↔
      ∀ e, e ≠ i → b e = true → e.1 ∈ K.edgeSet := by
    intro t
    constructor
    · intro h e he hb
      exact h e (by rwa [Function.update_of_ne he])
    · intro h e hb
      by_cases he : e = i
      · rw [he]
        exact hi
      · exact h e he (by rwa [Function.update_of_ne he] at hb)
  rw [key t, key t']

/-- The weight on the subgraphs of `K` of one fibre: `X ↦ w (setAux K x X)`. -/
noncomputable def fibreWeight (K : Graph n) (w : Bits n → ℝ) (x : Bits n) (X : Graph n) : ℝ :=
  if X ≤ K then w (setAux K x (toBits X)) else 0

theorem fibreWeight_ofBits (K : Graph n) (w : Bits n → ℝ) (x : Bits n) (b : Pair n → Bool) :
    fibreWeight K w x (ofBits b) = if Supp K b then w (setAux K x b) else 0 := by
  unfold fibreWeight
  rw [toBits_ofBits]
  by_cases h : Supp K b
  · rw [ite_eq_left (ofBits_le_iff.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (ofBits_le_iff.1 h')), ite_eq_right h]

/-- **One-bit bounds on a fibre**: a weight with one-bit conditional bounds on the auxiliary
bits of `K` gives, on every fibre of these bits, a `CondBounded` weight on the subgraphs of
`K`. -/
theorem condBounded_fibreWeight {K : Graph n} {w : Bits n → ℝ} {lo hi : ℝ}
    (hw : CondBdd (↑(layerPos Layer.aux K) : Set (Layer × Pair n)) w lo hi) (x : Bits n) :
    CondBounded K (fibreWeight K w x) lo hi := by
  rw [condBounded_iff_condBdd]
  refine ⟨fun X hX => ite_eq_right hX, fun b => ?_, fun i hi b => ?_⟩
  · dsimp only
    rw [fibreWeight_ofBits]
    split_ifs
    · exact hw.1 _
    · exact le_rfl
  · have hi' : i.1 ∈ K.edgeSet := hi
    dsimp only
    rw [fibreWeight_ofBits, fibreWeight_ofBits, setAux_update x b hi', setAux_update x b hi']
    by_cases hs : Supp K (Function.update b i false)
    · have hs' : Supp K (Function.update b i true) := (supp_update_iff hi' false true).1 hs
      rw [ite_eq_left hs, ite_eq_left hs']
      exact hw.2 (Layer.aux, i) (mem_coe.2 (mem_layerPos.2 ⟨rfl, hi'⟩)) (setAux K x b)
    · have hs' : ¬ Supp K (Function.update b i true) :=
        fun h => hs ((supp_update_iff hi' false true).2 h)
      rw [ite_eq_right hs, ite_eq_right hs']
      simp

/-- **The graph of a fibre is `F xor X`**: on a pair of `K`, the graph of `setAux K x b` is the
symmetric difference of the graph of the outcome with these auxiliary bits cleared and the
graph of `b`. -/
theorem graphOf_setAux_adj {K : Graph n} (x : Bits n) (b : Pair n → Bool) {u v : Fin n}
    (huv : K.Adj u v) :
    (graphOf (setAux K x b)).Adj u v ↔
      (symmDiff (graphOf (setAux K x fun _ => false)) (ofBits b)).Adj u v := by
  have hd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := by simpa using K.ne_of_adj huv
  have hK : (⟨s(u, v), hd⟩ : Pair n).1 ∈ K.edgeSet := huv
  have hadj : ∀ c : Pair n → Bool, (ofBits c).Adj u v ↔ c ⟨s(u, v), hd⟩ = true :=
    fun c => mem_edgeSet_ofBits c ⟨s(u, v), hd⟩
  have e : ∀ c : Pair n → Bool, combine (setAux K x c) ⟨s(u, v), hd⟩ =
      xor (xor (c ⟨s(u, v), hd⟩) (x (Layer.mask, ⟨s(u, v), hd⟩) &&
        x (Layer.fair, ⟨s(u, v), hd⟩))) (x (Layer.rest, ⟨s(u, v), hd⟩)) := by
    intro c
    simp only [combine, setAux, mem_layerPos, hK, and_true, ite_true]
    simp
  rw [symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, SimpleGraph.sdiff_adj]
  unfold graphOf
  rw [hadj, hadj, hadj, e, e]
  generalize b ⟨s(u, v), hd⟩ = t₁
  generalize x (Layer.mask, ⟨s(u, v), hd⟩) = t₂
  generalize x (Layer.fair, ⟨s(u, v), hd⟩) = t₃
  generalize x (Layer.rest, ⟨s(u, v), hd⟩) = t₄
  cases t₁ <;> cases t₂ <;> cases t₃ <;> cases t₄ <;> decide

end FibreNames

open FibreNames in
/-- **`lem::success`, step S8 on one fibre** ("apply `prop::names` at these fixed data"): a
weight on the elementary outcomes whose auxiliary bits inside `W` are a reservoir gives, on
every fibre of these bits, a `CondBounded` weight on the subgraphs of the pairs inside `W`, and
the graph on `W` is `F xor X` for the fixed graph `F` of the fibre; hence the hypothesis
`NamesDecline` bounds the weight of a decline on the fibre. -/
theorem fibre_names_le {c : ℝ} {N₀ : ℕ} (hnames : NamesDecline c N₀) {N : ℕ} (hN : N₀ ≤ N)
    {W : Finset (Fin n)} {P : Cells n} (hres : Reservoir N W P) {w : Bits n → ℝ}
    (hw : CondBdd (↑(layerPos Layer.aux (crossBlock W W)) : Set (Layer × Pair n)) w
      ((dAux : ℝ) / (4 * N)) (4 * (dAux : ℝ) / N)) (x : Bits n) :
    fibreSum (layerPos Layer.aux (crossBlock W W))
        (fun y => w y * ({y | batches (graphOf y) W P N = none} : Set (Bits n)).indicator 1 y) x ≤
      Real.exp (-c * (N : ℝ) ^ ((2 : ℝ) / 3)) *
        fibreSum (layerPos Layer.aux (crossBlock W W)) w x := by
  have hP : ∀ C ∈ P, C ⊆ W := by
    intro C hC v hv
    rw [← hres.cover]
    exact mem_verts.2 ⟨C, hC, hv⟩
  have key := hnames N hN n W P (graphOf (setAux (crossBlock W W) x fun _ => false))
    (fibreWeight (crossBlock W W) w x) hres (condBounded_fibreWeight hw x)
  have e1 : ∑ X, fibreWeight (crossBlock W W) w x X =
      fibreSum (layerPos Layer.aux (crossBlock W W)) w x := by
    rw [fibreSum_eq_sum_bits, ← Equiv.sum_comp bitsEquiv.symm]
    exact sum_congr rfl fun b _ => fibreWeight_ofBits _ w x b
  have e2 : ∑ X, fibreWeight (crossBlock W W) w x X *
      (if batches (symmDiff (graphOf (setAux (crossBlock W W) x fun _ => false)) X) W P N = none
        then 1 else 0) =
      fibreSum (layerPos Layer.aux (crossBlock W W))
        (fun y => w y * ({y | batches (graphOf y) W P N = none} : Set (Bits n)).indicator 1 y)
        x := by
    rw [fibreSum_eq_sum_bits, ← Equiv.sum_comp bitsEquiv.symm]
    refine sum_congr rfl fun b _ => ?_
    rw [show (bitsEquiv.symm b : Graph n) = ofBits b from rfl]
    rw [fibreWeight_ofBits]
    by_cases hs : Supp (crossBlock W W) b
    · rw [ite_eq_left hs, ite_eq_left hs]
      have hb : batches (graphOf (setAux (crossBlock W W) x b)) W P N =
          batches (symmDiff (graphOf (setAux (crossBlock W W) x fun _ => false)) (ofBits b))
            W P N := by
        refine batches_congr N hP fun u hu v hv => ?_
        by_cases huv : u = v
        · subst huv
          exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
        · exact graphOf_setAux_adj x b (crossBlock_adj_iff.2 ⟨Or.inl ⟨hu, hv⟩, huv⟩)
      rw [← hb]
      congr 1
      by_cases hn : batches (graphOf (setAux (crossBlock W W) x b)) W P N = none
      · rw [ite_eq_left hn, Set.indicator_of_mem
          (show setAux (crossBlock W W) x b ∈ {y : Bits n | batches (graphOf y) W P N = none}
            from hn)]
        rfl
      · rw [ite_eq_right hn, Set.indicator_of_notMem
          (show setAux (crossBlock W W) x b ∉ {y : Bits n | batches (graphOf y) W P N = none}
            from hn)]
    · rw [ite_eq_right hs, ite_eq_right hs, zero_mul]
  rw [← e1, ← e2]
  exact key

end Anchors

end GraphLinear
