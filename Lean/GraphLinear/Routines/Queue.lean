import GraphLinear.Structured.Arrays

/-!
# Queues on arrays

A first-in first-out queue held in an array `A` of a fixed capacity `cap`, with its read pointer
in the variable `hd` and its write pointer in the variable `tl`; a variable `one` holds `1`.
`QueueAt A hd tl cap d l σ` says that the elements `d` have been dequeued and `l` is the current
content: the first `|d| + |l|` cells of `A` hold `d ++ l`, the read pointer is `|d|` and the write
pointer is `|d| + |l|`. The list `d ++ l` is the history of all enqueued elements, in order.

* `enq A tl one x` appends the value of `x` (`QueueAt.enq`, `wp_enq`, two operations), as long as
  `|d| + |l| < cap`; when every element is enqueued at most once and all elements are below
  `cap`, this always holds (`length_add_lt_of_nodup`), so an array of `n` cells suffices for a
  queue of vertices of a graph on `[n]` in which every vertex is enqueued at most once.
* `deq A hd one x` removes the first element into `x` (`QueueAt.deq`, `wp_deq`, two
  operations).
* The comparison `hd < tl` tests whether the queue is nonempty (`QueueAt.lt_iff`).
-/

namespace GraphLinear.Routines

open Structured Machine

variable {w : ℕ}

/-- Append the value of the variable `x` to the queue in `A` with write pointer `tl`; the
variable `one` holds `1`. -/
def enq (A tl one x : ℕ) : Stmt := .seq (.store A tl x) (.alu .add tl tl one)

/-- Remove the first element of the queue in `A` with read pointer `hd` into the variable `x`;
the variable `one` holds `1`. -/
def deq (A hd one x : ℕ) : Stmt := .seq (.load x A hd) (.alu .add hd hd one)

/-- The array `A` of `cap` cells with read pointer `hd` and write pointer `tl` holds a queue
whose dequeued elements are `d` and whose content is `l`. -/
structure QueueAt (A hd tl cap : ℕ) (d l : List ℕ) (σ : HState) : Prop where
  length_eq : (σ.arr A).length = cap
  var_hd : σ.var hd = d.length
  var_tl : σ.var tl = d.length + l.length
  take_eq : (σ.arr A).take (d.length + l.length) = d ++ l

namespace QueueAt

variable {A hd tl cap : ℕ} {d l : List ℕ} {σ σ' : HState}

/-- The queue depends only on the array and the two pointers. -/
theorem of_eq (h : QueueAt A hd tl cap d l σ) (hA : σ'.arr A = σ.arr A)
    (hh : σ'.var hd = σ.var hd) (ht : σ'.var tl = σ.var tl) : QueueAt A hd tl cap d l σ' :=
  ⟨hA ▸ h.length_eq, hh ▸ h.var_hd, ht ▸ h.var_tl, hA ▸ h.take_eq⟩

theorem setVar (h : QueueAt A hd tl cap d l σ) {y : ℕ} (hyh : y ≠ hd) (hyt : y ≠ tl) (v : ℕ) :
    QueueAt A hd tl cap d l (σ.setVar y v) :=
  h.of_eq rfl (by simp [Ne.symm hyh]) (by simp [Ne.symm hyt])

theorem setArr (h : QueueAt A hd tl cap d l σ) {B : ℕ} (hB : B ≠ A) (L : List ℕ) :
    QueueAt A hd tl cap d l (σ.setArr B L) :=
  h.of_eq (by simp [Ne.symm hB]) rfl rfl

/-- The queue fits into its array. -/
theorem length_le (h : QueueAt A hd tl cap d l σ) : d.length + l.length ≤ cap := by
  have := congrArg List.length h.take_eq
  rw [List.length_take, List.length_append, h.length_eq] at this
  omega

/-- The read pointer is below the write pointer exactly when the queue is nonempty. -/
theorem lt_iff (_h : QueueAt A hd tl cap d l σ) : d.length < d.length + l.length ↔ l ≠ [] := by
  rw [Nat.lt_add_right_iff_pos, List.length_pos_iff]

/-- An array with both pointers at zero holds the empty queue. -/
theorem empty (hA : (σ.arr A).length = cap) (hh : σ.var hd = 0) (ht : σ.var tl = 0) :
    QueueAt A hd tl cap [] [] σ :=
  ⟨hA, hh, ht, by simp⟩

/-- **Enqueueing.** Writing `v` at the write pointer and advancing it appends `v`. -/
theorem enq (h : QueueAt A hd tl cap d l σ) (hht : hd ≠ tl) (hc : d.length + l.length < cap)
    (v : ℕ) :
    QueueAt A hd tl cap d (l ++ [v])
      ((σ.setArr A ((σ.arr A).set (d.length + l.length) v)).setVar tl
        (d.length + l.length + 1)) where
  length_eq := by simp [h.length_eq]
  var_hd := by simp [hht, h.var_hd]
  var_tl := by simp; omega
  take_eq := by
    have hlt : d.length + l.length < (σ.arr A).length := h.length_eq ▸ hc
    simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte, List.length_append,
      List.length_singleton, ← Nat.add_assoc, List.take_add_one, List.getElem?_set_self hlt,
      Option.toList_some, List.take_set_of_le le_rfl, h.take_eq, List.append_assoc]

/-- **Dequeueing.** Advancing the read pointer moves the first element of the content to the
dequeued elements. -/
theorem deq {v : ℕ} (h : QueueAt A hd tl cap d (v :: l) σ) (hht : hd ≠ tl) :
    QueueAt A hd tl cap (d ++ [v]) l (σ.setVar hd (d.length + 1)) where
  length_eq := h.length_eq
  var_hd := by simp
  var_tl := by simp [Ne.symm hht, h.var_tl]; omega
  take_eq := by
    have := h.take_eq
    simp only [List.length_cons] at this
    simp only [HState.setVar_arr, List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append]
    rw [show d.length + 1 + l.length = d.length + (l.length + 1) by omega, this]

/-- The first element of the content is at the read pointer. -/
theorem getElem_hd {v : ℕ} (h : QueueAt A hd tl cap d (v :: l) σ) :
    d.length < (σ.arr A).length ∧ (σ.arr A)[d.length]?.getD 0 = v := by
  have ht := h.take_eq
  have hle := h.length_le
  simp only [List.length_cons] at hle
  have hlt : d.length < (σ.arr A).length := by rw [h.length_eq]; omega
  refine ⟨hlt, ?_⟩
  have := congrArg (·[d.length]?) ht
  simp only [List.getElem?_take, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.length_cons, show d.length < d.length + (l.length + 1) by omega, ↓reduceIte] at this
  simp [this]

end QueueAt

/-- A history without repetitions of elements below `n` leaves room for one more element below
`n` that is not in it. -/
theorem length_add_lt_of_nodup {d l : List ℕ} {n x : ℕ} (hnd : (d ++ l).Nodup)
    (hlt : ∀ y ∈ d ++ l, y < n) (hx : x < n) (hxn : x ∉ d ++ l) : d.length + l.length < n := by
  have hsub : (x :: (d ++ l)).Subperm (List.range n) := by
    refine (List.nodup_cons.2 ⟨hxn, hnd⟩).subperm fun y hy => ?_
    rw [List.mem_range]
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hx, hlt y hy]
  have := hsub.length_le
  simp only [List.length_cons, List.length_append, List.length_range] at this
  omega

variable {A hd tl cap one x : ℕ} {d l : List ℕ} {Q : ℕ → HState → Prop} {σ : HState}

/-- **Rule of `enq`.** -/
theorem wp_enq (hq : QueueAt A hd tl cap d l σ) (hc : d.length + l.length < cap)
    (h1 : σ.var one = 1) (hw : d.length + l.length + 1 < 2 ^ w)
    (hQ : Q 2 ((σ.setArr A ((σ.arr A).set (d.length + l.length) (σ.var x))).setVar tl
      (d.length + l.length + 1))) :
    WP w (enq A tl one x) Q σ := by
  have hlt : d.length + l.length < (σ.arr A).length := hq.length_eq ▸ hc
  simp only [enq, wp_seq, wp_store, wp_alu, AluOp.eval, HState.setArr_var, hq.var_tl, h1]
  exact ⟨hlt, hw, hQ⟩

/-- **Rule of `deq`.** -/
theorem wp_deq {v : ℕ} (hq : QueueAt A hd tl cap d (v :: l) σ) (hxh : x ≠ hd) (hxo : x ≠ one)
    (h1 : σ.var one = 1) (hw : d.length + 1 < 2 ^ w)
    (hQ : Q 2 ((σ.setVar x v).setVar hd (d.length + 1))) :
    WP w (deq A hd one x) Q σ := by
  obtain ⟨hlt, hv⟩ := hq.getElem_hd
  simp only [deq, wp_seq, wp_load, wp_alu, AluOp.eval, HState.setVar_apply, hq.var_hd,
    Ne.symm hxh, Ne.symm hxo, ↓reduceIte, h1, hv]
  exact ⟨hlt, hw, hQ⟩

end GraphLinear.Routines
