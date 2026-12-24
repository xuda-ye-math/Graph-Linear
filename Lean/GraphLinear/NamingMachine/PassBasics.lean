import GraphLinear.NamingMachine.SendLists
import GraphLinear.NamingMachine.Invariants

/-!
# Basic facts for the passes of the send

The frame `Frm` of a statement that allocates no array and pushes onto none (`wp_frm`, from the
syntax of the statement: `NoScope`, `Stmt.Pushes`, `Stmt.Assigns`, `Stmt.Writes`); the effect of
a store on a prefix of an array (`take_set_self`, `take_set_of_le`) and on a table of marks
(`ofFn_set`); the vertices of cells given as lists (`verts_toCells`); the rows of an edge list
(`length_rowsOf`, `lt_of_mem_rowsOf`, the offsets `off_succ_sub`); and the bound `2^r ≤ N` of a
prefix that does not decline (`two_pow_le_of_prefix`).
-/

namespace GraphLinear.NamingMachine.PassBasics

open Finset Input Structured Machine Routines GraphLinear.Refine
open scoped Classical

variable {w n : ℕ}

/-! ### Frames from the syntax -/

/-- The statement allocates no array. -/
def NoScope : Stmt → Prop
  | .scope _ _ _ => False
  | .seq s t => NoScope s ∧ NoScope t
  | .ite _ s t => NoScope s ∧ NoScope t
  | .loop _ s => NoScope s
  | _ => True

/-- A run of a statement that allocates no array keeps the length of every array it does not
push onto. -/
theorem length_eq {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ') (hs : NoScope s)
    {A : ℕ} (hA : ¬ s.Pushes A) : (σ'.arr A).length = (σ.arr A).length := by
  induction h with
  | store B i y σ _ =>
    simp only [Function.update_apply]
    split_ifs with hAB
    · subst hAB; simp
    · rfl
  | push B y σ _ _ =>
    simp only [Stmt.Pushes] at hA
    simp [Function.update_of_ne hA]
  | seq _ _ ih₁ ih₂ =>
    simp only [Stmt.Pushes, not_or] at hA
    simp only [NoScope] at hs
    rw [ih₂ hs.2 hA.2, ih₁ hs.1 hA.1]
  | iteT _ _ ih =>
    simp only [Stmt.Pushes, not_or] at hA
    simp only [NoScope] at hs
    exact ih hs.1 hA.1
  | iteF _ _ ih =>
    simp only [Stmt.Pushes, not_or] at hA
    simp only [NoScope] at hs
    exact ih hs.2 hA.2
  | loopT _ _ _ ih₁ ih₂ => rw [ih₂ hs hA, ih₁ hs hA]
  | scope => simp [NoScope] at hs
  | _ => rfl

/-- **The frame of a pass from its syntax.** A statement that allocates no array, pushes onto
none, reads no input, prints nothing and does not move the tape keeps the frame `Frm` of the
variables it assigns and the arrays it writes. -/
theorem wp_frm {s : Stmt} {Q : ℕ → HState → Prop} {σ : HState} {V As : ℕ → Prop}
    (h : WP w s Q σ) (hs : NoScope s) (hp : ∀ A, ¬ s.Pushes A)
    (hV : ∀ x, s.Assigns x → V x) (hA : ∀ B, s.Writes B → As B) (hr : ¬ s.Reads)
    (hpr : ¬ s.Prints) (hm : ¬ s.Moves) :
    WP w s (fun c τ => Q c τ ∧ Frm V As σ τ) σ := by
  obtain ⟨c, σ', he, hq⟩ := h
  have hf := he.frame
  refine ⟨c, σ', he, hq, ⟨⟨fun x hx => hf.var x fun h' => hx (hV x h'),
    fun B hB => hf.arr B fun h' => hB (hA B h'), by rw [hf.live]; rfl,
    by rw [he.used_eq fun A _ => hp A]; rfl, hf.out hpr, (hf.tape hm).1, (hf.tape hm).2⟩,
    hf.inp hr, fun B => length_eq he hs (hp B)⟩⟩

/-! ### Stores -/

theorem take_set_self {l : List ℕ} {i : ℕ} (hi : i < l.length) (a : ℕ) :
    (l.set i a).take (i + 1) = l.take i ++ [a] := by
  refine List.ext_getElem (by simp; omega) fun k h₁ h₂ => ?_
  simp only [List.length_take, List.length_set] at h₁
  rw [List.getElem_take, List.getElem_set]
  split_ifs with hk
  · subst hk
    rw [List.getElem_append_right (by simp)]
    simp
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take]

theorem take_set_of_le {l : List ℕ} {i k : ℕ} (hk : k ≤ i) (a : ℕ) :
    (l.set i a).take k = l.take k := by
  rw [List.take_set, List.set_eq_of_length_le (by simp; omega)]

theorem ofFn_set (f : Fin n → ℕ) (x : Fin n) (a : ℕ) :
    (List.ofFn f).set x.val a = List.ofFn (Function.update f x a) := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn]
  split_ifs with hk
  · have : (⟨k, by simpa using h₂⟩ : Fin n) = x := Fin.ext hk.symm
    rw [this, Function.update_self]
  · rw [Function.update_of_ne (fun e => hk (by rw [← e]))]

/-! ### Cells as lists -/

theorem verts_toCells (L : CellsL n) : Naming.verts (toCells L) = L.flatten.toFinset := by
  ext x
  rw [Naming.mem_verts, List.mem_toFinset, List.mem_flatten]
  simp only [toCells, List.mem_map]
  constructor
  · rintro ⟨C, ⟨l, hl, rfl⟩, hx⟩
    exact ⟨l, hl, List.mem_toFinset.1 hx⟩
  · rintro ⟨l, hl, hx⟩
    exact ⟨_, ⟨l, hl, rfl⟩, List.mem_toFinset.2 hx⟩

/-! ### Rows of an edge list -/

theorem length_rowsOf {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (x : Fin n) : (rowsOf es x.val).length = deg X x := by
  have h := Incidence.isNeighbourRows_rowsOf hes x
  rw [rowsOf, ← Incidence.map_val_rowsOf es x, List.length_map,
    ← List.toFinset_card_of_nodup h.1,
    show (Incidence.rowsOf es x).toFinset = nbrs X x from Finset.ext fun u => by simp [h.2]]
  rfl

theorem lt_of_mem_rowsOf {es : List (Fin n × Fin n)} {x y : ℕ} (hy : y ∈ rowsOf es x) :
    y < n := by
  rw [rowsOf, Incidence.mem_row, Incidence.mem_half] at hy
  obtain ⟨e, he, h⟩ := hy
  simp only [Incidence.vals, List.mem_map] at he
  obtain ⟨f, -, rfl⟩ := he
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [f.2.2, f.1.2]

theorem deg_half_eq {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (x : Fin n) : Incidence.deg (Incidence.half (Incidence.vals es)) x.val = deg X x :=
  length_rowsOf hes x

/-- The entries of the incidence lists are vertices. -/
theorem fst_lt_of_mem_half {es : List (Fin n × Fin n)} {p : ℕ × ℕ}
    (hp : p ∈ Incidence.half (Incidence.vals es)) : p.1 < n := by
  rw [Incidence.half, List.mem_flatMap] at hp
  obtain ⟨e, he, hp⟩ := hp
  simp only [Incidence.vals, List.mem_map] at he
  obtain ⟨f, -, rfl⟩ := he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  exacts [f.1.2, f.2.2]

theorem length_half {es : List (Fin n × Fin n)} :
    (Incidence.half (Incidence.vals es)).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [Incidence.half, Incidence.vals, List.map_cons, List.flatMap_cons,
      List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- The offsets of the incidence lists of an edge list. -/
theorem off_succ_sub {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (x : Fin n) :
    Incidence.off (Incidence.half (Incidence.vals es)) (x.val + 1) -
      Incidence.off (Incidence.half (Incidence.vals es)) x.val = deg X x := by
  rw [Incidence.off_succ, deg_half_eq hes x]
  omega

theorem off_succ_le {es : List (Fin n × Fin n)} {x : ℕ} (hx : x < n) :
    Incidence.off (Incidence.half (Incidence.vals es)) (x + 1) ≤ 2 * es.length := by
  rw [← length_half]
  exact Incidence.off_le_length (fun p hp => fst_lt_of_mem_half hp) (by omega)

/-! ### The prefix -/

/-- A prefix that does not decline has `2^r ≤ N`. -/
theorem two_pow_le_of_prefix {N h r : ℕ} {Q S : Naming.Cells n}
    (hS : Naming.prefixCells N h r Q = some S) : 2 ^ r ≤ N := by
  unfold Naming.prefixCells at hS
  split_ifs at hS with hP
  obtain ⟨⟨h0, h1, h2⟩, -⟩ := hP
  have hN : N ≠ 0 := by
    rintro rfl
    simp at h2
    omega
  calc 2 ^ r ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ N := Nat.pow_log_le_self 2 hN

end GraphLinear.NamingMachine.PassBasics
