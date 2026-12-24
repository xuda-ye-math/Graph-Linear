import GraphLinear.Necklace.Dihedral

/-!
# Consecutive elements of cyclic sequences

The cycles of records lem::necklaces are cyclic sequences of vertices. `Follows c a b` says that
`b` comes right after `a` on the cyclic sequence `c`, and `CycAdj c a b` that `a` and `b` are
consecutive in one order or the other. Rotations and reversals keep `CycAdj`
(`cycAdj_of_dihedralEquiv`), and on a sequence without repetition of length at least `3` every
element has exactly two neighbours. Hence two such sequences that start with the same two
elements and whose consecutive pairs agree are equal (`eq_of_follows`): the cyclic readings of
a cycle are its rotations and reflections.
-/

namespace GraphLinear.Necklace

variable {α : Type*}

/-- `b` comes right after `a` on the cyclic sequence `c`. -/
def Follows (c : List α) (a b : α) : Prop :=
  ∃ i, c[i]? = some a ∧ c[(i + 1) % c.length]? = some b

/-- `a` and `b` are consecutive on the cyclic sequence `c`, in one order or the other. -/
def CycAdj (c : List α) (a b : α) : Prop := Follows c a b ∨ Follows c b a

theorem cycAdj_comm {c : List α} {a b : α} : CycAdj c a b ↔ CycAdj c b a := Or.comm

theorem mem_zip_rotate_iff {c : List α} {a b : α} :
    (a, b) ∈ c.zip (c.rotate 1) ↔ Follows c a b := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hi
    have hlt : i < c.length := (List.getElem?_eq_some_iff.1 h1).1
    rw [List.getElem?_rotate hlt] at h2
    exact ⟨i, h1, h2⟩
  · rintro ⟨i, h1, h2⟩
    have hlt : i < c.length := (List.getElem?_eq_some_iff.1 h1).1
    refine ⟨i, List.getElem?_zip_eq_some.2 ⟨h1, ?_⟩⟩
    rw [List.getElem?_rotate hlt]
    exact h2

theorem Follows.mem_left {c : List α} {a b : α} (h : Follows c a b) : a ∈ c := by
  obtain ⟨i, h1, -⟩ := h
  exact List.mem_iff_getElem?.2 ⟨i, h1⟩

theorem Follows.mem_right {c : List α} {a b : α} (h : Follows c a b) : b ∈ c := by
  obtain ⟨i, -, h2⟩ := h
  exact List.mem_iff_getElem?.2 ⟨_, h2⟩

theorem CycAdj.mem_left {c : List α} {a b : α} (h : CycAdj c a b) : a ∈ c :=
  h.elim Follows.mem_left Follows.mem_right

theorem succ_mod_eq {i n : ℕ} (h : i < n) : (i + 1) % n = if i + 1 < n then i + 1 else 0 := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [show i + 1 = n by omega, Nat.mod_self]

theorem follows_rotate_of {c : List α} {k : ℕ} {a b : α} (h : Follows (c.rotate k) a b) :
    Follows c a b := by
  obtain ⟨i, h1, h2⟩ := h
  have hlt : i < c.length := by
    have := (List.getElem?_eq_some_iff.1 h1).1
    rwa [List.length_rotate] at this
  rw [List.length_rotate] at h2
  rw [List.getElem?_rotate hlt] at h1
  rw [List.getElem?_rotate (Nat.mod_lt _ (by omega))] at h2
  refine ⟨(i + k) % c.length, h1, ?_⟩
  rw [Nat.mod_add_mod, show i + k + 1 = i + 1 + k by omega, ← Nat.mod_add_mod]
  exact h2

theorem follows_rotate_iff {c : List α} {k : ℕ} {a b : α} :
    Follows (c.rotate k) a b ↔ Follows c a b := by
  refine ⟨follows_rotate_of, fun h => ?_⟩
  rcases Nat.eq_zero_or_pos c.length with h0 | hpos
  · obtain ⟨i, h1, -⟩ := h
    rw [List.length_eq_zero_iff.1 h0] at h1
    simp at h1
  · refine follows_rotate_of (k := c.length * k - k) ?_
    rw [List.rotate_rotate, show k + (c.length * k - k) = c.length * k by
      have : k ≤ c.length * k := Nat.le_mul_of_pos_left k hpos
      omega, List.rotate_length_mul]
    exact h

theorem follows_reverse_of {c : List α} {a b : α} (h : Follows c.reverse a b) :
    Follows c b a := by
  obtain ⟨i, h1, h2⟩ := h
  have hlt : i < c.length := by
    have := (List.getElem?_eq_some_iff.1 h1).1
    rwa [List.length_reverse] at this
  rw [List.length_reverse, succ_mod_eq hlt] at h2
  rw [List.getElem?_reverse hlt] at h1
  split_ifs at h2 with h3
  · rw [List.getElem?_reverse h3] at h2
    refine ⟨c.length - 1 - (i + 1), h2, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega), show c.length - 1 - (i + 1) + 1 = c.length - 1 - i by omega]
    exact h1
  · rw [List.getElem?_reverse (by omega)] at h2
    refine ⟨c.length - 1 - 0, h2, ?_⟩
    rw [show c.length - 1 - 0 + 1 = c.length by omega, Nat.mod_self]
    rw [show c.length - 1 - i = 0 by omega] at h1
    exact h1

theorem follows_reverse_iff {c : List α} {a b : α} : Follows c.reverse a b ↔ Follows c b a := by
  refine ⟨follows_reverse_of, fun h => ?_⟩
  rw [← List.reverse_reverse c] at h
  exact follows_reverse_of h

theorem cycAdj_rotate_iff {c : List α} {k : ℕ} {a b : α} :
    CycAdj (c.rotate k) a b ↔ CycAdj c a b := by
  simp only [CycAdj, follows_rotate_iff]

theorem cycAdj_reverse_iff {c : List α} {a b : α} : CycAdj c.reverse a b ↔ CycAdj c a b := by
  simp only [CycAdj, follows_reverse_iff, or_comm]

/-- Rotations and reversals keep the consecutive pairs. -/
theorem cycAdj_of_dihedralEquiv {c c' : List α} (h : DihedralEquiv c c') {a b : α} :
    CycAdj c' a b ↔ CycAdj c a b := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact cycAdj_rotate_iff
  · rw [cycAdj_rotate_iff, cycAdj_reverse_iff]

theorem follows_map_iff {β : Type*} {f : α → β} (hf : Function.Injective f) {c : List α}
    {a b : α} : Follows (c.map f) (f a) (f b) ↔ Follows c a b := by
  simp only [Follows, List.getElem?_map, List.length_map, Option.map_eq_some_iff,
    hf.eq_iff, exists_eq_right]

theorem cycAdj_map_iff {β : Type*} {f : α → β} (hf : Function.Injective f) {c : List α}
    {a b : α} : CycAdj (c.map f) (f a) (f b) ↔ CycAdj c a b := by
  simp only [CycAdj, follows_map_iff hf]

theorem DihedralEquiv.map {β : Type*} (f : α → β) {c c' : List α} (h : DihedralEquiv c c') :
    DihedralEquiv (c.map f) (c'.map f) := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact ⟨i, Or.inl (List.map_rotate f c i)⟩
  · exact ⟨i, Or.inr (by rw [List.map_rotate, List.map_reverse])⟩

theorem DihedralEquiv.mem_iff {c c' : List α} (h : DihedralEquiv c c') {a : α} :
    a ∈ c' ↔ a ∈ c := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact List.mem_rotate
  · rw [List.mem_rotate, List.mem_reverse]

theorem DihedralEquiv.perm {c c' : List α} (h : DihedralEquiv c c') : c'.Perm c := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact List.rotate_perm c i
  · exact (List.rotate_perm _ i).trans (List.reverse_perm c)

/-! ### Neighbours on sequences without repetition -/

theorem idx_eq_of_nodup {l : List α} (hl : l.Nodup) {i j : ℕ} {a : α} (hi : l[i]? = some a)
    (hj : l[j]? = some a) : i = j := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj', hj''⟩ := List.getElem?_eq_some_iff.1 hj
  exact (hl.getElem_inj_iff).1 hj''.symm

theorem Follows.right_unique {c : List α} (hc : c.Nodup) {a b b' : α} (h : Follows c a b)
    (h' : Follows c a b') : b = b' := by
  obtain ⟨i, h1, h2⟩ := h
  obtain ⟨j, h1', h2'⟩ := h'
  rw [idx_eq_of_nodup hc h1 h1'] at h2
  rw [h2] at h2'
  exact Option.some.inj h2'

theorem Follows.left_unique {c : List α} (hc : c.Nodup) {a a' b : α} (h : Follows c a b)
    (h' : Follows c a' b) : a = a' := by
  obtain ⟨i, h1, h2⟩ := h
  obtain ⟨j, h1', h2'⟩ := h'
  have hi : i < c.length := (List.getElem?_eq_some_iff.1 h1).1
  have hj : j < c.length := (List.getElem?_eq_some_iff.1 h1').1
  have e := idx_eq_of_nodup hc h2 h2'
  rw [succ_mod_eq hi, succ_mod_eq hj] at e
  have hij : i = j := by split_ifs at e <;> omega
  rw [hij] at h1
  rw [h1] at h1'
  exact Option.some.inj h1'

theorem follows_getElem? {c : List α} {i : ℕ} {a b : α} (h1 : c[i]? = some a)
    (h2 : c[(i + 1) % c.length]? = some b) : Follows c a b := ⟨i, h1, h2⟩

/-- On a sequence without repetition, the neighbours of `a` are what follows it and what it
follows. -/
theorem cycAdj_iff_of_follows {c : List α} (hc : c.Nodup) {a s p : α} (hs : Follows c a s)
    (hp : Follows c p a) {b : α} : CycAdj c a b ↔ b = s ∨ b = p := by
  constructor
  · rintro (h | h)
    · exact Or.inl (h.right_unique hc hs)
    · exact Or.inr (h.left_unique hc hp)
  · rintro (rfl | rfl)
    · exact Or.inl hs
    · exact Or.inr hp

theorem getElem?_succ {c : List α} {i : ℕ} (h : i + 1 < c.length) :
    c[(i + 1) % c.length]? = c[i + 1]? := by
  rw [Nat.mod_eq_of_lt h]

/-- Two sequences without repetition of length at least `3` that start with the same two elements
and whose consecutive pairs from the first agree with those of the second are equal. -/
theorem eq_of_follows {c d : List α} (hc : c.Nodup) (hd : d.Nodup) (hc3 : 3 ≤ c.length)
    (hd3 : 3 ≤ d.length) (h0 : c[0]? = d[0]?) (h1 : c[1]? = d[1]?)
    (hadj : ∀ a ∈ c, ∀ b, Follows d a b → CycAdj c a b) : c = d := by
  -- neighbours in `c` of an interior element
  have hnb : ∀ k (hk : k + 2 < c.length) b, CycAdj c c[k + 1] b → b = c[k + 2] ∨ b = c[k] := by
    intro k hk b hb
    refine (cycAdj_iff_of_follows hc (follows_getElem? (i := k + 1) (by simp)
      (by rw [getElem?_succ (by omega)]; simp)) (follows_getElem? (i := k) (by simp)
      (by rw [getElem?_succ (by omega)]; simp))).1 hb
  have key : ∀ k, k < c.length → k < d.length → c[k]? = d[k]? := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hkc hkd
      match k, ih, hkc, hkd with
      | 0, _, _, _ => exact h0
      | 1, _, _, _ => exact h1
      | k + 2, ih, hkc, hkd =>
        have e1 := ih (k + 1) (by omega) (by omega) (by omega)
        have e0 := ih k (by omega) (by omega) (by omega)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at e1 e0
        have hf : Follows d c[k + 1] d[k + 2] := follows_getElem? (i := k + 1)
          (by rw [List.getElem?_eq_getElem (by omega), ← Option.some.inj e1])
          (by rw [getElem?_succ (by omega)]; simp)
        rcases hnb k (by omega) _ (hadj _ (List.getElem_mem _) _ hf) with h | h
        · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), h]
        · exfalso
          rw [Option.some.inj e0] at h
          have := (hd.getElem_inj_iff).1 h
          omega
  have hlen : c.length = d.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · -- `d` is longer: the element of `d` after `c[n - 1]` repeats `d[0]` or `d[n - 2]`
      have e := key (c.length - 1) (by omega) (by omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at e
      have hf : Follows d c[c.length - 1] d[c.length] := follows_getElem? (i := c.length - 1)
        (by rw [List.getElem?_eq_getElem (by omega), ← Option.some.inj e])
        (by rw [show c.length - 1 + 1 = c.length by omega, Nat.mod_eq_of_lt hlt]; simp)
      have hs : Follows c c[c.length - 1] c[0] := follows_getElem? (i := c.length - 1)
        (by simp) (by rw [show c.length - 1 + 1 = c.length by omega, Nat.mod_self]; simp)
      have hp : Follows c c[c.length - 2] c[c.length - 1] := follows_getElem?
        (i := c.length - 2) (by simp)
        (by rw [show c.length - 2 + 1 = c.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]; simp)
      rcases (cycAdj_iff_of_follows hc hs hp).1 (hadj _ (List.getElem_mem _) _ hf) with h | h
      · have e0 := key 0 (by omega) (by omega)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at e0
        rw [Option.some.inj e0] at h
        have := (hd.getElem_inj_iff).1 h
        omega
      · have e2 := key (c.length - 2) (by omega) (by omega)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at e2
        rw [Option.some.inj e2] at h
        have := (hd.getElem_inj_iff).1 h
        omega
    · -- `c` is longer: in `d` the element `d[0]` follows `d[m - 1] = c[m - 1]`
      have e := key (d.length - 1) (by omega) (by omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at e
      have e0 := key 0 (by omega) (by omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at e0
      have hf : Follows d c[d.length - 1] c[0] := follows_getElem? (i := d.length - 1)
        (by rw [List.getElem?_eq_getElem (by omega), ← Option.some.inj e])
        (by rw [show d.length - 1 + 1 = d.length by omega, Nat.mod_self,
              List.getElem?_eq_getElem (by omega), ← Option.some.inj e0])
      have hs : Follows c c[d.length - 1] c[d.length] := follows_getElem? (i := d.length - 1)
        (by simp)
        (by rw [show d.length - 1 + 1 = d.length by omega, Nat.mod_eq_of_lt hlt]; simp)
      have hp : Follows c c[d.length - 2] c[d.length - 1] := follows_getElem?
        (i := d.length - 2) (by simp)
        (by rw [show d.length - 2 + 1 = d.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]; simp)
      rcases (cycAdj_iff_of_follows hc hs hp).1 (hadj _ (List.getElem_mem _) _ hf) with h | h
      · have := (hc.getElem_inj_iff).1 h
        omega
      · have := (hc.getElem_inj_iff).1 h
        omega
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < c.length
  · exact key k hk (by omega)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end GraphLinear.Necklace
