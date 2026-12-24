import GraphLinear.Relations.Gadget

/-!
# The pairs of slots joined in the gadget

The edges of the gadget `Relations.gadget K X` of a coloured structure with colours below `K`
(`model lem::relations`) as a list of pairs of slot numbers, every edge once and with the
smaller slot first. With `B = blockSize K`, the block of the constructed point with index `q`
contributes `blockPairs u B c q`:

* its pendant edges `(q B, q B + s)` for `1 ≤ s ≤ c q`, where `c q` is the number of leaves of
  the point (`leafPairs`);
* the two core edges that end in `q` when `q` is an intermediate point: for the first
  intermediate `q = u + 3 t + 1` of the pair `t = x u + y` the edges from the pair point
  `q - 1` and from the original vertex `x`, for the second intermediate `q = u + 3 t + 2` the
  edges from the pair point `q - 2` and from `y` (`arcPairs`).

`corePairs u B c` concatenates the blocks in the order of the indices. When every point has
fewer leaves than the block size, the pairs are distinct (`nodup_corePairs`), have their
smaller slot first and lie below `coreCount u * B` (`lt_of_mem_corePairs`), and membership is
explicit in terms of quotients and remainders by `B` (`mem_corePairs`). `corePairs_eq` writes
the list as the leaves of the original vertices followed by the pairs of every ordered pair
(`pairBlock`), the order in which the word RAM produces it.
-/

namespace GraphLinear.Routines.Local

open Relations

variable {u : ℕ}

/-! ### Slots as multiples of the block size -/

theorem eq_mul_add_iff {B r : ℕ} (hr : r < B) (i p : ℕ) :
    i = p * B + r ↔ i / B = p ∧ i % B = r := by
  have hB : 0 < B := by omega
  constructor
  · rintro rfl
    exact ⟨by rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hr, Nat.add_zero],
      by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  · rintro ⟨rfl, rfl⟩
    exact (Nat.div_add_mod' i B).symm

theorem eq_mul_iff {B : ℕ} (hB : 0 < B) (i p : ℕ) : i = p * B ↔ i / B = p ∧ i % B = 0 := by
  simpa using eq_mul_add_iff hB i p

/-! ### The pairs of one block -/

/-- The pendant edges of the point with index `p`: from its slot `p * B` to the next `c`
slots. -/
def leafPairs (B p c : ℕ) : List (ℕ × ℕ) :=
  (List.range c).map fun s => (p * B, p * B + (s + 1))

/-- The core edges that end in the point with index `q`: none unless `q` is an intermediate
point, and then the edges from its pair point and from its original vertex. -/
def arcPairs (u B q : ℕ) : List (ℕ × ℕ) :=
  if u ≤ q ∧ (q - u) % 3 = 1 then [((q - 1) * B, q * B), ((q - u) / 3 / u * B, q * B)]
  else if u ≤ q ∧ (q - u) % 3 = 2 then [((q - 2) * B, q * B), ((q - u) / 3 % u * B, q * B)]
  else []

/-- The pairs of the block of the point with index `q`, which has `c q` leaves. -/
def blockPairs (u B : ℕ) (c : ℕ → ℕ) (q : ℕ) : List (ℕ × ℕ) :=
  leafPairs B q (c q) ++ arcPairs u B q

/-- The pairs of all blocks, in the order of the indices of the constructed points. -/
def corePairs (u B : ℕ) (c : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range (coreCount u)).flatMap (blockPairs u B c)

@[simp] theorem length_leafPairs (B p c : ℕ) : (leafPairs B p c).length = c := by
  simp [leafPairs]

theorem length_arcPairs_le (u B q : ℕ) : (arcPairs u B q).length ≤ 2 := by
  unfold arcPairs
  split_ifs <;> simp

theorem mem_leafPairs {B p c i j : ℕ} (hc : c < B) :
    (i, j) ∈ leafPairs B p c ↔
      i / B = p ∧ i % B = 0 ∧ j / B = p ∧ 1 ≤ j % B ∧ j % B ≤ c := by
  simp only [leafPairs, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨s, hs, hi, hj⟩
    have h1 := (eq_mul_iff (by omega) i p).1 hi.symm
    have h2 := (eq_mul_add_iff (show s + 1 < B by omega) j p).1 hj.symm
    exact ⟨h1.1, h1.2, h2.1, by omega, by omega⟩
  · rintro ⟨hi, hi', hj, hj1, hj2⟩
    refine ⟨j % B - 1, by omega, ((eq_mul_iff (by omega) i p).2 ⟨hi, hi'⟩).symm, ?_⟩
    rw [show j % B - 1 + 1 = j % B by omega, ← hj]
    exact Nat.div_add_mod' j B

theorem mem_arcPairs {B q i j : ℕ} (hB : 0 < B) :
    (i, j) ∈ arcPairs u B q ↔ i % B = 0 ∧ j % B = 0 ∧ j / B = q ∧ u ≤ q ∧
      (((q - u) % 3 = 1 ∧ (i / B = q - 1 ∨ i / B = (q - u) / 3 / u)) ∨
        ((q - u) % 3 = 2 ∧ (i / B = q - 2 ∨ i / B = (q - u) / 3 % u))) := by
  have e := fun p => eq_mul_iff hB i p
  have e' := eq_mul_iff hB j q
  unfold arcPairs
  split_ifs with h1 h2
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, e, e']
    constructor
    · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
      · exact ⟨hi.2, hj.2, hj.1, h1.1, Or.inl ⟨h1.2, Or.inl hi.1⟩⟩
      · exact ⟨hi.2, hj.2, hj.1, h1.1, Or.inl ⟨h1.2, Or.inr hi.1⟩⟩
    · rintro ⟨hi, hj, hq, -, ⟨-, h | h⟩ | ⟨h, -⟩⟩
      · exact Or.inl ⟨⟨h, hi⟩, hq, hj⟩
      · exact Or.inr ⟨⟨h, hi⟩, hq, hj⟩
      · omega
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, e, e']
    constructor
    · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
      · exact ⟨hi.2, hj.2, hj.1, h2.1, Or.inr ⟨h2.2, Or.inl hi.1⟩⟩
      · exact ⟨hi.2, hj.2, hj.1, h2.1, Or.inr ⟨h2.2, Or.inr hi.1⟩⟩
    · rintro ⟨hi, hj, hq, -, ⟨h, -⟩ | ⟨-, h | h⟩⟩
      · omega
      · exact Or.inl ⟨⟨h, hi⟩, hq, hj⟩
      · exact Or.inr ⟨⟨h, hi⟩, hq, hj⟩
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨-, -, -, hq, ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact h1 ⟨hq, h⟩
    · exact h2 ⟨hq, h⟩

/-- Every pair of the block of `q` ends in the block of `q`. -/
theorem snd_div_of_mem_blockPairs {B q : ℕ} {c : ℕ → ℕ} (hc : c q < B) {e : ℕ × ℕ}
    (he : e ∈ blockPairs u B c q) : e.2 / B = q := by
  obtain ⟨i, j⟩ := e
  rcases List.mem_append.1 he with h | h
  · exact ((mem_leafPairs hc).1 h).2.2.1
  · exact ((mem_arcPairs (by omega)).1 h).2.2.1

theorem nodup_leafPairs (B p c : ℕ) : (leafPairs B p c).Nodup :=
  List.Nodup.map (fun s s' h => by simp only [Prod.mk.injEq] at h; omega) List.nodup_range

theorem nodup_arcPairs {B q : ℕ} (hB : 0 < B) (hq : q < coreCount u) :
    (arcPairs u B q).Nodup := by
  have hlt : ∀ a b : ℕ, a < b → a * B ≠ b * B := fun a b h => (Nat.mul_lt_mul_of_pos_right h hB).ne
  unfold arcPairs
  split_ifs with h1 h2
  · have hx : (q - u) / 3 / u < u := by
      have : (q - u) / 3 < u * u := by unfold coreCount at hq; rw [← sq]; omega
      exact Nat.div_lt_of_lt_mul this
    simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
      and_true, not_false_eq_true, List.nodup_nil]
    exact fun h => hlt _ _ (show (q - u) / 3 / u < q - 1 by omega) h.symm
  · have hu : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · subst h; unfold coreCount at hq; omega
      · exact h
    have hx : (q - u) / 3 % u < u := Nat.mod_lt _ hu
    simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
      and_true, not_false_eq_true, List.nodup_nil]
    exact fun h => hlt _ _ (show (q - u) / 3 % u < q - 2 by omega) h.symm
  · exact List.nodup_nil

theorem nodup_blockPairs {B q : ℕ} {c : ℕ → ℕ} (hc : c q < B) (hq : q < coreCount u) :
    (blockPairs u B c q).Nodup := by
  refine List.Nodup.append (nodup_leafPairs B q (c q)) (nodup_arcPairs (by omega) hq) ?_
  rintro ⟨i, j⟩ h1 h2
  have := (mem_leafPairs hc).1 h1
  have := (mem_arcPairs (u := u) (show 0 < B by omega)).1 h2
  omega

/-- The pairs of all blocks are distinct when every point has fewer leaves than the block
size. -/
theorem nodup_corePairs {B : ℕ} {c : ℕ → ℕ} (hc : ∀ q < coreCount u, c q < B) :
    (corePairs u B c).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun q hq => nodup_blockPairs (hc q (List.mem_range.1 hq))
    (List.mem_range.1 hq), ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun q hq q' hq' hne => ?_
  rw [Function.onFun, List.disjoint_left]
  intro e he he'
  exact hne ((snd_div_of_mem_blockPairs (hc q (List.mem_range.1 hq)) he).symm.trans
    (snd_div_of_mem_blockPairs (hc q' (List.mem_range.1 hq')) he'))

/-- The pairs of the blocks in terms of slot numbers: a pair of slots below the order of the
gadget occurs iff it is a pendant edge of a point or a core edge into an intermediate point. -/
theorem mem_corePairs {B : ℕ} {c : ℕ → ℕ} (hc : ∀ q < coreCount u, c q < B) {i j : ℕ}
    (hj : j < coreCount u * B) :
    (i, j) ∈ corePairs u B c ↔
      (i / B = j / B ∧ i % B = 0 ∧ 1 ≤ j % B ∧ j % B ≤ c (i / B)) ∨
        (i % B = 0 ∧ j % B = 0 ∧ u ≤ j / B ∧
          (((j / B - u) % 3 = 1 ∧ (i / B = j / B - 1 ∨ i / B = (j / B - u) / 3 / u)) ∨
            ((j / B - u) % 3 = 2 ∧ (i / B = j / B - 2 ∨ i / B = (j / B - u) / 3 % u)))) := by
  have hB : 0 < B := Nat.pos_of_ne_zero fun h => by subst h; simp at hj
  have hq : j / B < coreCount u := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  simp only [corePairs, List.mem_flatMap, List.mem_range, blockPairs, List.mem_append]
  constructor
  · rintro ⟨q, hq', h | h⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := (mem_leafPairs (hc q hq')).1 h
      subst h1
      exact Or.inl ⟨h3.symm, h2, h4, h5⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := (mem_arcPairs hB).1 h
      subst h3
      exact Or.inr ⟨h1, h2, h4, h5⟩
  · rintro (⟨h1, h2, h4, h5⟩ | ⟨h1, h2, h4, h5⟩)
    · exact ⟨j / B, hq, Or.inl ((mem_leafPairs (hc _ hq)).2 ⟨h1, h2, rfl, h4, h1 ▸ h5⟩)⟩
    · exact ⟨j / B, hq, Or.inr ((mem_arcPairs hB).2 ⟨h1, h2, rfl, h4, h5⟩)⟩

/-- Every pair of the blocks has its smaller slot first and lies below the order of the
gadget. -/
theorem lt_of_mem_corePairs {B : ℕ} {c : ℕ → ℕ} (hc : ∀ q < coreCount u, c q < B)
    {e : ℕ × ℕ} (he : e ∈ corePairs u B c) : e.1 < e.2 ∧ e.2 < coreCount u * B := by
  obtain ⟨i, j⟩ := e
  simp only [corePairs, List.mem_flatMap, List.mem_range, blockPairs, List.mem_append] at he
  obtain ⟨q, hq, h | h⟩ := he
  · have hB : 0 < B := by have := hc q hq; omega
    simp only [leafPairs, List.mem_map, List.mem_range, Prod.mk.injEq] at h
    obtain ⟨s, hs, rfl, rfl⟩ := h
    have := hc q hq
    have : (q + 1) * B ≤ coreCount u * B := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul, Nat.one_mul] at this
    exact ⟨by omega, by omega⟩
  · have hB : 0 < B := by have := hc q hq; omega
    have hqB : q * B < coreCount u * B := Nat.mul_lt_mul_of_pos_right hq hB
    have hlt : ∀ a : ℕ, a < q → a * B < q * B := fun a h => Nat.mul_lt_mul_of_pos_right h hB
    unfold arcPairs at h
    split_ifs at h with h1 h2
    · have hx : (q - u) / 3 / u ≤ (q - u) / 3 := Nat.div_le_self _ _
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hlt _ (by omega), hqB⟩
      · exact ⟨hlt _ (by omega), hqB⟩
    · have hx : (q - u) / 3 % u ≤ (q - u) / 3 := Nat.mod_le _ _
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hlt _ (by omega), hqB⟩
      · exact ⟨hlt _ (by omega), hqB⟩
    · simp at h

theorem length_corePairs_le {B : ℕ} {c : ℕ → ℕ} (hc : ∀ q < coreCount u, c q + 2 ≤ B) :
    (corePairs u B c).length ≤ coreCount u * B := by
  have key : ∀ n : ℕ, n ≤ coreCount u →
      ((List.range n).flatMap (blockPairs u B c)).length ≤ n * B := by
    intro n
    induction n with
    | zero => intro; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.flatMap_append, List.length_append, Nat.succ_mul]
      have h1 := ih (by omega)
      have h2 := hc n (by omega)
      have h3 := length_arcPairs_le u B n
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, blockPairs,
        List.length_append, length_leafPairs]
      omega
  exact key _ le_rfl

/-! ### The order in which the pairs are produced -/

/-- The indices of the constructed points: the original vertices, then the three points of
every ordered pair. -/
theorem range_core (u m : ℕ) :
    List.range (u + 3 * m) =
      List.range u ++
        (List.range m).flatMap fun t => [u + 3 * t, u + 3 * t + 1, u + 3 * t + 2] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show u + 3 * (m + 1) = u + 3 * m + 1 + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.range_succ, ih, List.range_succ (n := m), List.flatMap_append]
    simp

theorem arcPairs_orig {B x : ℕ} (hx : x < u) : arcPairs u B x = [] := by
  unfold arcPairs
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

theorem arcPairs_pair (B t : ℕ) : arcPairs u B (u + 3 * t) = [] := by
  unfold arcPairs
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

theorem arcPairs_int1 (B t : ℕ) :
    arcPairs u B (u + 3 * t + 1) =
      [((u + 3 * t) * B, (u + 3 * t + 1) * B), (t / u * B, (u + 3 * t + 1) * B)] := by
  have e1 : u + 3 * t + 1 - 1 = u + 3 * t := by omega
  have e2 : (u + 3 * t + 1 - u) / 3 = t := by omega
  unfold arcPairs
  split_ifs with h1 h2
  · rw [e1, e2]
  · omega
  · omega

theorem arcPairs_int2 (B t : ℕ) :
    arcPairs u B (u + 3 * t + 2) =
      [((u + 3 * t) * B, (u + 3 * t + 2) * B), (t % u * B, (u + 3 * t + 2) * B)] := by
  have e1 : u + 3 * t + 2 - 2 = u + 3 * t := by omega
  have e2 : (u + 3 * t + 2 - u) / 3 = t := by omega
  unfold arcPairs
  split_ifs with h1 h2
  · omega
  · rw [e1, e2]
  · omega

/-- The pairs of one ordered pair `t`: the leaves of its pair point, then the leaves and the
two core edges of each of its intermediate points. -/
def pairBlock (u B : ℕ) (c : ℕ → ℕ) (t : ℕ) : List (ℕ × ℕ) :=
  leafPairs B (u + 3 * t) (c (u + 3 * t)) ++
    (leafPairs B (u + 3 * t + 1) (c (u + 3 * t + 1)) ++
      [((u + 3 * t) * B, (u + 3 * t + 1) * B), (t / u * B, (u + 3 * t + 1) * B)]) ++
    (leafPairs B (u + 3 * t + 2) (c (u + 3 * t + 2)) ++
      [((u + 3 * t) * B, (u + 3 * t + 2) * B), (t % u * B, (u + 3 * t + 2) * B)])

/-- The pairs of all blocks: the leaves of the original vertices, then the pairs of every
ordered pair. -/
theorem corePairs_eq (u B : ℕ) (c : ℕ → ℕ) :
    corePairs u B c = ((List.range u).flatMap fun x => leafPairs B x (c x)) ++
      (List.range (u * u)).flatMap (pairBlock u B c) := by
  rw [corePairs, coreCount, sq, range_core, List.flatMap_append, List.flatMap_assoc]
  congr 1
  · refine List.flatMap_congr fun x hx => ?_
    rw [blockPairs, arcPairs_orig (List.mem_range.1 hx), List.append_nil]
  · refine List.flatMap_congr fun t _ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, blockPairs, arcPairs_pair,
      arcPairs_int1, arcPairs_int2, pairBlock, List.append_assoc]

end GraphLinear.Routines.Local
