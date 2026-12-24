import GraphLinear.HEGraph.CodeOfIso

/-!
# Transport of nonbacktracking walks along matchings of continuations

When two arcs have equal codes of depth `e + 1`, their continuations can be matched injectively
with equal codes of depth `e`. Applying such matchings arc after arc transports the
nonbacktracking walks from a vertex to nonbacktracking walks from another vertex of the same code:
lengths and the marks of the ends are kept, a walk extended by one arc goes to the image extended
by one arc, and distinct walks go to distinct walks.
-/

namespace GraphLinear.HEGraph

open Finset

/-- Equal multisets of values give an injection of the index sets that keeps the values. -/
theorem _root_.Finset.exists_injOn_of_map_val_eq {α β : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → β} (h : s.val.map f = t.val.map f) :
    ∃ g : α → α, Set.MapsTo g s t ∧ Set.InjOn g s ∧ ∀ x ∈ s, f (g x) = f x := by
  induction s using Finset.induction_on generalizing t with
  | empty => exact ⟨id, fun x hx => by simp at hx, fun x hx => by simp at hx,
      fun x hx => by simp at hx⟩
  | insert k s hk ih =>
    have hmem : f k ∈ t.val.map f := by
      rw [← h]
      exact Multiset.mem_map_of_mem f (mem_insert_self k s)
    obtain ⟨k', hk't, hk'f⟩ := Multiset.mem_map.mp hmem
    have h0 : s.val.map f = (t.erase k').val.map f := by
      have h1 := h
      rw [insert_val_of_notMem hk, ← Multiset.cons_erase hk't, Multiset.map_cons,
        Multiset.map_cons, hk'f] at h1
      rw [erase_val]
      exact (Multiset.cons_inj_right _).mp h1
    obtain ⟨g, hg1, hg2, hg3⟩ := ih h0
    have hgk : ∀ x ∈ s, g x ≠ k' := fun x hx => (mem_erase.mp (hg1 hx)).1
    have hxk : ∀ x ∈ s, x ≠ k := fun x hx hxk => hk (hxk ▸ hx)
    refine ⟨Function.update g k k', fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · rcases mem_insert.mp hx with rfl | hx
      · simpa using hk't
      · rw [Function.update_of_ne (hxk x hx)]
        exact mem_of_mem_erase (hg1 hx)
    · by_cases hxk' : x = k <;> by_cases hyk' : y = k
      · rw [hxk', hyk']
      · have hy' : y ∈ s := (mem_insert.mp hy).resolve_left hyk'
        rw [hxk', Function.update_self, Function.update_of_ne hyk'] at hxy
        exact absurd hxy.symm (hgk y hy')
      · have hx' : x ∈ s := (mem_insert.mp hx).resolve_left hxk'
        rw [hyk', Function.update_self, Function.update_of_ne hxk'] at hxy
        exact absurd hxy (hgk x hx')
      · have hx' : x ∈ s := (mem_insert.mp hx).resolve_left hxk'
        have hy' : y ∈ s := (mem_insert.mp hy).resolve_left hyk'
        rw [Function.update_of_ne hxk', Function.update_of_ne hyk'] at hxy
        exact hg2 hx' hy' hxy
    · rcases mem_insert.mp hx with rfl | hx
      · rw [Function.update_self, hk'f]
      · rw [Function.update_of_ne (hxk x hx)]
        exact hg3 x hx

variable {V H : Type*}

/-- Transport of the continuation `q` of the arc `h` to a continuation of `h'`, for arcs whose
codes agree at depth `e`: each arc is replaced by its match among the continuations of the image
of the previous arc. -/
def transport (β : ℕ → H → H → H → H) : ℕ → H → H → List H → List H
  | _, _, _, [] => []
  | e, h, h', k :: q => β (e - 1) h h' k :: transport β (e - 1) k (β (e - 1) h h' k) q

/-- Transport of a walk from a vertex `v` to a walk from a vertex `w`: the first arc by a matching
`β₀` of the arcs at `v` with the arcs at `w`, the rest by `transport` at depth `d`. -/
def rootTransport (β₀ : H → H) (β : ℕ → H → H → H → H) (d : ℕ) : List H → List H
  | [] => []
  | k :: q => β₀ k :: transport β d k (β₀ k) q

/-- Transport keeps lengths. -/
@[simp] theorem length_transport (β : ℕ → H → H → H → H) :
    ∀ (q : List H) (e : ℕ) (h h' : H), (transport β e h h' q).length = q.length
  | [], _, _, _ => rfl
  | k :: q, e, h, h' => by simp [transport, length_transport β q]

/-- Transport keeps lengths. -/
@[simp] theorem length_rootTransport (β₀ : H → H) (β : ℕ → H → H → H → H) (d : ℕ)
    (q : List H) : (rootTransport β₀ β d q).length = q.length := by
  cases q <;> simp [rootTransport]

/-- Transport of a continuation extended by one arc is the transport extended by one arc. -/
theorem transport_append_singleton (β : ℕ → H → H → H → H) :
    ∀ (q : List H) (e : ℕ) (h h' k : H),
      ∃ k', transport β e h h' (q ++ [k]) = transport β e h h' q ++ [k']
  | [], e, h, h', k => ⟨β (e - 1) h h' k, by simp [transport]⟩
  | j :: q, e, h, h', k => by
    obtain ⟨k', hk'⟩ := transport_append_singleton β q (e - 1) j (β (e - 1) h h' j) k
    exact ⟨k', by simp [transport, hk']⟩

/-- Transport of a walk extended by one arc is the transport extended by one arc. -/
theorem rootTransport_append_singleton (β₀ : H → H) (β : ℕ → H → H → H → H) (d : ℕ)
    (q : List H) (k : H) :
    ∃ k', rootTransport β₀ β d (q ++ [k]) = rootTransport β₀ β d q ++ [k'] := by
  cases q with
  | nil => exact ⟨β₀ k, by simp [rootTransport, transport]⟩
  | cons j q =>
    obtain ⟨k', hk'⟩ := transport_append_singleton β q d j (β₀ j) k
    exact ⟨k', by simp [rootTransport, hk']⟩

variable (X : HEGraph V H) [DecidableEq V] [Fintype H] [DecidableEq H]

/-- `β` matches continuations with equal codes: whenever two arcs `h` and `h'` have equal codes of
depth `e + 1`, the map `β e h h'` sends the continuations of `h` injectively to those of `h'` and
keeps their codes of depth `e`. -/
def IsCodeMatching (mark : V → Bool) (β : ℕ → H → H → H → H) : Prop :=
  ∀ e h h', X.arcCode mark (e + 1) h = X.arcCode mark (e + 1) h' →
    Set.MapsTo (β e h h') (X.nextArcs h) (X.nextArcs h') ∧ Set.InjOn (β e h h') (X.nextArcs h) ∧
      ∀ k ∈ X.nextArcs h, X.arcCode mark e (β e h h' k) = X.arcCode mark e k

/-- Matchings of continuations with equal codes exist. -/
theorem exists_isCodeMatching (mark : V → Bool) : ∃ β, X.IsCodeMatching mark β := by
  have hex : ∀ e h h', ∃ g : H → H, X.arcCode mark (e + 1) h = X.arcCode mark (e + 1) h' →
      Set.MapsTo g (X.nextArcs h) (X.nextArcs h') ∧ Set.InjOn g (X.nextArcs h) ∧
        ∀ k ∈ X.nextArcs h, X.arcCode mark e (g k) = X.arcCode mark e k := by
    intro e h h'
    by_cases hc : X.arcCode mark (e + 1) h = X.arcCode mark (e + 1) h'
    · obtain ⟨g, hg⟩ :=
        Finset.exists_injOn_of_map_val_eq ((X.arcCode_succ_eq_iff_nextArcs mark).mp hc).2
      exact ⟨g, fun _ => hg⟩
    · exact ⟨id, fun h => absurd h hc⟩
  choose β hβ using hex
  exact ⟨β, hβ⟩

variable {X} {mark : V → Bool} {β : ℕ → H → H → H → H}

/-- Transport carries a nonbacktracking continuation of `h` of length at most `e` to a
nonbacktracking continuation of `h'` whose end has the same mark. -/
theorem IsCodeMatching.transport_spec (hβ : X.IsCodeMatching mark β) :
    ∀ (q : List H) (e : ℕ) (h h' : H) (x : V), X.arcCode mark e h = X.arcCode mark e h' →
      X.WalkFromTo (X.head h) q x → X.IsNonbacktracking (h :: q) → q.length ≤ e →
      ∃ x', X.WalkFromTo (X.head h') (transport β e h h' q) x' ∧
        X.IsNonbacktracking (h' :: transport β e h h' q) ∧ mark x' = mark x := by
  intro q
  induction q with
  | nil =>
    intro e h h' x hc hq _ _
    rw [walkFromTo_nil] at hq
    exact ⟨X.head h', rfl, List.isChain_singleton _,
      hq ▸ (X.mark_head_eq_of_arcCode_eq mark hc).symm⟩
  | cons k q ih =>
    intro e h h' x hc hq hnb hlen
    simp only [List.length_cons] at hlen
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [IsNonbacktracking, List.isChain_cons_cons] at hnb
    have hk : k ∈ X.nextArcs h := X.mem_nextArcs.mpr ⟨hq.1, hnb.1⟩
    obtain ⟨hmaps, -, hcodes⟩ := hβ e h h' hc
    have hk' := X.mem_nextArcs.mp (hmaps hk)
    obtain ⟨x', h1, h2, h3⟩ :=
      ih e k (β e h h' k) x (hcodes k hk).symm hq.2 hnb.2 (by omega)
    refine ⟨x', ?_, ?_, h3⟩
    · simp only [transport, Nat.add_sub_cancel]
      exact ⟨hk'.1, h1⟩
    · simp only [transport, Nat.add_sub_cancel, IsNonbacktracking, List.isChain_cons_cons]
      exact ⟨hk'.2, h2⟩

/-- Transport is injective on nonbacktracking continuations of length at most `e`. -/
theorem IsCodeMatching.transport_injective (hβ : X.IsCodeMatching mark β) :
    ∀ (q₁ q₂ : List H) (e : ℕ) (h h' : H) (x₁ x₂ : V), X.arcCode mark e h = X.arcCode mark e h' →
      X.WalkFromTo (X.head h) q₁ x₁ → X.WalkFromTo (X.head h) q₂ x₂ →
      X.IsNonbacktracking (h :: q₁) → X.IsNonbacktracking (h :: q₂) → q₁.length ≤ e →
      transport β e h h' q₁ = transport β e h h' q₂ → q₁ = q₂ := by
  intro q₁
  induction q₁ with
  | nil =>
    intro q₂ e h h' x₁ x₂ _ _ _ _ _ _ heq
    cases q₂ with
    | nil => rfl
    | cons k q => simp [transport] at heq
  | cons k₁ q₁ ih =>
    intro q₂ e h h' x₁ x₂ hc hq₁ hq₂ hnb₁ hnb₂ hlen heq
    cases q₂ with
    | nil => simp [transport] at heq
    | cons k₂ q₂ =>
      simp only [List.length_cons] at hlen
      obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [transport, Nat.add_sub_cancel, List.cons.injEq] at heq
      rw [IsNonbacktracking, List.isChain_cons_cons] at hnb₁ hnb₂
      have hk₁ : k₁ ∈ X.nextArcs h := X.mem_nextArcs.mpr ⟨hq₁.1, hnb₁.1⟩
      have hk₂ : k₂ ∈ X.nextArcs h := X.mem_nextArcs.mpr ⟨hq₂.1, hnb₂.1⟩
      obtain ⟨-, hinj, hcodes⟩ := hβ e h h' hc
      obtain rfl : k₁ = k₂ := hinj hk₁ hk₂ heq.1
      rw [ih q₂ e k₁ (β e h h' k₁) x₁ x₂ (hcodes k₁ hk₁).symm hq₁.2 hq₂.2 hnb₁.2 hnb₂.2
        (by omega) heq.2]

variable {β₀ : H → H} {d : ℕ} {v w : V}

/-- Transport carries a nonbacktracking walk from `v` of length at most `d + 1` to a
nonbacktracking walk from `w` whose end has the same mark. -/
theorem IsCodeMatching.rootTransport_spec (hβ : X.IsCodeMatching mark β)
    (hβ₀ : ∀ k, X.vtx k = v → X.vtx (β₀ k) = w ∧ X.arcCode mark d (β₀ k) = X.arcCode mark d k)
    (hmark : mark w = mark v) {q : List H} {x : V} (hq : X.WalkFromTo v q x)
    (hnb : X.IsNonbacktracking q) (hlen : q.length ≤ d + 1) :
    ∃ x', X.WalkFromTo w (rootTransport β₀ β d q) x' ∧
      X.IsNonbacktracking (rootTransport β₀ β d q) ∧ mark x' = mark x := by
  cases q with
  | nil =>
    rw [walkFromTo_nil] at hq
    exact ⟨w, rfl, List.isChain_nil, hq ▸ hmark⟩
  | cons k q =>
    obtain ⟨hw0, hc0⟩ := hβ₀ k hq.1
    simp only [List.length_cons] at hlen
    obtain ⟨x', h1, h2, h3⟩ :=
      hβ.transport_spec q d k (β₀ k) x hc0.symm hq.2 hnb (by omega)
    exact ⟨x', ⟨hw0, h1⟩, h2, h3⟩

/-- Transport is injective on nonbacktracking walks from `v` of length at most `d + 1`. -/
theorem IsCodeMatching.rootTransport_injective (hβ : X.IsCodeMatching mark β)
    (hβ₀ : ∀ k, X.vtx k = v → X.vtx (β₀ k) = w ∧ X.arcCode mark d (β₀ k) = X.arcCode mark d k)
    (hinj₀ : ∀ k₁ k₂, X.vtx k₁ = v → X.vtx k₂ = v → β₀ k₁ = β₀ k₂ → k₁ = k₂)
    {q₁ q₂ : List H} {x₁ x₂ : V} (hq₁ : X.WalkFromTo v q₁ x₁) (hq₂ : X.WalkFromTo v q₂ x₂)
    (hnb₁ : X.IsNonbacktracking q₁) (hnb₂ : X.IsNonbacktracking q₂) (hlen : q₁.length ≤ d + 1)
    (heq : rootTransport β₀ β d q₁ = rootTransport β₀ β d q₂) : q₁ = q₂ := by
  cases q₁ with
  | nil =>
    cases q₂ with
    | nil => rfl
    | cons k q => simp [rootTransport] at heq
  | cons k₁ q₁ =>
    cases q₂ with
    | nil => simp [rootTransport] at heq
    | cons k₂ q₂ =>
      simp only [rootTransport, List.cons.injEq] at heq
      obtain rfl : k₁ = k₂ := hinj₀ k₁ k₂ hq₁.1 hq₂.1 heq.1
      simp only [List.length_cons] at hlen
      rw [hβ.transport_injective q₁ q₂ d k₁ (β₀ k₁) x₁ x₂ (hβ₀ k₁ hq₁.1).2.symm hq₁.2 hq₂.2
        hnb₁ hnb₂ (by omega) heq.2]

end GraphLinear.HEGraph
