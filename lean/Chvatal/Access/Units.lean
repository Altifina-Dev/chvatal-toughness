import Chvatal.Access.Reduce

/-!
# Pairs and triples in a network with independent nonterminals

One unit represents the star of a nonterminal or one edge with both
ends terminal. Distinct edges at a fixed terminal belong to distinct
units. The cut around a terminal and a nonterminal proves this even
in the presence of parallel edges.
-/

namespace Chvatal.Access.Network

open scoped Classical

variable {V E K : Type*} {N : Network V E} {x y z : V} {e : E} {B : Set E}

/-- A label belongs to every unit in its list. -/
structure Family (V K : Type*) where
  labels : Set V
  list : V → Set K

namespace Family

variable (M : Family V K)

def members (k : K) := {x | x ∈ M.labels ∧ k ∈ M.list x}

def across (A : Set V) := {k | (M.members k ∩ A).Nonempty ∧ (M.members k \ A).Nonempty}

structure Valid : Prop where
  degree : ∀ x ∈ M.labels, (M.list x).ncard = 400
  size : ∀ k, (M.members k).ncard ≤ 3
  cuts : ∀ A, (M.labels ∩ A).Nonempty → (M.labels \ A).Nonempty →
    400 ≤ (M.across A).ncard

structure Chosen (y : V) (P : Set K) (C : K → Set V) : Prop where
  sub : ∀ k, C k ⊆ M.members k
  pair : ∀ k, C k = ∅ ∨ (C k).ncard = 2
  prescribed : ∀ k, y ∈ C k ↔ k ∈ P
  bound : ∀ x ∈ M.labels, {k | x ∈ C k}.ncard ≤ 300
  connected : ∀ c, (∀ k, y ∉ C k → Same c (C k)) → Same c (M.labels \ {y})

end Family

noncomputable def unitOf (N : Network V E) (e : E) : V ⊕ E :=
  if h : ∃ v ∈ N.ends e, v ∉ N.term then .inl (Classical.choose h) else .inr e

noncomputable def units (N : Network V E) : Family V (V ⊕ E) :=
  ⟨N.term, fun x ↦ N.unitOf '' N.inc x⟩

lemma Independent.unique (hi : N.Independent) (reg : N.Regular) (he : e ∈ N.active)
    (hx : x ∈ N.ends e) (hy : y ∈ N.ends e) (hx' : x ∉ N.term) (hy' : y ∉ N.term) :
    x = y := by
  obtain ⟨a, b, _, eq⟩ := reg.pair e he
  rw [eq] at hx hy
  by_contra hn
  apply hi e he
  unfold internal
  rw [eq]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hn rfl).elim
  · rintro _ (rfl | rfl) <;> assumption
  · rintro _ (rfl | rfl) <;> assumption
  · exact (hn rfl).elim

lemma unit_left (hi : N.Independent) (reg : N.Regular) (he : e ∈ N.active) :
    N.unitOf e = .inl z ↔ z ∈ N.ends e ∧ z ∉ N.term := by
  unfold unitOf
  split
  · rename_i h
    obtain ⟨hm, hn⟩ := Classical.choose_spec h
    rw [Sum.inl.injEq]
    exact ⟨fun h ↦ h ▸ And.intro hm hn,
      fun h ↦ hi.unique reg he hm h.1 hn h.2⟩
  · rename_i h
    exact iff_of_false (by simp) (fun he ↦ h ⟨_, he⟩)

lemma unit_right {a : E} (h : N.unitOf e = .inr a) : e = a ∧ N.ends e ⊆ N.term := by
  unfold unitOf at h
  split at h
  · contradiction
  · rename_i hn
    exact ⟨Sum.inr.inj h, fun x hx ↦ Classical.byContradiction fun ht ↦ hn ⟨x, hx, ht⟩⟩

lemma Prescription.another (p : N.Prescription y B) (x : V) :
    ∃ z ∈ N.term, z ≠ x := by
  by_cases h : x = y
  · subst x; exact p.other
  exact ⟨y, p.terminal, Ne.symm h⟩

variable [Finite E]

lemma terminal_star (reg : N.Regular) (p : N.Prescription y B)
    (hx : x ∈ N.term) (hz : z ∉ N.term) :
    2 * (N.inc x ∩ N.inc z).ncard ≤ (N.inc z).ncard := by
  obtain ⟨u, hu, hn⟩ := p.another x
  have hs : N.split {x,z} := by
    refine ⟨⟨x, hx, .inl rfl⟩, ⟨u, hu, ?_⟩⟩
    rintro (he | he)
    · exact hn he
    · exact hz ((show u = z from he) ▸ hu)
  have sub : N.cut {x,z} ⊆ (N.inc x \ N.inc z) ∪ (N.inc z \ N.inc x) := by
    rintro a ⟨⟨he, v, hv, h⟩, _, w, hw, hw'⟩
    have no : ¬(x ∈ N.ends a ∧ z ∈ N.ends a) := by
      rintro ⟨hx', hz'⟩
      obtain ⟨b, _, eq⟩ := reg.mate (x := x) (e := a) ⟨he, hx'⟩
      rw [eq] at hz' hw
      have hb : z = b := (Set.mem_insert_iff.mp hz').resolve_left (fun h ↦ hz (h.symm ▸ hx))
      rw [← hb] at hw
      exact hw' hw
    rcases h with rfl | rfl
    · exact .inl ⟨⟨he, hv⟩, fun h ↦ no ⟨hv, h.2⟩⟩
    · exact .inr ⟨⟨he, hv⟩, fun h ↦ no ⟨h.2, hv⟩⟩
  have h := (reg.cuts _ hs).trans ((Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _))
  have h₁ := Set.ncard_sdiff_add_ncard (N.inc x) (N.inc z)
  have h₂ := Set.ncard_sdiff_add_ncard (N.inc z) (N.inc x)
  rw [Set.union_comm] at h₂
  have h₃ := Set.ncard_union_add_ncard_inter (N.inc x) (N.inc z)
  have h₄ := reg.large x hx
  omega

lemma unit_inj (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B)
    (hx : x ∈ N.term) : Set.InjOn N.unitOf (N.inc x) := by
  intro e he a ha eq
  cases h : N.unitOf a with
  | inl z =>
    obtain ⟨hm, hn⟩ := (unit_left hi reg ha.1).mp h
    have ht := terminal_star reg p hx hn
    have hs := reg.small z hn
    have le : (N.inc x ∩ N.inc z).ncard ≤ 1 := by omega
    exact Set.ncard_le_one_iff_subsingleton.mp le
      ⟨he, he.1, ((unit_left hi reg he.1).mp (eq.trans h)).1⟩ ⟨ha, ha.1, hm⟩
  | inr b => exact (unit_right (eq.trans h)).1.trans (unit_right h).1.symm

end Chvatal.Access.Network
