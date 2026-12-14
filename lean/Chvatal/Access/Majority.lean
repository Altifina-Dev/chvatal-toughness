import Chvatal.Access.Stars
import Mathlib.Basic.Finite.Sum

/-!
# Lifting a cut by the majority at each nonterminal

Each crossing edge of the network projects to a crossing unit.
The minority in a pair or triple contains at most one label,
so the projection is injective on the cut.
-/

namespace Chvatal.Access.Network

variable {V E : Type*} {N : Network V E} {x y z : V} {e : E} {B : Set E} {A : Set V}

def majority (N : Network V E) (A : Set V) :=
  {z | (z ∈ N.term ∧ z ∈ A) ∨ (z ∉ N.term ∧ 2 ≤ (N.units.members (.inl z) ∩ A).ncard)}

lemma terminal_majority (A : Set V) (hx : x ∈ N.term) :
    x ∈ N.majority A ↔ x ∈ A := by simp [majority, hx]

lemma crosses_pair (h : e ∈ N.cut A) (he : N.ends e = {x, y}) :
    (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A) := by
  obtain ⟨⟨_, a, ha, ha'⟩, _, b, hb, hb'⟩ := h
  rw [he] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hb' ha').elim
  · exact .inl ⟨ha', hb'⟩
  · exact .inr ⟨ha', hb'⟩
  · exact (hb' ha').elim

lemma mate_cross (hi : N.Independent) (reg : N.Regular) (hz : z ∉ N.term)
    (a : N.inc z) (h : a.val ∈ N.cut (N.majority A)) :
    mate hi reg hz a ∈ A ↔ z ∉ N.majority A := by
  have hh := crosses_pair h (mate_ends hi reg hz a)
  simp only [terminal_majority A (mate_term hi reg hz a)] at hh
  tauto

variable [Finite V] [Finite E]

lemma minority (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B)
    (z : V) (A : Set V) :
    {x | x ∈ N.units.members (.inl z) ∧ (x ∈ A ↔ z ∉ N.majority A)}.Subsingleton := by
  let M := N.units.members (.inl z)
  by_cases hz : z ∈ N.term
  · rintro a ⟨⟨_, e, he, hu⟩, _⟩
    exact (((unit_left hi reg he.1).mp hu).2 hz).elim
  by_cases h : z ∈ N.majority A
  · have hm : 2 ≤ (M ∩ A).ncard := (h.resolve_left (fun t ↦ hz t.1)).2
    have hs : M.ncard ≤ 3 := unit_size hi reg p _
    have hc : (M \ (M ∩ A)).ncard ≤ 1 := by
      have := Set.ncard_sdiff_add_ncard_of_subset (show M ∩ A ⊆ M from Set.inter_subset_left)
      omega
    intro a ha b hb
    exact Set.ncard_le_one_iff_subsingleton.mp hc
      ⟨ha.1, fun ht ↦ ha.2.mp ht.2 h⟩ ⟨hb.1, fun ht ↦ hb.2.mp ht.2 h⟩
  · have hm : (M ∩ A).ncard ≤ 1 := Nat.le_of_not_gt fun h' ↦ h (.inr ⟨hz, h'⟩)
    intro a ha b hb
    exact Set.ncard_le_one_iff_subsingleton.mp hm ⟨ha.1, ha.2.mpr h⟩ ⟨hb.1, hb.2.mpr h⟩

lemma cross_inj (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B)
    (A : Set V) : Set.InjOn N.unitOf (N.cut (N.majority A)) := by
  intro e he a ha eq
  cases h : N.unitOf a with
  | inl z =>
    obtain ⟨hm, hz⟩ := (unit_left hi reg ha.1.1).mp h
    let u : N.inc z := ⟨e, he.1.1, ((unit_left hi reg he.1.1).mp (eq.trans h)).1⟩
    let v : N.inc z := ⟨a, ha.1.1, hm⟩
    have mem (w : N.inc z) : mate hi reg hz w ∈ N.units.members (.inl z) :=
      (mate_range hi reg hz).le ⟨w, rfl⟩
    have hm' := minority hi reg p z A
      ⟨mem u, mate_cross hi reg hz u he⟩ ⟨mem v, mate_cross hi reg hz v ha⟩
    exact congrArg Subtype.val (mate_inj hi reg hz p hm')
  | inr b => exact (unit_right (eq.trans h)).1.trans (unit_right h).1.symm

lemma across_of_edge (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B)
    (he : e ∈ N.cut (N.majority A)) : N.unitOf e ∈ N.units.across A := by
  cases h : N.unitOf e with
  | inr b =>
    obtain ⟨⟨he', x, hx, hx'⟩, _, z, hz, hz'⟩ := he
    have hxt := (unit_right h).2 hx
    have hzt := (unit_right h).2 hz
    exact ⟨⟨x, ⟨hxt, e, ⟨he', hx⟩, h⟩, (terminal_majority A hxt).mp hx'⟩,
      ⟨z, ⟨hzt, e, ⟨he', hz⟩, h⟩, fun h ↦ hz' ((terminal_majority A hzt).mpr h)⟩⟩
  | inl z =>
    obtain ⟨hm, hz⟩ := (unit_left hi reg he.1.1).mp h
    let a : N.inc z := ⟨e, he.1.1, hm⟩
    let M := N.units.members (.inl z)
    have mem : mate hi reg hz a ∈ M := (mate_range hi reg hz).le ⟨a, rfl⟩
    have heq := mate_cross hi reg hz a he
    by_cases h' : z ∈ N.majority A
    · have h₁ : 2 ≤ (M ∩ A).ncard := (h'.resolve_left (fun t ↦ hz t.1)).2
      exact ⟨(Set.ncard_pos (Set.toFinite _)).mp (lt_of_lt_of_le (by decide : 0 < 2) h₁),
        _, mem, fun h ↦ heq.mp h h'⟩
    · refine ⟨⟨_, mem, heq.mpr h'⟩, ?_⟩
      by_contra hn
      have hs : M ⊆ M ∩ A := fun x hx ↦ ⟨hx, Classical.byContradiction fun h ↦ hn ⟨x, hx, h⟩⟩
      exact h' (.inr ⟨hz, (star_lower hi reg p hz a.property).trans (Set.ncard_le_ncard hs)⟩)

theorem units_valid (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B) :
    N.units.Valid := by
  refine ⟨fun x hx ↦ ((unit_inj hi reg p hx).ncard_image).trans (reg.large _ hx),
    unit_size hi reg p, ?_⟩
  rintro A ⟨x, hx, ha⟩ ⟨z, hz, hb⟩
  have hs : N.split (N.majority A) :=
    ⟨⟨x, hx, (terminal_majority A hx).mpr ha⟩, ⟨z, hz, mt (terminal_majority A hz).mp hb⟩⟩
  exact (reg.cuts _ hs).trans (Set.ncard_le_ncard_of_injOn _
    (fun _ he ↦ across_of_edge hi reg p he) (cross_inj hi reg p A))

end Chvatal.Access.Network
