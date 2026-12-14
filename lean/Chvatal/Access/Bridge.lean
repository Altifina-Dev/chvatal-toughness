import Chvatal.Access.Exterior

/-!
# From a pairing of the roots to a Hamilton cycle

The additional input after preparing the switches is a set of disjoint
paths pairing the roots. Their interiors must cover exactly the remaining
vertices. The accesses and the paths through the 411 trees then give the
exterior paths, and the tree on the switches supplies the links.
-/

namespace Chvatal.Access.Prepared.Completion

open SimpleGraph

variable {V I : Type*} {G : SimpleGraph V} {r : I → V} {E : Set V}
    {M : Prepared G r E} {L : Set (SwitchPath G)}

theorem assembly (h : M.Completion L) : Nonempty (SwitchAssembly G I (L ⊕ M.exits.paths)) := by
  choose f hf using fun p : L ↦ h.extend p.property
  refine ⟨fun i ↦ (M.item i).switch, M.exterior f,
    fun _ _ hn ↦ (M.apart hn).mono Set.subset_union_left Set.subset_union_left,
    h.disjoint hf, h.ends hf, h.interiors hf, ?_, M.exits.tree, M.exits.isTree.connected, ?_⟩
  · rintro (a | a)
    · exact (hf a).long
    · exact M.exits.bundle.long a.val a.property
  · intro i j e
    obtain ⟨p, hp, x, hx, y, hy, hx', hy'⟩ := M.exits.witness _ _ e
    exact ⟨.inr ⟨p, hp⟩, x, (M.item i).switch.exits_subset hx, y,
      (M.item j).switch.exits_subset hy, p.ends_subset hx', p.ends_subset hy'⟩

theorem hamiltonian [Fintype V] [DecidableEq V] (h : M.Completion L) : G.IsHamiltonian := by
  obtain ⟨B⟩ := h.assembly
  exact B.isHamiltonian

end Chvatal.Access.Prepared.Completion
