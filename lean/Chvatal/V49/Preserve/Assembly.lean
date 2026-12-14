import Chvatal.V49.Preserve.Extension
import Chvatal.V49.Joining
import Chvatal.Access.Exterior

/-!
# Retaining all root paths through the switch choices

The exterior paths consist of the extensions of the root paths and
the paths through the reserved trees. Neither family loses an edge
when the terminal pairings are changed.
-/

namespace Chvatal.Access.Prepared.Completion

open SimpleGraph

variable {V I : Type*} {G : SimpleGraph V} {r : I → V} {E : Set V}
    {M : Prepared G r E} {L : Set (SwitchPath G)}

theorem preserving_assembly (h : M.Completion L) :
    ∃ B : SwitchAssembly G I (L ⊕ M.exits.paths),
      (∀ a : L, a.val.graph ≤ (B.exterior (.inl a)).graph) ∧
      (∀ a : M.exits.paths, B.exterior (.inr a) = a.val) := by
  choose f hf sub using fun p : L ↦ h.extend_preserving p.property
  refine ⟨⟨fun i ↦ (M.item i).switch, M.exterior f,
    fun _ _ hn ↦ (M.apart hn).mono Set.subset_union_left Set.subset_union_left,
    h.disjoint hf, h.ends hf, h.interiors hf, ?_, M.exits.tree, M.exits.isTree.connected,
    ?_⟩, sub, fun _ ↦ rfl⟩
  · rintro (a | a)
    · exact (hf a).long
    · exact M.exits.bundle.long a.val a.property
  · intro i j e
    obtain ⟨p, hp, x, hx, y, hy, hx', hy'⟩ := M.exits.witness _ _ e
    exact ⟨.inr ⟨p, hp⟩, x, (M.item i).switch.exits_subset hx, y,
      (M.item j).switch.exits_subset hy, p.ends_subset hx', p.ends_subset hy'⟩

theorem preserving_cycle [Finite V] [DecidableEq V] (h : M.Completion L) :
    ∃ v, ∃ p : G.Walk v v, p.IsHamiltonianCycle ∧
      (∀ q ∈ L, q.graph ≤ p.toSubgraph.spanningCoe) ∧
      (∀ q ∈ M.exits.paths, q.graph ≤ p.toSubgraph.spanningCoe) := by
  obtain ⟨B, sub, eq⟩ := h.preserving_assembly
  obtain ⟨v, p, hp, hs⟩ := B.exterior_cycle
  exact ⟨v, p, hp, fun q hq ↦ (sub ⟨q, hq⟩).trans (hs _),
    fun q hq ↦ by
      have h := hs (.inr ⟨q, hq⟩)
      rw [eq] at h
      exact h⟩

theorem through [Finite V] [DecidableEq V] (h : M.Completion L)
    {x y : V} {q : SwitchPath G} (hq : q ∈ L) (he : q.graph.Adj x y) :
    V49.Through G x y := by
  obtain ⟨v, p, hp, sub, _⟩ := h.preserving_cycle
  exact ⟨v, p, hp, Walk.adj_toSubgraph_iff_mem_edges.mp (sub q hq he)⟩

end Chvatal.Access.Prepared.Completion
