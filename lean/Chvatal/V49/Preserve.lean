import Chvatal.V49.Preserve.Assembly
import Chvatal.V49.Preserve.Paths
import Chvatal.Strands.Complete

/-!
# A prescribed cover edge survives the construction

The final root paths contain all the edges of the remaining cover P
and all the link edges H. Extending these paths by the accesses and
then joining the cycles preserves the full union.
-/

namespace Chvatal.Strands.Links

open SimpleGraph

variable {V I : Type*} [Finite V] {G H P : SimpleGraph V} {U O T R E : Set V} {r : I → V}

theorem complete_preserving (h : Links G U O T H) (M : Access.Prepared G r E)
    (p : Original G R P) (ends : tips P R = T) (sep : Disjoint U R) (roots : Set.range r = O)
    (remaining : M.remaining = (U ∪ R) \ O) :
    ∃ L, M.Completion L ∧ ∀ ⦃x y⦄, (H ⊔ P).Adj x y → ∃ q ∈ L, q.graph.Adj x y := by
  obtain ⟨L, hl, sub, hfill⟩ := (h.join p ends sep).pairs_preserving
  exact ⟨L, ⟨roots.symm ▸ hl, fun x ↦ by rw [remaining]; exact hfill x⟩, sub⟩

theorem preserving_cycle [DecidableEq V] (h : Links G U O T H) (M : Access.Prepared G r E)
    (p : Original G R P) (ends : tips P R = T) (sep : Disjoint U R) (roots : Set.range r = O)
    (remaining : M.remaining = (U ∪ R) \ O) :
    ∃ v, ∃ q : G.Walk v v, q.IsHamiltonianCycle ∧ H ⊔ P ≤ q.toSubgraph.spanningCoe := by
  obtain ⟨L, hl, sub⟩ := h.complete_preserving M p ends sep roots remaining
  obtain ⟨v, q, hq, incl, _⟩ := hl.preserving_cycle
  refine ⟨v, q, hq, ?_⟩
  intro x y he
  obtain ⟨a, ha, edge⟩ := sub he
  exact incl a ha edge

theorem through [DecidableEq V] (h : Links G U O T H) (M : Access.Prepared G r E)
    (p : Original G R P) (ends : tips P R = T) (sep : Disjoint U R) (roots : Set.range r = O)
    (remaining : M.remaining = (U ∪ R) \ O) {x y : V} (he : P.Adj x y) :
    V49.Through G x y := by
  obtain ⟨v, q, hq, sub⟩ := h.preserving_cycle M p ends sep roots remaining
  exact ⟨v, q, hq, Walk.adj_toSubgraph_iff_mem_edges.mp (sub (.inr he))⟩

end Chvatal.Strands.Links
