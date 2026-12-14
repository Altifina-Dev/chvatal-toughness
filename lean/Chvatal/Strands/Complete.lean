import Chvatal.Strands.Complete.Paths
import Chvatal.Strands.Complete.Union
import Chvatal.Strands.Complete.Module
import Chvatal.Access.Bridge

/-!
# The final join

Use Plan.links with the collector matching in each module. Links.map
and Links.union combine these graphs in the host. A path cover of the
remainder with precisely the given contacts then supplies a completion
for the prepared switches.
-/

namespace Chvatal.Strands.Links

open SimpleGraph

variable {V I : Type*} [Finite V] {G H P : SimpleGraph V} {U O T R E : Set V} {r : I → V}

theorem complete (h : Links G U O T H) (M : Access.Prepared G r E) (p : Original G R P)
    (ends : tips P R = T) (sep : Disjoint U R) (roots : Set.range r = O)
    (remaining : M.remaining = (U ∪ R) \ O) :
    ∃ L, M.Completion L := by
  obtain ⟨L, hl, hfill⟩ := (h.join p ends sep).pairs
  exact ⟨L, roots.symm ▸ hl, fun x ↦ by rw [remaining]; exact hfill x⟩

theorem hamiltonian {V I : Type*} [Fintype V] [DecidableEq V]
    {G H P : SimpleGraph V} {U O T R E : Set V} {r : I → V}
    (h : Links G U O T H) (M : Access.Prepared G r E) (p : Original G R P)
    (ends : tips P R = T) (sep : Disjoint U R) (roots : Set.range r = O)
    (remaining : M.remaining = (U ∪ R) \ O) : G.IsHamiltonian := by
  obtain ⟨_, hl⟩ := h.complete M p ends sep roots remaining
  exact hl.hamiltonian

end Chvatal.Strands.Links
