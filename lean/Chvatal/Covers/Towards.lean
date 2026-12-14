import Chvatal.Strands.Chain
import Chvatal.Strands.Edit

/-!
# Cutting towards an end in a cover that may contain cycles

After removing the first edge towards the end, both its vertices
have degree at most one. If the pivot could still reach the end,
the remaining component would contain three distinct tips.
-/

namespace Chvatal.Covers

open SimpleGraph Strands

variable {V : Type*} [Finite V] {G : SimpleGraph V} {x y : V}

theorem towards (d : Linear G) (ht : Tip G y) (hn : x ≠ y) (he : ¬ G.Adj x y)
    (hr : G.Reachable x y) :
    ∃ z, G.Adj x z ∧ ¬ (cut G x z).Reachable x y := by
  obtain ⟨p,hp⟩ := hr.exists_isPath
  cases p with
  | nil => exact (hn rfl).elim
  | @cons _ z _ e q =>
    have hno : x ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    have hz : (cut G x z).Reachable z y := reachable_deleteEdges_iff_exists_walk.mpr
      ⟨q, fun he ↦ hno (q.fst_mem_support_of_mem_edges he)⟩
    have hl : Linear (cut G x z) := fun v ↦
      (Set.ncard_le_ncard (fun _ h ↦ (deleteEdges_adj.mp h).1)).trans (d v)
    have hx : Tip (cut G x z) x := by
      have hh := cut_degree e x
      rw [hit_self] at hh
      unfold Tip
      have := d x
      omega
    have hz' : Tip (cut G x z) z := by
      have hh := cut_degree e z
      rw [hit_self] at hh
      unfold Tip
      have := d z
      omega
    have hy : Tip (cut G x z) y :=
      (Set.ncard_le_ncard (fun _ h ↦ (deleteEdges_adj.mp h).1)).trans ht
    refine ⟨z,e,fun h ↦ ?_⟩
    rcases hl.tips hx hy hz' hn h (h.trans hz.symm) with h'|h'
    · exact e.ne h'.symm
    · exact he (h' ▸ e)

end Chvatal.Covers
