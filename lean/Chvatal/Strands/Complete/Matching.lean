import Chvatal.Strands.Complete.Links
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Attaching a matching to the displaced ends

Every matching edge has at least one endpoint in Q. Adding the edge
therefore does not repeat a strand edge. The new roots in Q already
lead to switches, and every strand vertex retains its former route.
-/

namespace Chvatal.Strands

open SimpleGraph
open scoped Classical

variable {V : Type*} {G H J : SimpleGraph V} {U O X Z Q : Set V} {N : G.Subgraph}

lemma matching_degree (h : N.IsMatching) (v) :
    (N.spanningCoe.neighborSet v).ncard = if v ∈ N.verts then 1 else 0 := by
  by_cases hv : v ∈ N.verts
  · obtain ⟨w, hw, unique⟩ := h hv
    have hh : N.spanningCoe.neighborSet v = {w} := by
      ext y
      exact ⟨fun hy ↦ unique y hy, fun h ↦ (show y = w from h).symm ▸ hw⟩
    rw [hh, Set.ncard_singleton, ite_eq_left hv]
  have hh : N.spanningCoe.neighborSet v = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ e ↦ hv (N.edge_vert e)
  rw [hh, Set.ncard_empty, ite_eq_right hv]

variable [Finite V]

lemma disjoint_degree (hd : ∀ {u v}, H.Adj u v → ¬J.Adj u v) (v) :
    ((H ⊔ J).neighborSet v).ncard = (H.neighborSet v).ncard + (J.neighborSet v).ncard := by
  rw [neighborSet_sup]
  exact Set.ncard_union_eq (Set.disjoint_left.mpr fun _ e ↦ hd e)

theorem Leads.matching (h : Leads G U O (X ∪ Z) H) (sep : Disjoint U Q)
    (dis : Disjoint X Z) (matching : N.IsMatching) (verts : N.verts = Q ∪ Z)
    (assigned : ∀ v ∈ Z, ∃ w ∈ Q, N.Adj v w) :
    Leads G (U ∪ Q) (O ∪ Q) X (H ⊔ N.spanningCoe) := by
  have hd {v w} (he : H.Adj v w) : ¬ N.spanningCoe.Adj v w := by
    intro e
    have hv := N.edge_vert e
    rw [verts] at hv
    obtain ⟨y, hy, hy'⟩ := assigned _ (hv.resolve_left
      (Set.disjoint_left.mp sep (h.support he)))
    have eq := matching.eq_of_adj_left hy' e
    exact Set.disjoint_left.mp sep (h.support he.symm) (eq ▸ hy)
  refine ⟨sup_le h.sub N.spanningCoe_le, ?_, ?_⟩
  · intro v
    rw [disjoint_degree hd, matching_degree matching, verts]
    have hh := h.degree v
    by_cases hq : v ∈ Q
    · have hu : v ∉ U := Set.disjoint_right.mp sep hq
      have hx : v ∉ X ∪ Z := fun he ↦ hu (h.targets he)
      have hx' : v ∉ X := fun he ↦ hx (.inl he)
      have ho : v ∉ O := fun he ↦ hu (h.old he)
      simp [hq, hu, hx, hx', ho] at hh ⊢
      omega
    by_cases hz : v ∈ Z
    · have hx : v ∉ X := Set.disjoint_right.mp dis hz
      simpa only [Set.mem_union, hz, hx, hq, or_true, false_or, or_false,
        ite_true, ite_false, Nat.add_zero] using hh
    simpa only [Set.mem_union, hz, hq, or_false, false_or, ite_false, Nat.add_zero] using hh
  · rintro v (hv | hv)
    · obtain ⟨y, hy, hr⟩ := h.reaches _ hv
      exact ⟨y, .inl hy, hr.mono le_sup_left⟩
    · exact ⟨v, .inr hv, Reachable.rfl⟩

end Chvatal.Strands
