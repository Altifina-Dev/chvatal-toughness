import Chvatal.LocalHall.Spaced

/-!
# Restoring a center between consecutive vertices

Replacing an edge by a path of length two through an isolated vertex
preserves the other degrees and the absence of cycles.
-/

noncomputable section

namespace Chvatal.LocalHall

open SimpleGraph Strands

variable {V : Type*} {H : SimpleGraph V} {a b c : V}

def insertCenter (H : SimpleGraph V) (a b c : V) :=
  cut H a b ⊔ edge c a ⊔ edge c b

theorem isolated (h : H.neighborSet c = ∅) (hne : c ≠ a) : ¬ H.Reachable c a := by
  intro hr
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact hne rfl
  | @cons _ x _ he _ =>
    have hh : x ∈ H.neighborSet c := he
    rw [h] at hh
    exact hh

theorem new_edges (e : H.Adj a b) (ha : H.IsAcyclic)
    (hi : H.neighborSet c = ∅) (hca : c ≠ a) (hcb : c ≠ b) :
    ¬ (cut H a b).Reachable c a ∧ ¬ (cut H a b ⊔ edge c a).Reachable c b := by
  have hn : ¬ (cut H a b).Reachable c b := fun h =>
    isolated hi hcb (h.mono (deleteEdges_le _))
  exact ⟨fun h => isolated hi hca (h.mono (deleteEdges_le _)), fun h =>
    hn (not_touched _ (fun h => hn h.symm) (fun h => cut_separates ha e h.symm) h.symm).symm⟩

theorem insertCenter_acyclic (e : H.Adj a b) (ha : H.IsAcyclic)
    (hi : H.neighborSet c = ∅) (hca : c ≠ a) (hcb : c ≠ b) :
    (insertCenter H a b c).IsAcyclic := by
  obtain ⟨h₁,h₂⟩ := new_edges e ha hi hca hcb
  exact ((ha.anti (deleteEdges_le _)).sup_edge_of_not_reachable h₁).sup_edge_of_not_reachable h₂

theorem insertCenter_degree [Finite V] (e : H.Adj a b) (ha : H.IsAcyclic)
    (hi : H.neighborSet c = ∅) (hca : c ≠ a) (hcb : c ≠ b) (x : V) (hx : x ≠ c) :
    ((insertCenter H a b c).neighborSet x).ncard = (H.neighborSet x).ncard := by
  obtain ⟨h₁,h₂⟩ := new_edges e ha hi hca hcb
  unfold insertCenter
  rw [add_degree hcb (fun h => h₂ h.reachable), add_degree hca (fun h => h₁ h.reachable),
    hit_zero hx]
  have := cut_degree e x
  omega

theorem insertCenter_neighbors (hi : H.neighborSet c = ∅) (hca : c ≠ a) (hcb : c ≠ b) :
    (insertCenter H a b c).neighborSet c = {a,b} := by
  have h (x) (hx : c ≠ x) : (edge c x).neighborSet c = {x} := by
    ext z
    simp [mem_neighborSet, edge_adj, hx]
    exact fun he => he ▸ hx
  unfold insertCenter
  rw [neighborSet_sup, neighborSet_sup, cut_neighbors _ hca hcb, hi, h _ hca, h _ hcb]
  simp [Set.pair_comm]

theorem insertCenter_old {x y : V} (hx : x ≠ c) (hy : y ≠ c) :
    (insertCenter H a b c).Adj x y ↔ H.Adj x y ∧ s(x,y) ≠ s(a,b) := by
  simp [insertCenter, edge_adj, hx, hy, cut]

theorem insertCenter_other {x : V} (hx : x ≠ c) (hxa : x ≠ a) (hxb : x ≠ b) :
    (insertCenter H a b c).neighborSet x = H.neighborSet x := by
  unfold insertCenter
  rw [add_neighbors _ hx hxb, add_neighbors _ hx hxa, cut_neighbors _ hxa hxb]

end Chvatal.LocalHall
