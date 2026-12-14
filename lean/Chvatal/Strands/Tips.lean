import Chvatal.Strands.Side
import Chvatal.Access.Pairing

/-!
# Recovering paths from a linear forest

Every nonisolated vertex reaches a vertex of degree one. To see this
at a vertex of degree two, cut one incident edge and use the parity
of odd vertices in the component on the near side of the cut.
-/

namespace Chvatal.Strands

open SimpleGraph

variable {V : Type*} [Finite V] {H G : SimpleGraph V} {x y : V}

def oddEnds (H : SimpleGraph V) := {v | (H.neighborSet v).ncard % 2 = 1}

lemma Linear.reaches_tip (h : Linear H) (ha : H.IsAcyclic) (he : H.Adj x y) :
    ∃ z ∈ oddEnds H, H.Reachable x z := by
  have pos := (Set.ncard_pos (Set.toFinite _)).mpr (show (H.neighborSet x).Nonempty from ⟨y, he⟩)
  have := h x
  by_cases hx : x ∈ oddEnds H
  · exact ⟨x, hx, Reachable.rfl⟩
  let D := cut H x y
  have hx' : x ∈ oddEnds D := by
    have hc := cut_degree he x
    rw [hit_self, hit_zero he.ne] at hc
    change (H.neighborSet x).ncard % 2 ≠ 1 at hx
    change ((cut H x y).neighborSet x).ncard % 2 = 1
    omega
  obtain ⟨z, hz, hn, hr⟩ := Access.other_odd (H := D) (D := oddEnds D) (fun _ ↦ Iff.rfl) hx'
  have hy : z ≠ y := fun h' ↦ cut_separates ha he
    ((congrArg (fun t ↦ D.Reachable x t) h').mp hr)
  refine ⟨z, ?_, hr.mono (deleteEdges_le _)⟩
  change ((cut H x y).neighborSet z).ncard % 2 = 1 at hz
  rw [cut_neighbors H hn.symm hy] at hz
  exact hz

structure Components (H : SimpleGraph V) (Q : Set (SwitchPath G)) : Prop where
  pairs : Access.Pairs Q (oddEnds H)
  sub : ∀ p ∈ Q, p.graph ≤ H
  covers : ∀ v, (∃ p ∈ Q, v ∈ p.vertices) ↔ (H.neighborSet v).Nonempty
  edges : ∀ v w, H.Adj v w ↔ ∃ p ∈ Q, p.graph.Adj v w

lemma Linear.components (h : Linear H) (ha : H.IsAcyclic) (sub : H ≤ G) :
    ∃ Q : Set (SwitchPath G), Components H Q := by
  obtain ⟨Q, hQ, inside⟩ := Access.decompose H sub (oddEnds H) (fun _ ↦ Iff.rfl) h
  have eq (p) (hp : p ∈ Q) (v) (hv : v ∈ p.vertices) :
      p.graph.neighborSet v = H.neighborSet v := by
    refine Set.eq_of_subset_of_ncard_le (fun _ e ↦ inside p hp e) ?_
    by_cases he : v ∈ p.ends
    · have hm : v ∈ Access.pairedEnds Q := ⟨p, hp, he⟩
      rw [hQ.ends] at hm
      change (H.neighborSet v).ncard % 2 = 1 at hm
      have := h v
      rw [p.degree_end he]
      omega
    · rw [p.degree_internal hv he]
      exact h v
  have stays (p) (hp : p ∈ Q) (a b) (ha : a ∈ p.vertices) (hr : H.Reachable a b) :
      b ∈ p.vertices := by
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact ha
    | @tail x y _ e ih =>
      have he : y ∈ p.graph.neighborSet x := by rw [eq p hp x ih]; exact e
      exact p.vertex_of_adj (Adj.symm he)
  have cover (v) (hv : (H.neighborSet v).Nonempty) : ∃ p ∈ Q, v ∈ p.vertices := by
    obtain ⟨w, hw⟩ := hv
    obtain ⟨z, hz, hr⟩ := h.reaches_tip ha (show H.Adj v w from hw)
    obtain ⟨p, hp, ht⟩ := (show z ∈ Access.pairedEnds Q from hQ.ends.symm ▸ hz)
    exact ⟨p, hp, stays p hp _ _ (p.ends_subset ht) hr.symm⟩
  refine ⟨Q, hQ, inside, fun v ↦ ⟨?_, cover v⟩, ?_⟩
  · rintro ⟨p, hp, hv⟩
    rw [← eq p hp v hv]
    exact (Set.ncard_pos (Set.toFinite _)).mp (p.degree_pos hv)
  · intro v w
    constructor
    · intro he
      obtain ⟨p, hp, hv⟩ := cover v ⟨w, he⟩
      exact ⟨p, hp, (show w ∈ p.graph.neighborSet v by rw [eq p hp v hv]; exact he)⟩
    · rintro ⟨p, hp, he⟩
      exact inside p hp he

end Chvatal.Strands
