import Chvatal.Strands.Input
import Chvatal.Switches

/-!
# Ends in a component of maximum degree two

If a component contains two distinct vertices of degree at most one,
a simple path between them already uses every edge of the component.
Thus a third such vertex would have to be one of its ends.
-/

namespace Chvatal.Strands

open SimpleGraph

variable {V : Type*} {H G : SimpleGraph V} {x y z : V}

def Linear (H : SimpleGraph V) := ∀ x, (H.neighborSet x).ncard ≤ 2

def Tip (H : SimpleGraph V) (x : V) := (H.neighborSet x).ncard ≤ 1

variable [Finite V]

lemma Linear.saturated (d : Linear H) (p : SwitchPath H) (h : ∀ v ∈ p.ends, Tip H v)
    (hx : x ∈ p.vertices) (e : H.Adj x y) : y ∈ p.vertices := by
  have sub : p.graph ≤ H := p.walk.toSubgraph.spanningCoe_le
  have eq : p.graph.neighborSet x = H.neighborSet x := by
    refine Set.eq_of_subset_of_ncard_le (fun _ f ↦ sub f) ?_
    by_cases he : x ∈ p.ends
    · rw [p.degree_end he]
      exact h x he
    · rw [p.degree_internal hx he]
      exact d x
  have he : y ∈ p.graph.neighborSet x := eq.symm ▸ (show y ∈ H.neighborSet x from e)
  exact p.vertex_of_adj (Adj.symm he)

lemma Linear.whole_path (d : Linear H) (p : SwitchPath H) (h : ∀ v ∈ p.ends, Tip H v)
    (hr : H.Reachable p.src z) : z ∈ p.vertices := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact p.ends_subset (.inl rfl)
  | tail _ e ih => exact d.saturated p h ih e

lemma Linear.tips (d : Linear H) (hx : Tip H x) (hy : Tip H y) (hz : Tip H z)
    (hn : x ≠ y) (hr : H.Reachable x y) (hs : H.Reachable x z) : z = x ∨ z = y := by
  obtain ⟨w, hw⟩ := hr.exists_isPath
  let p : SwitchPath H := ⟨x, y, w, hw, hn⟩
  have h (v) (hv : v ∈ p.ends) : Tip H v := by
    rcases hv with rfl | rfl
    · exact hx
    · exact hy
  have hv := d.whole_path p h hs
  change z ∈ p.ends
  by_contra he
  have sub : p.graph ≤ H := w.toSubgraph.spanningCoe_le
  have le : (p.graph.neighborSet z).ncard ≤ 1 :=
    (Set.ncard_le_ncard (fun _ f ↦ sub f)).trans hz
  rw [p.degree_internal hv he] at le
  omega

lemma Linear.other (d : Linear H) (hx : Tip H x) :
    {z | H.Reachable x z ∧ z ≠ x ∧ Tip H z}.Subsingleton := by
  rintro a ⟨ha, ha', ht⟩ b ⟨hb, hb', hu⟩
  exact ((d.tips hx ht hu ha'.symm ha hb).resolve_left hb').symm

end Chvatal.Strands
