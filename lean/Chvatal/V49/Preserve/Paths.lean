import Chvatal.Strands.Complete.Paths

/-!
# Every edge of the restored cover belongs to a root path

The graph after the final join has maximum degree two, and each
component containing an edge reaches a root. At every vertex of a
root path the path uses every incident edge of this graph.
-/

namespace Chvatal.Strands.Leads

open SimpleGraph Access
open scoped Classical

variable {V : Type*} [Finite V] {G H : SimpleGraph V} {U O : Set V}
    (h : Leads G U O ∅ H)

include h

lemma pairs_preserving : ∃ L : Set (SwitchPath G), Pairs L O ∧
    (∀ ⦃x y⦄, H.Adj x y → ∃ p ∈ L, p.graph.Adj x y) ∧
    ∀ x, (∃ p ∈ L, x ∈ p.vertices ∧ x ∉ p.ends) ↔ x ∈ U \ O := by
  obtain ⟨L, hl, sub⟩ := decompose H h.sub O h.boundary h.linear
  have endpoint (p) (hp : p ∈ L) {x} (hx : x ∈ p.ends) : x ∈ O :=
    hl.ends ▸ (show x ∈ pairedEnds L from ⟨p, hp, hx⟩)
  have full (p) (hp : p ∈ L) (v) (hv : v ∈ p.vertices) :
      p.graph.neighborSet v = H.neighborSet v := by
    refine Set.eq_of_subset_of_ncard_le (fun _ e ↦ sub p hp e) ?_
    by_cases he : v ∈ p.ends
    · rw [p.degree_end he]
      exact h.last (endpoint _ hp he)
    · rw [p.degree_internal hv he]
      exact h.linear v
  have stays (p) (hp : p ∈ L) (a b) (ha : a ∈ p.vertices) (hr : H.Reachable a b) :
      b ∈ p.vertices := by
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact ha
    | @tail x y _ e ih =>
      have he : y ∈ p.graph.neighborSet x := by rw [full p hp x ih]; exact e
      exact p.vertex_of_adj (Adj.symm he)
  refine ⟨L, hl, ?_, fun x ↦ ⟨?_, ?_⟩⟩
  · intro x y he
    obtain ⟨v, hv, hr⟩ := h.reaches _ (h.support he)
    obtain ⟨p, hp, hn⟩ := (show v ∈ pairedEnds L from hl.ends.symm ▸ hv)
    have hx := stays p hp _ _ (p.ends_subset hn) hr.symm
    exact ⟨p, hp, (show y ∈ p.graph.neighborSet x by rw [full p hp _ hx]; exact he)⟩
  · rintro ⟨p, hp, hv, hn⟩
    have hh := h.degree x
    rw [← full _ hp _ hv, p.degree_internal hv hn] at hh
    split_ifs at hh <;> first | omega | exact ⟨by assumption, by assumption⟩
  · rintro ⟨hx, hn⟩
    obtain ⟨v, hv, hr⟩ := h.reaches _ hx
    obtain ⟨p, hp, he⟩ := (show v ∈ pairedEnds L from hl.ends.symm ▸ hv)
    exact ⟨p, hp, stays p hp _ _ (p.ends_subset he) hr.symm, fun h ↦ hn (endpoint p hp h)⟩

end Chvatal.Strands.Leads
