import Chvatal.Strands.Complete.Join

/-!
# Recovering the complete pairing of roots

The parity decomposition of a graph of maximum degree two may omit
cycles. Here every covered vertex reaches a root. The path of the root
already uses every incident edge there and at all of its other vertices.
It must therefore contain the given vertex.
-/

namespace Chvatal.Strands.Leads

open SimpleGraph Access
open scoped Classical

variable {V : Type*} [Finite V] {G H : SimpleGraph V} {U O : Set V}
    (h : Leads G U O ∅ H)

include h

omit [Finite V] in
lemma boundary : Boundary H O := by
  intro v
  have hh := h.degree v
  simp only [Set.notMem_empty, ite_false, Nat.add_zero] at hh
  by_cases ho : v ∈ O
  · rw [ite_eq_left ho, ite_eq_left (h.old ho)] at hh
    exact iff_of_true (by omega) ho
  rw [ite_eq_right ho] at hh
  exact iff_of_false (by split_ifs at hh <;> omega) ho

lemma pairs : ∃ L : Set (SwitchPath G), Pairs L O ∧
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
  refine ⟨L, hl, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp, hv, hn⟩
    have hh := h.degree x
    rw [← full _ hp _ hv, p.degree_internal hv hn] at hh
    split_ifs at hh <;> first | omega | exact ⟨by assumption, by assumption⟩
  · rintro ⟨hx, hn⟩
    obtain ⟨v, hv, hr⟩ := h.reaches _ hx
    obtain ⟨p, hp, he⟩ := (show v ∈ pairedEnds L from hl.ends.symm ▸ hv)
    exact ⟨p, hp, stays p hp _ _ (p.ends_subset he) hr.symm, fun h ↦ hn (endpoint p hp h)⟩

end Chvatal.Strands.Leads
