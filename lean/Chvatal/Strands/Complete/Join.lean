import Chvatal.Strands.Complete.Matching

/-!
# Joining the final path cover at the contacts

A link cannot contain an edge between contacts. Such an edge would be
a whole component avoiding the roots. Consequently the edges of the path
cover are disjoint from the link edges, even between two contacts in the
same module.
-/

namespace Chvatal.Strands

open SimpleGraph
open scoped Classical

variable {V : Type*} {G H P : SimpleGraph V} {U O T R : Set V}

lemma Leads.linear (h : Leads G U O T H) : Linear H := by
  intro x
  have hh := h.degree x
  split_ifs at hh <;> omega

lemma Leads.first (h : Leads G U O T H) {x} (hx : x ∈ T) : Tip H x := by
  have hh := h.degree x
  rw [ite_eq_left hx, ite_eq_left (h.targets hx)] at hh
  unfold Tip
  omega

lemma Leads.last (h : Leads G U O T H) {x} (hx : x ∈ O) : Tip H x := by
  have hh := h.degree x
  rw [ite_eq_left hx, ite_eq_left (h.old hx)] at hh
  unfold Tip
  omega

variable [Finite V]

lemma Links.no_edge (h : Links G U O T H) {x y} (hx : x ∈ T) (hy : y ∈ T) :
    ¬ H.Adj x y := by
  intro e
  obtain ⟨z, hz, hr⟩ := h.reaches x (.inr hx)
  rcases h.linear.tips (h.first hx) (h.first hy) (h.last hz) e.ne e.reachable hr with rfl | rfl
  · exact Set.disjoint_left.mp h.apart (h.old hz) hx
  · exact Set.disjoint_left.mp h.apart (h.old hz) hy

lemma Links.join (h : Links G U O T H) (p : Original G R P)
    (ends : tips P R = T) (sep : Disjoint U R) :
    Leads G (U ∪ R) O ∅ (H ⊔ P) := by
  have hd {x y} (e : H.Adj x y) : ¬P.Adj x y := by
    intro a
    exact h.no_edge ((h.support e).resolve_left (Set.disjoint_right.mp sep (p.support _ _ a)))
      ((h.support e.symm).resolve_left (Set.disjoint_right.mp sep (p.support _ _ a.symm))) e
  have sub : T ⊆ R := ends ▸ (show tips P R ⊆ R from fun _ hv ↦ hv.1)
  refine ⟨sup_le h.sub p.sub, ?_, ?_⟩
  · intro x
    rw [disjoint_degree hd]
    have h₁ := h.degree x
    have h₂ := p.degree x
    rw [ends] at h₂
    by_cases ht : x ∈ T
    · have hr := sub ht
      have hu := Set.disjoint_right.mp sep hr
      simp only [Set.mem_union, ht, hr, hu, or_true, ite_true, Set.notMem_empty,
        ite_false] at h₁ h₂ ⊢
      omega
    by_cases hr : x ∈ R
    · have hu := Set.disjoint_right.mp sep hr
      simp only [Set.mem_union, ht, hr, hu, or_true, or_false, ite_true, Set.notMem_empty,
        ite_false] at h₁ h₂ ⊢
      omega
    simp only [Set.mem_union, ht, hr, or_false, Set.notMem_empty, ite_false] at h₁ h₂ ⊢
    omega
  · rintro x (hx | hx)
    · obtain ⟨y, hy, hr⟩ := h.reaches x (.inl hx)
      exact ⟨y, hy, hr.mono le_sup_left⟩
    · obtain ⟨u, hu⟩ := p.positive x hx
      obtain ⟨v, hv, hr⟩ := p.linear.reaches_tip p.acyclic (show P.Adj x u from hu)
      rw [p.odd, ends] at hv
      obtain ⟨y, hy, hy'⟩ := h.reaches v (.inr hv)
      exact ⟨y, hy, (hr.mono le_sup_right).trans (hy'.mono le_sup_left)⟩

end Chvatal.Strands
