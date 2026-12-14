import Chvatal.Strands.Complete.Matching

/-!
# Attaching the contacts

There is one new incidence at each contact and one at each position
chosen for the fixed end. A contact now reaches a root by using its
edge to the fixed position, then following the activated strand.
-/

namespace Chvatal.Strands

open SimpleGraph Function
open scoped Classical

variable {V I : Type*} {G H : SimpleGraph V} {U O X : Set V} {c x : I → V}

lemma contact_matching (ic : Injective c) (ix : Injective x)
    (sep : Disjoint (Set.range c) (Set.range x)) (adj : ∀ i, G.Adj (c i) (x i)) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = Set.range c ∪ Set.range x ∧
      (∀ i, M.Adj (c i) (x i)) ∧ ∀ u v, M.Adj u v → u ∈ Set.range c ∨ v ∈ Set.range c := by
  let M : G.Subgraph := {
    verts := Set.range c ∪ Set.range x
    Adj := fun u v ↦ ∃ i, (c i = u ∧ x i = v) ∨ (c i = v ∧ x i = u)
    adj_sub := by
      rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact adj i
      · exact (adj i).symm
    edge_vert := by
      rintro u v ⟨i, h | h⟩
      · exact .inl ⟨i, h.1⟩
      · exact .inr ⟨i, h.2⟩
    symm := ⟨by rintro u v ⟨i, h⟩; exact ⟨i, h.symm⟩⟩ }
  have ne (i j) : c i ≠ x j :=
    sep.ne_of_mem (Set.mem_range_self i) (Set.mem_range_self j)
  have he (i) : M.Adj (c i) (x i) := ⟨i, .inl ⟨rfl, rfl⟩⟩
  refine ⟨M, ?_, rfl, he, ?_⟩
  · rintro u (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨x i, he i, ?_⟩
      rintro y ⟨j, ⟨h, rfl⟩ | ⟨rfl, h⟩⟩
      · exact congrArg x (ic h)
      · exact (ne i j h.symm).elim
    · refine ⟨c i, ⟨i, .inr ⟨rfl, rfl⟩⟩, ?_⟩
      rintro y ⟨j, ⟨h, rfl⟩ | ⟨rfl, h⟩⟩
      · exact (ne j i h).elim
      · exact congrArg c (ix h)
  · rintro u v ⟨i, h | h⟩
    · exact .inl ⟨i, h.1⟩
    · exact .inr ⟨i, h.1⟩

theorem Leads.contacts [Finite V] (h : Leads G U O (Set.range x) H)
    (sep : Disjoint U (Set.range c)) (ic : Injective c) (ix : Injective x)
    (adj : ∀ i, G.Adj (c i) (x i)) :
    ∃ K, Links G U O (Set.range c) K := by
  obtain ⟨M, hm, hv, he, side⟩ := contact_matching ic ix (sep.symm.mono_right h.targets) adj
  have hd {v w} (a : H.Adj v w) : ¬ M.spanningCoe.Adj v w := by
    intro b
    exact (side _ _ b).elim (Set.disjoint_left.mp sep (h.support a))
      (Set.disjoint_left.mp sep (h.support a.symm))
  refine ⟨H ⊔ M.spanningCoe, ⟨sup_le h.sub M.spanningCoe_le, ?_, ?_⟩, sep, h.old⟩
  · intro v
    rw [disjoint_degree hd, matching_degree hm, hv]
    have hh := h.degree v
    by_cases hc : v ∈ Set.range c
    · have hu : v ∉ U := Set.disjoint_right.mp sep hc
      have hx : v ∉ Set.range x := fun he ↦ hu (h.targets he)
      have ho : v ∉ O := fun he ↦ hu (h.old he)
      simp [hc, hu, hx, ho] at hh ⊢
      omega
    simpa only [Set.mem_union, hc, or_false, false_or, ite_false, Nat.add_zero] using hh
  · rintro v (hv | ⟨i, rfl⟩)
    · obtain ⟨y, hy, hr⟩ := h.reaches _ hv
      exact ⟨y, hy, hr.mono le_sup_left⟩
    · obtain ⟨y, hy, hr⟩ := h.reaches _ (h.targets (Set.mem_range_self i))
      exact ⟨y, hy, (Adj.reachable (show (H ⊔ M.spanningCoe).Adj (c i) (x i) from .inr (he i))).trans
        (hr.mono le_sup_left)⟩

end Chvatal.Strands
