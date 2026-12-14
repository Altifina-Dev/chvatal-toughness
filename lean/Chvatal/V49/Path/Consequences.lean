import Chvatal.V49.Path

/-!
# Consequences of the path statement

For three or more vertices a Hamilton path between adjacent vertices
closes to a Hamilton cycle using their edge. The converse for arbitrary
endpoints uses the single-edge augmentation. Relabeling preserves both
the path statement and the prescribed-cycle statement.
-/

namespace Chvatal.V49

open SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V}

theorem HamiltonConnected.map (h : HamiltonConnected G)
    (f : G →g H) (hf : Function.Bijective f) : HamiltonConnected H := by
  intro a b hab
  obtain ⟨x, rfl⟩ := hf.surjective a
  obtain ⟨y, rfl⟩ := hf.surjective b
  obtain ⟨p, hp⟩ := h x y (fun he ↦ hab (congrArg f he))
  exact ⟨p.map f, hp.map f hf⟩

theorem Through.map (h : Through G x y) (f : G →g H) (hf : Function.Bijective f) :
    Through H (f x) (f y) := by
  obtain ⟨v, p, hp, he⟩ := h
  refine ⟨f v, p.map f, hp.map hf, ?_⟩
  rw [Walk.edges_map]
  exact List.mem_map.mpr ⟨s(x,y), he, rfl⟩

theorem HamiltonConnected.explicit (h : HamiltonConnected G) {x y} (hne : x ≠ y) :
    ∃ p : G.Walk x y, p.support.Nodup ∧ ∀ z, z ∈ p.support := by
  obtain ⟨p, hp⟩ := h x y hne
  exact ⟨p, hp.isPath.support_nodup, hp.mem_support⟩

theorem hamiltonConnected_iff_explicit :
    HamiltonConnected G ↔ ∀ x y, x ≠ y →
      ∃ p : G.Walk x y, p.support.Nodup ∧ ∀ z, z ∈ p.support := by
  refine ⟨fun h _ _ hne ↦ h.explicit hne, ?_⟩
  intro h x y hne
  obtain ⟨p, hp, ha⟩ := h x y hne
  exact ⟨p, (Walk.IsPath.mk' hp).isHamiltonian_of_mem ha⟩

variable [Fintype V]

theorem close_path (hn : 3 ≤ Fintype.card V) (e : G.Adj x y)
    {p : G.Walk x y} (h : p.IsHamiltonian) : Through G x y := by
  have he : s(y,x) ∉ p.edges := by
    rw [Sym2.eq_swap]
    intro he
    have := h.isPath.length_eq_one_of_mem_edges he
    have := h.length_eq
    omega
  have hc := (Walk.cons_isCycle_iff p e.symm).mpr ⟨h.isPath, he⟩
  refine ⟨y, Walk.cons e.symm p, spanning_isHamiltonianCycle hc ?_, ?_⟩
  · intro v
    rw [Walk.support_cons]
    exact List.mem_cons_of_mem _ (h.mem_support v)
  · rw [Walk.edges_cons, Sym2.eq_swap]
    exact List.mem_cons_self

theorem HamiltonConnected.through (h : HamiltonConnected G) (hn : 3 ≤ Fintype.card V)
    (he : G.Adj x y) : Through G x y := by
  obtain ⟨_, hp⟩ := h x y he.ne
  exact close_path hn he hp

theorem hamiltonConnected_iff_augmented (hn : 3 ≤ Fintype.card V) :
    HamiltonConnected G ↔ ∀ x y, x ≠ y → Through (G ⊔ edge x y) x y := by
  refine ⟨?_, fun h x y hne ↦ (h x y hne).open_added_edge⟩
  intro h x y hne
  have he : (G ⊔ edge x y).Adj x y :=
    .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, hne⟩)
  exact (h.map (Hom.ofLE (show G ≤ G ⊔ edge x y from le_sup_left))
    Function.bijective_id).through hn he

end Chvatal.V49
