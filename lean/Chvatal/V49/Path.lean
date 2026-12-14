import Chvatal.V49.Cycle
import Chvatal.Reduction

/-!
# Reduction to a noncomplete host with a prescribed edge

If the requested endpoints are not adjacent, add their edge first.
Toughness is monotone under this addition. A complete graph, either
original or obtained by adding that last edge, is handled by permuting
a cyclic enumeration so that the desired vertices are consecutive.
-/

namespace Chvatal.V49

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : ℕ}

theorem through_top (hn : 3 ≤ Fintype.card V) {x y : V} (hne : x ≠ y) :
    Through (⊤ : SimpleGraph V) x y := by
  let : Nontrivial V := ⟨x, y, hne⟩
  obtain ⟨p, hp⟩ := (isHamiltonian_top hn).exists_isHamiltonianCycle x
  let e := Equiv.swap p.snd y
  have hx : e x = x := Equiv.swap_apply_of_ne_of_ne (p.adj_snd hp.not_nil).ne hne
  have hy : e p.snd = y := Equiv.swap_apply_left _ _
  let f : (⊤ : SimpleGraph V) →g (⊤ : SimpleGraph V) :=
    ⟨e, fun {_ _} h ↦ (top_adj _ _).mpr (e.injective.ne h.ne)⟩
  refine ⟨f x, p.map f, hp.map (f := f) e.bijective, ?_⟩
  rw [Walk.edges_map]
  refine List.mem_map.mpr ⟨s(x,p.snd), ?_, ?_⟩
  · exact Walk.adj_toSubgraph_iff_mem_edges.mp (p.toSubgraph_adj_snd hp.not_nil)
  · change s(e x, e p.snd) = s(x,y)
    rw [hx, hy]

theorem through_of_host (ht : 0 < t)
    (build : ∀ G : SimpleGraph V, Host G t → ∀ x y, G.Adj x y → Through G x y)
    (hn : 3 ≤ Fintype.card V) (h : Tough G t) {x y : V} (he : G.Adj x y) :
    Through G x y := by
  by_cases hc : G = ⊤
  · subst G
    exact through_top hn he.ne
  exact build G (host_of_tough ht h hc) x y he

theorem hamiltonConnected_of_host (ht : 0 < t)
    (build : ∀ G : SimpleGraph V, Host G t → ∀ x y, G.Adj x y → Through G x y)
    (hn : 3 ≤ Fintype.card V) (h : Tough G t) : HamiltonConnected G := by
  intro x y hne
  have he : (G ⊔ edge x y).Adj x y :=
    .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, hne⟩)
  exact (through_of_host ht build hn (h.supergraph le_sup_left) he).open_added_edge

theorem hamiltonConnected_top (hn : 3 ≤ Fintype.card V) :
    HamiltonConnected (⊤ : SimpleGraph V) := by
  intro x y hne
  obtain ⟨p, hp, _⟩ := (through_top hn hne).open_edge
  exact ⟨p, hp⟩

end Chvatal.V49
