import Chvatal.V49.Path.Statement
import Chvatal.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Opening a prescribed edge

Start a Hamilton cycle at y and orient it so the next vertex is x.
Removing its first edge gives a Hamilton path from x to y. Even if the
cycle was constructed after adding the edge xy, the path lies wholly
in the original graph.
-/

namespace Chvatal.V49

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}

lemma spanning_isHamiltonianCycle {p : G.Walk y y} (hc : p.IsCycle)
    (all : ∀ v, v ∈ p.support) : p.IsHamiltonianCycle := by
  refine ⟨hc, hc.isPath_tail.isHamiltonian_of_mem (fun v ↦ ?_)⟩
  rw [Walk.support_tail_of_not_nil _ hc.not_nil]
  rcases p.mem_support_iff.mp (all v) with rfl | hv
  · exact p.end_mem_tail_support hc.not_nil
  · exact hv

lemma Through.orient (h : Through G x y) :
    ∃ p : G.Walk y y, p.IsHamiltonianCycle ∧ p.snd = x := by
  obtain ⟨v, q, hq, he⟩ := h
  let a := q.rotate y (hq.mem_support y)
  have ha : a.IsHamiltonianCycle := Walk.isHamiltonianCycle_rotate _ |>.mpr hq
  have eh : a.toSubgraph.Adj y x := by
    rw [Walk.adj_toSubgraph_iff_mem_edges, Sym2.eq_swap]
    exact (q.rotate_edges y (hq.mem_support y)).perm.mem_iff.mpr he
  obtain ⟨p, hp, hx, hv⟩ := ha.isCycle.exists_isCycle_snd_verts_eq eh
  refine ⟨p, spanning_isHamiltonianCycle hp ?_, hx⟩
  intro z
  rw [← p.mem_verts_toSubgraph, hv, a.mem_verts_toSubgraph]
  exact ha.mem_support z

lemma Through.open_edge (h : Through G x y) :
    ∃ p : G.Walk x y, p.IsHamiltonian ∧ s(x,y) ∉ p.edges := by
  obtain ⟨p, hp, hx⟩ := h.orient
  subst x
  have hc : (Walk.cons (p.adj_snd hp.not_nil) p.tail).IsCycle := by
    rw [p.cons_tail_eq hp.not_nil]
    exact hp.isCycle
  exact ⟨p.tail, hp.isHamiltonian_tail, by
    rw [Sym2.eq_swap]
    exact ((Walk.cons_isCycle_iff _ _).mp hc).2⟩

theorem Through.open_added_edge [Finite V] (h : Through (G ⊔ edge x y) x y) :
    ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨p, hp, hn⟩ := h.open_edge
  have sub : ∀ e, e ∈ p.edges → e ∈ G.edgeSet := by
    intro e he
    have hh := p.edges_subset_edgeSet he
    rw [edgeSet_sup] at hh
    exact hh.resolve_right (fun hs ↦ hn ((show e = s(x,y) from edgeSet_edge_subset hs) ▸ he))
  exact ⟨p.transfer G sub, (Walk.isHamiltonian_transfer sub).mpr hp⟩

end Chvatal.V49
