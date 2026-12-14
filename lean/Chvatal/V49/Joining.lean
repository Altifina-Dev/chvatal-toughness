import Chvatal.V49.Cycle
import Chvatal.Switches

/-!
# Joining the cycles while retaining all exterior edges

The switch argument supplies a connected two-factor. A Hamilton cycle
in that two-factor uses all of its edges, since at each vertex it already
uses both neighbors. One simultaneous choice therefore works for every
prescribed edge of the exterior paths.
-/

namespace Chvatal

open SimpleGraph

variable {V I J : Type*} [Finite V] [DecidableEq V] {G F : SimpleGraph V}

theorem V49.cycle_of_factor (sub : F ≤ G) (conn : F.Connected)
    (degree : ∀ v, (F.neighborSet v).ncard = 2) :
    ∃ v, ∃ p : G.Walk v v, p.IsHamiltonianCycle ∧ p.toSubgraph.spanningCoe = F := by
  obtain ⟨v⟩ := conn.nonempty
  obtain ⟨q, hq⟩ := exists_isHamiltonianCycle conn degree v
  have full (u) : q.toSubgraph.neighborSet u = F.neighborSet u := by
    refine Set.eq_of_subset_of_ncard_le (fun _ e ↦ q.toSubgraph.adj_sub e) ?_
    rw [hq.isCycle.ncard_neighborSet_toSubgraph_eq_two (hq.mem_support u), degree]
  have edges (e) (he : e ∈ q.edges) : e ∈ G.edgeSet :=
    edgeSet_mono sub (q.edges_subset_edgeSet he)
  refine ⟨v, q.transfer G edges, (Walk.isHamiltonianCycle_transfer edges).mpr hq, ?_⟩
  ext x y
  rw [Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges,
    Walk.edges_transfer, ← Walk.adj_toSubgraph_iff_mem_edges]
  exact Set.ext_iff.mp (full x) y

namespace SwitchAssembly

variable (M : SwitchAssembly G I J)

theorem joined_cycle :
    ∃ (σ : I → Bool) (v : V) (p : G.Walk v v),
      p.IsHamiltonianCycle ∧ p.toSubgraph.spanningCoe = M.factor σ := by
  obtain ⟨σ, conn⟩ := exists_connected_switch_state M.factor
    (fun i ↦ (M.switches i).vertices) M.links M.connected
    (fun σ {_} _ ↦ M.factor_degree σ _) M.change M.cover M.link
  exact ⟨σ, V49.cycle_of_factor (M.factor_le σ) conn (M.factor_degree σ)⟩

theorem exterior_cycle :
    ∃ v, ∃ p : G.Walk v v, p.IsHamiltonianCycle ∧
      ∀ j, (M.exterior j).graph ≤ p.toSubgraph.spanningCoe := by
  obtain ⟨σ, v, p, hp, eq⟩ := M.joined_cycle
  exact ⟨v, p, hp, fun j ↦ by rw [eq]; exact M.exterior_le σ j⟩

theorem through (j : J) {x y : V} (he : (M.exterior j).graph.Adj x y) :
    V49.Through G x y := by
  obtain ⟨v, p, hp, sub⟩ := M.exterior_cycle
  exact ⟨v, p, hp, Walk.adj_toSubgraph_iff_mem_edges.mp (sub j he)⟩

end SwitchAssembly

end Chvatal
