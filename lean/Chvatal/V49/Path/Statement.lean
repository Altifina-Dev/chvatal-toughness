import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Hamilton-connectedness and cycles through prescribed edges

A path from one specified vertex to another must visit every vertex
exactly once. For the cycle version, the prescribed edge is unordered
and the starting vertex of the cycle is immaterial.
-/

namespace Chvatal.V49

open SimpleGraph

variable {V : Type*} [DecidableEq V]

def HamiltonConnected (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → ∃ p : G.Walk x y, p.IsHamiltonian

def Through (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ v, ∃ p : G.Walk v v, p.IsHamiltonianCycle ∧ s(x,y) ∈ p.edges

end Chvatal.V49
