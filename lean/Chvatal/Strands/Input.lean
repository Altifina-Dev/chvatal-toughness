import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The two inputs from short path covers

The ambient graph is on all vertices. Only vertices of A are used by
the initial cover, so isolated vertices outside A are ignored.
In the test bound each singleton need only be counted once.
-/

namespace Chvatal.Strands

open SimpleGraph

variable {V : Type*}

def tips (H : SimpleGraph V) (A : Set V) := {x | x ∈ A ∧ (H.neighborSet x).ncard ≤ 1}

/-- The empty-matching instance of the quota lemma, with a bound on
edge length and a bound on end positions in each test. -/
structure ShortCover (G : SimpleGraph V) (A : Set V) (tests : Set (Set V))
    (length quota : ℕ) (H : SimpleGraph V) : Prop where
  sub : H ≤ G
  support : ∀ x y, H.Adj x y → x ∈ A
  acyclic : H.IsAcyclic
  degree : ∀ x, (H.neighborSet x).ncard ≤ 2
  size : ∀ x ∈ A, {y | H.Reachable x y}.ncard ≤ length + 1
  few : ∀ B ∈ tests, (B ∩ tips H A).ncard ≤ quota

/-- Distinct outneighbors for all parents in D, assigned along edges
of K with their other ends in W. -/
structure Private (K : SimpleGraph V) (D W : Set V) (n : ℕ) where
  child : D × Fin n ↪ V
  target : ∀ a, child a ∈ W
  adj : ∀ a, K.Adj a.1.val (child a)

end Chvatal.Strands
