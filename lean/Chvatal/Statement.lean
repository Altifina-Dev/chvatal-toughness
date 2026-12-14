import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card

/-!
# Chvátal's conjecture with a real threshold

This statement can be read and elaborated with Mathlib alone.
The proof in the root module uses the positive integer threshold
in Theorem 1.1.
-/

namespace Chvatal

universe u

/-- Count components on the vertices left after deletion. The inequality
is required for every deletion leaving at least two components. -/
def RealStatement : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    (∀ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
      t * Nat.card (G.induce Sᶜ).ConnectedComponent ≤ (S.ncard : ℝ)) →
    G.IsHamiltonian

end Chvatal
