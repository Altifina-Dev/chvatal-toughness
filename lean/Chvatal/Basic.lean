import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

/-! The integral threshold version of toughness in Theorem 1.1. -/

namespace Chvatal

/-- Deletion is the induced graph on the complement, including isolated vertices.
On finite graphs we need to test only deletions leaving at least two components. -/
def Tough {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
    t * Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard

end Chvatal
