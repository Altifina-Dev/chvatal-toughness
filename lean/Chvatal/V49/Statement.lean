import Chvatal.V49.Path.Statement
import Chvatal.Basic

/-!
# Theorem 1.2 in the 13 December v49 manuscript

The statement distinguishes a specified numerical bound from existence
of an absolute bound. Both ask for every ordered pair of distinct
endpoints, including nonadjacent pairs.
-/

namespace Chvatal.V49

universe u

def Works (t : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → Tough G t → HamiltonConnected G

/-- The precise numerical assertion of Theorem 1.2. -/
def Theorem_1_2 : Prop := Works.{u} (10 ^ 52)

end Chvatal.V49
