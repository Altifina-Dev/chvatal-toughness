import Chvatal.LocalHall.ShortQuota
import Chvatal.Covers.Safe

/-! # The final step of the quota lemma -/

noncomputable section

namespace Chvatal.LocalHall

open SimpleGraph Finset Covers

universe v

def Opening (u : ℕ) : Prop :=
  ∀ {V N : Type v} [Fintype V] [DecidableEq V] [Fintype N] [DecidableEq N]
    {H W P : SimpleGraph V} {d : V → ℕ} (tests : Finset (Finset V)) (n : N → V),
    P ≤ W → W ≤ H → (∀ x, (P.neighborSet x).ncard ≤ 1) →
    (∀ x, 1 ≤ d x ∧ d x ≤ 2) → Safe W (⌈Real.sqrt u⌉₊ - 1) →
    (∀ x, (W.neighborSet x).ncard + {i | n i = x}.ncard = d x) →
    (∀ U ∈ tests, #{i | n i ∈ U} ≤ ⌊(u : ℝ) ^ (0.55 : ℝ) / 2⌋₊) →
    (∀ X ∈ tests, X.card ≤ u) → (∀ x, #{X ∈ tests | x ∈ X} ≤ u^2) →
    ShortForest H P d tests u

end Chvatal.LocalHall
