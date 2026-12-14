import Chvatal.LocalHall.Spaced
import Chvatal.Rotations.Private

/-!
# Input to the spaced cover construction

The short path lemma may use demand one for a vertex with a personal
leaf, which must be outside the target set and the matching. Its
ordinary names are the remaining units of demand.
-/

noncomputable section

namespace Chvatal.LocalHall

open SimpleGraph Finset Rotations

universe v

def ShortForest {V : Type v} [DecidableEq V] (H P : SimpleGraph V) (d : V → ℕ)
    (tests : Finset (Finset V)) (u : ℕ) : Prop :=
  ∃ (N : Type v) (_ : Fintype N) (_ : DecidableEq N) (x : N → V) (W : SimpleGraph V),
    Cover H P d x W ∧
    (∀ X ∈ tests, ({n | x n ∈ X}.ncard : ℝ) ≤ (u : ℝ) ^ (0.55 : ℝ)) ∧
    ∀ x, {y | W.Reachable x y}.ncard ≤ 4 * ⌈Real.sqrt u⌉₊ + 1

def ShortQuota (β γ : ℝ) (t f u M : ℕ) : Prop :=
  ∀ {V : Type v} [Fintype V] [DecidableEq V] {F H P : SimpleGraph V} {A : Set V} {d : V → ℕ}
    (tests : Finset (Finset V)), F ≤ H → P ≤ H →
    (∀ x, (P.neighborSet x).ncard ≤ 1) → (∀ x ∈ A, P.neighborSet x = ∅) →
    (∀ x, 1 ≤ d x ∧ d x ≤ 2) → (∀ x ∈ A, d x = 2) →
    (∀ x, (P.neighborSet x).Nonempty → d x = 2) →
    Expands H A t → (∀ x, (F.neighborSet x).ncard ≤ f) →
    (∀ x, β * (f : ℝ) ≤ (A ∩ F.neighborSet x).ncard) →
    (∀ S : Finset V, S.card ≤ M → ((F.induce (↑S : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * S.card) →
    (∀ X ∈ tests, X.card ≤ u) → (∀ x, #{X ∈ tests | x ∈ X} ≤ u^2) →
    ShortForest H P d tests u

end Chvatal.LocalHall
