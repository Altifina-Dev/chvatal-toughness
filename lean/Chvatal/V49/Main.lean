import Chvatal.V49.Modules
import Chvatal.V49.Setup

/-!
# Hamilton-connectedness at an absolute toughness threshold

The marked construction chooses its threshold before the vertex set,
the graph and both endpoints. This gives the conclusion of v49 with an
existential threshold. The numerical bound in Theorem 1.2 requires
additional estimates.
-/

namespace Chvatal.V49

open SimpleGraph

universe u

theorem exists_bound : ∃ t : ℕ, 0 < t ∧ Works.{u} t :=
  connected_bound V49.construction

noncomputable def threshold : ℕ := Classical.choose exists_bound.{0}

theorem threshold_pos : 0 < threshold := (Classical.choose_spec exists_bound.{0}).1

theorem connected : Works.{u} threshold :=
  Works.lift (Classical.choose_spec exists_bound.{0}).2

theorem prescribed_cycle {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hn : 3 ≤ Fintype.card V) (ht : Tough G threshold) {x y : V} (he : G.Adj x y) :
    Through G x y := (connected G hn ht).through hn he

/-- A single positive integer works for every finite graph. The walk
starts at x, ends at y and visits each vertex exactly once. -/
theorem hamilton_connected :
    ∃ t : ℕ, 0 < t ∧ ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      3 ≤ Nat.card V →
      (∀ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
        t * Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard) →
      ∀ x y, x ≠ y → ∃ p : G.Walk x y, p.support.Nodup ∧ ∀ z, z ∈ p.support := by
  classical
  refine ⟨threshold,threshold_pos,?_⟩
  intro V _ G hn ht x y hxy
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hn
  exact (connected G hn ht).explicit hxy

theorem real_hamilton_connected :
    ∃ t : ℝ, 0 < t ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      3 ≤ Fintype.card V →
      (∀ S : Set V, 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
        t * Nat.card (G.induce Sᶜ).ConnectedComponent ≤ (S.ncard : ℝ)) →
      HamiltonConnected G := by
  refine ⟨(threshold : ℝ),by exact_mod_cast threshold_pos,?_⟩
  intro V _ _ G hn ht
  apply connected G hn
  intro S hs
  exact_mod_cast ht S hs

end Chvatal.V49
