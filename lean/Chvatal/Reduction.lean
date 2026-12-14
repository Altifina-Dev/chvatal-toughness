import Chvatal.Toughness
import Chvatal.Switches

/-!
# Reduction to the spanning construction

The remaining existence claim is an explicit hypothesis. This file does
not assert the existence of the switch system in a tough graph.
-/

namespace Chvatal

open SimpleGraph

universe u

/-- The properties of the host available before the partition in Section 10. -/
structure Host {V : Type u} (G : SimpleGraph V) (t : ℕ) : Prop where
  tough : Tough G t
  noncomplete : G ≠ ⊤
  order : 2 * t + 2 ≤ Nat.card V
  connected : G.Connected
  degree : ∀ x : V, 2 * t ≤ (G.neighborSet x).ncard
  expansion : ∀ I : Set V, G.IsIndepSet I → t * I.ncard ≤ (neighbors G I).ncard

theorem host_of_tough {V : Type u} [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 0 < t) (h : Tough G t) (hG : G ≠ ⊤) : Host G t := by
  have hn := h.order_of_not_top hG
  have hn' : 2 * t + 1 ≤ Nat.card V := by omega
  have : Nonempty V := Nat.card_pos_iff.mp (by omega) |>.1
  exact ⟨h, hG, hn, h.connected ht, h.min_degree hn', fun _ ↦ h.independent_expansion hn'⟩

/-- The open construction problem, with all constants uniform in the host.
The indices enumerate the switches and the paths outside them. -/
def SpanningConstruction : Prop :=
  ∃ t : ℕ, 0 < t ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Host G t → ∃ I J : Type u, Nonempty (SwitchAssembly G I J)

/-- Complete graphs are handled directly. For every other graph the paths
supplied by the construction are sufficient to close the cycle. -/
theorem conjecture_of_spanningConstruction (h : SpanningConstruction.{u}) :
    Conjecture.{u} := by
  obtain ⟨t, ht, hs⟩ := h
  refine ⟨t, ht, ?_⟩
  intro V _ _ G hn htough
  by_cases hc : G = ⊤
  · subst G
    exact isHamiltonian_top hn
  obtain ⟨I, J, ⟨M⟩⟩ := hs G (host_of_tough ht htough hc)
  exact M.isHamiltonian

end Chvatal
