import Chvatal.Thinning.Scale
import Chvatal.Thinning.Tails

/-!
# Restricting degrees with independent random trials

`trials` and `trials_of_expectations` are the two counting formulations
of Lemma 2.6. Both use a natural cutoff for sizes of vertex sets. This
file gives the version with real parameters and explicit uniform order of
choice. The subsequent neighboring-sets application is `thin`.
-/

namespace Chvatal.Thinning

open Finset LocalLemma

/-- Lemma 2.6 with the density threshold fixed before the vertex and trial
sets, the distributions and the real cutoff. For each outcome a trial
index contributes once to every count in which it participates. -/
theorem thin_arcs {d : ℝ} (hd : 1 ≤ d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε ≤ ε₀ →
      ∀ {V J : Type*} [Fintype V] [Fintype J] [DecidableEq V] [DecidableEq J]
        (D : ProductLaw (fun _ : J => V)) (tail : J → V) (M : ℝ), 1 ≤ M →
      (∀ j, D.mass j (tail j) = 0) →
      (∀ v, ∑ u, D.weight u *
        ((univ.filter fun j => tail j = v ∨ u j = v).card : ℝ) ≤ d) →
      (∀ X : Finset V, (X.card : ℝ) ≤ M → ∑ u, D.weight u *
        ((univ.filter fun j => tail j ∈ X ∧ u j ∈ X).card : ℝ) ≤ ε * X.card) →
      ∃ u : J → V, (∀ j, 0 < D.mass j (u j)) ∧ (∀ j, u j ≠ tail j) ∧
        (∀ v, ((univ.filter fun j => tail j = v ∨ u j = v).card : ℝ) ≤ 100 * d) ∧
        (∀ X : Finset V, (X.card : ℝ) ≤ M →
          (univ.filter fun j => tail j ∈ X ∧ u j ∈ X).card ≤ 2 * X.card) := by
  refine ⟨threshold d, threshold_pos hd, ?_⟩
  intro ε hε V J _ _ _ _ D tail M hM hloop hi hsmall
  have hm {n : ℕ} : n ≤ ⌊M⌋₊ ↔ (n : ℝ) ≤ M := Nat.le_floor_iff (by linarith)
  obtain ⟨u, hp, hn, hv, hs⟩ := trials_of_expectations D tail (M := ⌊M⌋₊) hd hloop hi
    (fun X hX => (hsmall X (hm.mp hX)).trans (mul_le_mul_of_nonneg_right hε (by positivity)))
  exact ⟨u, hp, hn, hv, fun X hX => hs X (hm.mpr hX)⟩

end Chvatal.Thinning
