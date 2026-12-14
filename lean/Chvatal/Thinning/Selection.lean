import Chvatal.Thinning.Trials

/-!
# Lemma 2.6 on thinning independent arcs

An explicit small-set expectation threshold depends only on the expected
degree bound. The selected outcome has positive mass at each trial.
-/

noncomputable section

namespace Chvatal.Thinning

open Finset LocalLemma

/-- An admissible upper bound on the small-set density in expectation. -/
def threshold (d : ℝ) : ℝ := 1 / (2 * price d)

theorem threshold_pos {d : ℝ} (hd : 1 ≤ d) : 0 < threshold d := by
  have hp := zero_lt_one.trans_le (price_ge_one hd)
  unfold threshold
  positivity

variable {J V : Type*} [Fintype J] [Fintype V] [DecidableEq J] [DecidableEq V]
    (D : ProductLaw (fun _ : J => V))

/-- The expected number of chosen specifications from any set is indeed
the weighted average of how many such specifications occur. -/
theorem expected_eq (E : Finset (J × V)) :
    expected D E = ∑ u, D.weight u * ((draw u ∩ E).card : ℝ) := by
  classical
  have hm (e : J × V) :
      D.mass e.1 e.2 = ∑ u, if e ∈ draw u then D.weight u else 0 := by
    let z : J → V := fun _ => e.2
    have hh := D.prob_prescribed {e.1} z
    rw [prod_singleton] at hh
    change (∑ u, if u ∈ prescribed {e.1} z then D.weight u else 0) = D.mass e.1 e.2 at hh
    rw [← hh]
    refine sum_congr rfl ?_
    intro u _
    simp [prescribed, z]
  unfold expected
  rw [sum_congr rfl (fun e _ => hm e), sum_comm]
  refine sum_congr rfl ?_
  intro u _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, inter_comm]
  congr 2

/-- Lemma 2.6 with an explicit positive threshold. Each trial has a fixed
tail and any finite distribution of heads. The two counts retain multiplicity
by counting trial indices. A zero-mass choice is never used. -/
theorem trials (tail : J → V) {d : ℝ} {M : ℕ} (hd : 1 ≤ d)
    (hi : ∀ v, expected D ((arcs tail).incident v) ≤ d)
    (hsmall : ∀ X : Finset V, X.card ≤ M →
      expected D ((arcs tail).inside X) ≤ threshold d * X.card) :
    ∃ u : J → V, (∀ j, 0 < D.mass j (u j)) ∧
      (∀ v, ((univ.filter fun j => tail j = v ∨ u j = v).card : ℝ) ≤ 100 * d) ∧
      (∀ X : Finset V, X.card ≤ M →
        (univ.filter fun j => tail j ∈ X ∧ u j ∈ X).card ≤ 2 * X.card) := by
  let F := arcs tail
  have hdeg (v) : ∑ e ∈ F.incident v, weight D e ≤ 2 * d := by
    rw [weight_eq_twice]
    exact mul_le_mul_of_nonneg_left (hi v) (by norm_num)
  have hc (X : Finset V) (hx : X.card ≤ M) :
      price d * ∑ e ∈ F.inside X, weight D e ≤ X.card := by
    rw [weight_eq_twice, ← mul_assoc, mul_comm (price d)]
    have hp := zero_lt_one.trans_le (price_ge_one hd)
    apply (le_div_iff₀' (by positivity)).mp
    simpa [threshold, div_eq_mul_inv, mul_comm] using hsmall X hx
  obtain ⟨u, hpos, hu⟩ := avoid_bad D tail hd hdeg hc
  refine ⟨u, hpos, ?_, ?_⟩
  · intro v
    have h : ((draw u ∩ F.incident v).card : ℝ) < 100 * d := by
      by_contra! h
      exact hu _ inter_subset_left ⟨⟨u, inter_subset_left⟩, Or.inl ⟨h, v, inter_subset_right⟩⟩
    rw [count_draw] at h
    simpa [F, arcs] using h.le
  · intro X hX
    have h : (draw u ∩ F.inside X).card ≤ 2 * X.card := by
      by_contra! h
      obtain ⟨W, hw, hdense⟩ := F.extract_dense (draw u) X hX h
      exact hu _ hw ⟨⟨u, hw⟩, Or.inr hdense⟩
    rw [count_draw] at h
    simpa [F, arcs] using h

/-- The expected counts formulation with no loops, as in the manuscript. -/
theorem trials_of_expectations (tail : J → V) {d : ℝ} {M : ℕ} (hd : 1 ≤ d)
    (hloop : ∀ j, D.mass j (tail j) = 0)
    (hi : ∀ v, ∑ u, D.weight u *
      ((univ.filter fun j => tail j = v ∨ u j = v).card : ℝ) ≤ d)
    (hsmall : ∀ X : Finset V, X.card ≤ M → ∑ u, D.weight u *
      ((univ.filter fun j => tail j ∈ X ∧ u j ∈ X).card : ℝ) ≤ threshold d * X.card) :
    ∃ u : J → V, (∀ j, 0 < D.mass j (u j)) ∧ (∀ j, u j ≠ tail j) ∧
      (∀ v, ((univ.filter fun j => tail j = v ∨ u j = v).card : ℝ) ≤ 100 * d) ∧
      (∀ X : Finset V, X.card ≤ M →
        (univ.filter fun j => tail j ∈ X ∧ u j ∈ X).card ≤ 2 * X.card) := by
  have ha (v) : expected D ((arcs tail).incident v) ≤ d := by
    simpa [expected_eq, count_draw, arcs] using hi v
  have hb (X : Finset V) (hx : X.card ≤ M) :
      expected D ((arcs tail).inside X) ≤ threshold d * X.card := by
    simpa [expected_eq, count_draw, arcs] using hsmall X hx
  obtain ⟨u, hp, hv, hx⟩ := trials D tail hd ha hb
  refine ⟨u, hp, ?_, hv, hx⟩
  intro j hj
  exact (hp j).ne' (hj.symm ▸ hloop j)

end Chvatal.Thinning
