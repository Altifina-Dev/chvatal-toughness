import Chvatal.Cells.Bernoulli
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Numerical estimates for the center selection in Section 8.4

The chosen probability is s to the power −5. The common value for
empty-ball and weighted tests is s to the power −100. The incidence
at each variable of the increasing tests and of the other tests is
bounded separately by s to the powers −7 and −40 respectively.
-/

namespace Chvatal.Cells

open Finset
open scoped Classical

variable {s : ℝ}

theorem gap (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ)) {u v : ℝ}
    (huv : u + 0.0001 ≤ v) : 1000000 * s ^ u ≤ s ^ v := by
  have hp := zero_lt_one.trans_le hs
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp.le u)).trans ?_
  rw [← Real.rpow_add hp, add_comm]
  exact Real.rpow_le_rpow_of_exponent_le hs huv

theorem exp_small (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ)) :
    Real.exp (-(s ^ (0.0045 : ℝ))) ≤ s ^ (-100 : ℝ) / 2 := by
  have hp := zero_lt_one.trans_le hs
  have hn := Real.rpow_nonneg hp.le (0.001 : ℝ)
  have he : s ^ (0.001 : ℝ) ≤ Real.exp (s ^ (0.001 : ℝ)) := by
    linarith [Real.add_one_le_exp (s ^ (0.001 : ℝ))]
  have hh := Real.rpow_le_rpow hn he (show (0 : ℝ) ≤ 101000 by norm_num)
  rw [← Real.rpow_mul hp.le, ← Real.exp_mul, show (0.001 : ℝ) * 101000 = 101 by norm_num] at hh
  have hx : s ^ (101 : ℝ) ≤ Real.exp (s ^ (0.0045 : ℝ)) :=
    hh.trans (Real.exp_le_exp.mpr (by
      linarith [gap hs h (show (0.001 : ℝ) + 0.0001 ≤ 0.0045 by norm_num)]))
  rw [Real.exp_neg, Real.rpow_neg hp.le, div_eq_mul_inv, ← mul_inv]
  refine (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr ?_
  refine le_trans ?_ hx
  linarith [gap hs h (show (100 : ℝ) + 0.0001 ≤ 101 by norm_num),
    Real.rpow_nonneg hp.le (100 : ℝ)]

private theorem weighted_small (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ))
    {z : ℝ} (hz : z ≤ s ^ (24.955 : ℝ)) :
    Real.exp (((Real.exp 1 - 1) * (s ^ (-5 : ℝ) * z) - s ^ (19.97 : ℝ)) /
      s ^ (5 : ℝ)) ≤ s ^ (-100 : ℝ) / 2 := by
  have hp := zero_lt_one.trans_le hs
  have h0 := Real.rpow_nonneg hp.le (-5 : ℝ)
  have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
  have he₁ : Real.exp 1 ≤ 4 := by
    have hh : Real.exp (1 / 2) ≤ 2 := by
      have he₀ := Real.add_one_le_exp (-(1 / 2))
      rw [Real.exp_neg] at he₀
      refine le_of_mul_le_mul_right ?_ (show 0 < (Real.exp (1 / 2))⁻¹ by positivity)
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne']
      linarith
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2)]
  have hw : (Real.exp 1 - 1) * (s ^ (-5 : ℝ) * z) ≤ 3 * s ^ (19.955 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz h0) he).trans ?_
    rw [← Real.rpow_add hp, show (-5 : ℝ) + 24.955 = 19.955 by norm_num]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine le_trans (Real.exp_le_exp.mpr ?_) (exp_small hs h)
  rw [div_le_iff₀ (by positivity), neg_mul, ← Real.rpow_add hp]
  linarith [gap hs h (show (19.955 : ℝ) + 0.0001 ≤ 19.97 by norm_num),
    gap hs h (show (0.0045 : ℝ) + 5 + 0.0001 ≤ 19.97 by norm_num),
    Real.rpow_nonneg hp.le (19.97 : ℝ)]

private theorem charge_small (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ))
    {u v : ℝ} (hu : u ≤ s ^ (2.255 : ℝ)) (hv : v ≤ s ^ (25 : ℝ)) :
    2 * u * (4 * (s ^ (-5 : ℝ)) ^ 2) + v * s ^ (-100 : ℝ) ≤ s ^ (-7 : ℝ) := by
  have hp := zero_lt_one.trans_le hs
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2)) (by positivity))
    (mul_le_mul_of_nonneg_right hv (by positivity))) ?_
  rw [mul_mul_mul_comm, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp]
  push_cast
  rw [show (2.255 : ℝ) + -5 * 2 = -7.745 by norm_num,
    show (25 : ℝ) + -100 = -75 by norm_num]
  have h₁ := gap hs h (show (-7.745 : ℝ) + 0.0001 ≤ -7 by norm_num)
  have h₂ := gap hs h (show (-75 : ℝ) + 0.0001 ≤ -7 by norm_num)
  linarith [Real.rpow_nonneg hp.le (-7 : ℝ)]

private theorem tiny (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ))
    {u : ℝ} (hu : u + 0.0001 ≤ 0) : s ^ u ≤ 1 / 8 := by
  have hh := gap hs h hu
  rw [Real.rpow_zero] at hh
  linarith

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]

/-- Selection at the numerical scales of Section 8.4. Weights here are
the sums over the shallow neighborhoods of the potential centers. -/
theorem centers_scaled (Q E : J → Finset J) (w : I → J → ℝ)
    (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ))
    (hsym : ∀ i j, i ∈ Q j → j ∈ Q i) (hsym' : ∀ i j, i ∈ E j → j ∈ E i)
    (hq : ∀ j, ((Q j).card : ℝ) ≤ s ^ (2.255 : ℝ))
    (he : ∀ j, s ^ (5.0045 : ℝ) ≤ ((E j).card : ℝ))
    (he' : ∀ j, ((E j).card : ℝ) ≤ s ^ (5.01 : ℝ))
    (hw : ∀ i j, 0 ≤ w i j) (hw' : ∀ i j, w i j ≤ s ^ (5 : ℝ))
    (hw₁ : ∀ i, ∑ j, w i j ≤ s ^ (24.955 : ℝ))
    (hw₂ : ∀ i, ((support (w i)).card : ℝ) ≤ s ^ (25 : ℝ))
    (hw₃ : ∀ j, ((univ.filter fun i => w i j ≠ 0).card : ℝ) ≤ s ^ (25 : ℝ)) :
    ∃ C : Finset J, (∀ i ∈ C, ∀ j ∈ C, j ∈ Q i → i = j) ∧
      (∀ j, ∃ i ∈ E j, i ∈ C) ∧ ∀ i, ∑ j ∈ C, w i j < s ^ (19.97 : ℝ) := by
  have hp := zero_lt_one.trans_le hs
  have h₁ := tiny hs h (show (-5 : ℝ) + 0.0001 ≤ 0 by norm_num)
  have h₂ := tiny hs h (show (-100 : ℝ) + 0.0001 ≤ 0 by norm_num)
  have h₃ := tiny hs h (show (-40 : ℝ) + 0.0001 ≤ 0 by norm_num)
  refine centers_of_bounds Q E w (p := s ^ (-5 : ℝ)) (x := s ^ (-100 : ℝ))
    (a := s ^ (-7 : ℝ)) (b := s ^ (-40 : ℝ)) (m := s ^ (5 : ℝ))
    (by positivity) (by linarith) ?_ (by positivity) (by linarith) (by positivity)
    hsym hsym' hw hw' h₃ (fun j => charge_small hs h (hq j) (hw₃ j))
    ?_ ?_ ?_ ?_ (fun i => weighted_small hs h (hw₁ i))
  · nlinarith [Real.rpow_nonneg hp.le (-5 : ℝ)]
  · intro j
    refine (mul_le_mul_of_nonneg_right (he' j) (by positivity)).trans ?_
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  · intro j
    refine (mul_le_mul_of_nonneg_right (he' j) (by positivity)).trans ?_
    rw [mul_add, ← Real.rpow_add hp, ← Real.rpow_add hp]
    linarith [tiny hs h (show (5.01 : ℝ) + -7 + 0.0001 ≤ 0 by norm_num),
      tiny hs h (show (5.01 : ℝ) + -40 + 0.0001 ≤ 0 by norm_num)]
  · intro i
    refine (mul_le_mul_of_nonneg_right (hw₂ i) (by positivity)).trans ?_
    rw [← Real.rpow_add hp]
    linarith [tiny hs h (show (25 : ℝ) + -40 + 0.0001 ≤ 0 by norm_num)]
  · intro j
    refine le_trans (Real.exp_le_exp.mpr ?_) (exp_small hs h)
    rw [neg_mul, neg_le_neg_iff]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (he j) (by positivity))
    rw [← Real.rpow_add hp, show (-5 : ℝ) + 5.0045 = 0.0045 by norm_num]

end Chvatal.Cells
