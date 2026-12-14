import Chvatal.Cells.Scales
import Chvatal.Join.Tails

/-!
# Rates for simultaneous sampling in Section 8.6

All the inequalities hold uniformly once s to the power 0.0001 exceeds
one million. The list and weight tests can share the same assigned value
because their numbers per variable are bounded by fixed powers of s.
-/

namespace Chvatal.Cells.Draw

open Join.Sample

noncomputable def probability (s : ℝ) := s ^ (-0.1 : ℝ)
noncomputable def value (s : ℝ) := Real.exp (-(s ^ (0.0045 : ℝ)) * 2)

variable {s : ℝ} (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.0001 : ℝ))

include hs in
theorem probability_bounds : 0 < probability s ∧ probability s ≤ 1 :=
  ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _,
    Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num)⟩

include hs h

theorem rate_bounds :
    s ^ (-0.201 : ℝ) ≤ rate (probability s) ∧ rate (probability s) ≤ s ^ (-0.2 : ℝ) := by
  have hp := zero_lt_one.trans_le hs
  unfold rate probability
  rw [← Real.rpow_mul_natCast hp.le, show (-0.1 : ℝ) * ((2 : ℕ) : ℝ) = -0.2 by norm_num]
  have hg := gap hs h (show (-0.201 : ℝ) + 0.0001 ≤ -0.2 by norm_num)
  constructor <;> linarith [Real.rpow_nonneg hp.le (-0.201 : ℝ)]

theorem value_small : value s ≤ s ^ (-200 : ℝ) ∧ value s ≤ 1 / 2 := by
  have hp := zero_lt_one.trans_le hs
  have he := exp_small hs h
  have hl := Real.rpow_le_one_of_one_le_of_nonpos hs (show (-100 : ℝ) ≤ 0 by norm_num)
  unfold value
  rw [mul_two, Real.exp_add, show (-200 : ℝ) = -100 + -100 by norm_num, Real.rpow_add hp]
  constructor
  · have hh := he.trans (half_le_self (Real.rpow_nonneg hp.le (-100 : ℝ)))
    exact mul_self_le_mul_self (Real.exp_pos _).le hh
  · have hh : Real.exp (-(s ^ (0.0045 : ℝ))) ≤ 1 / 2 := by linarith
    nlinarith [Real.exp_pos (-(s ^ (0.0045 : ℝ)))]

theorem length_small {m : ℝ} (hm : s ^ (0.3 : ℝ) ≤ m) :
    Real.exp (-(rate (probability s) / 2) * m) ≤ value s ∧
      Real.exp (-rate (probability s) * m) ≤ value s := by
  have hp := zero_lt_one.trans_le hs
  have hn := (rate_bounds hs h).1
  have hh := mul_le_mul hn hm (by positivity) (rate_pos (probability_bounds hs).1).le
  rw [← Real.rpow_add hp, show (-0.201 : ℝ) + 0.3 = 0.099 by norm_num] at hh
  have hg := gap hs h (show (0.0045 : ℝ) + 0.0001 ≤ 0.099 by norm_num)
  unfold value
  constructor <;> apply Real.exp_le_exp.mpr <;>
    linarith only [hh, hg, Real.rpow_nonneg hp.le (0.0045 : ℝ)]

omit hs h in
private theorem denominator {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    r / 4 ≤ 1 - Real.exp (-(r / 2)) := by
  rw [Real.exp_neg, le_sub_comm, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r / 2))
    (show 0 ≤ 1 - r / 4 by linarith)]

theorem tail_small {k : ℕ} (hk : s ^ (0.3 : ℝ) ≤ k) :
    Real.exp (-(rate (probability s) / 2) * k) /
      (1 - Real.exp (-(rate (probability s) / 2))) ≤ rate (probability s) / 8 := by
  have hp := zero_lt_one.trans_le hs
  have hr := rate_pos (probability_bounds hs).1
  obtain ⟨hl, hu⟩ := rate_bounds hs h
  have hb := denominator hr (hu.trans (Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num)))
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hb)]
  refine ((length_small hs h hk).1.trans (value_small hs h).1).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  have hh := mul_self_le_mul_self (Real.rpow_nonneg hp.le _) hl
  rw [← Real.rpow_add hp] at hh
  linarith only [hh, gap hs h (show (-200 : ℝ) + 0.0001 ≤ -0.201 + -0.201 by norm_num),
    Real.rpow_nonneg hp.le (-200 : ℝ)]

theorem charge_small {l n : ℝ} (hl : l ≤ s ^ (121 : ℝ)) (hn : n ≤ s ^ (121 : ℝ)) :
    l * value s + n * value s ≤ rate (probability s) / 8 := by
  have hp := zero_lt_one.trans_le hs
  have he := value_small hs h
  have hx : 0 ≤ value s := (Real.exp_pos _).le
  refine (add_le_add (mul_le_mul hl he.1 hx (by positivity))
    (mul_le_mul hn he.1 hx (by positivity))).trans ?_
  rw [← Real.rpow_add hp]
  have hh : 1000000 * s ^ ((121 : ℝ) + -200) ≤ rate (probability s) :=
    (gap hs h (u := 121 + -200) (v := -0.201) (by norm_num)).trans (rate_bounds hs h).1
  rw [← two_mul, le_div_iff₀ (by norm_num), mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) * 8 ≤ 1000000)
    (Real.rpow_nonneg hp.le _)).trans hh

theorem two_hits : 2 ≤ probability s * s ^ (6 : ℝ) / 2 := by
  have hp := zero_lt_one.trans_le hs
  unfold probability
  rw [← Real.rpow_add hp]
  have hg := gap hs h (show (0 : ℝ) + 0.0001 ≤ -0.1 + 6 by norm_num)
  rw [Real.rpow_zero] at hg
  linarith

omit hs h in
private theorem exp_one : Real.exp 1 ≤ 4 := by
  have hh : Real.exp (1 / 2) ≤ 2 := by
    have he := Real.add_one_le_exp (-(1 / 2))
    rw [Real.exp_neg] at he
    refine le_of_mul_le_mul_right ?_ (show 0 < (Real.exp (1 / 2))⁻¹ by positivity)
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne']
    linarith
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos (1 / 2)]

theorem weighted_small {z n : ℝ} (hz : z ≤ s ^ (20.055 : ℝ)) (hn : n ≤ s ^ (20.055 : ℝ)) :
    Real.exp (((Real.exp 1 - 1) * (probability s * z) - s ^ (19.97 : ℝ)) /
      s ^ (0.05 : ℝ)) ≤ value s * Real.exp (-2 * (n * (rate (probability s) / 4))) := by
  have hp := zero_lt_one.trans_le hs
  have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
  have hx := (probability_bounds hs).1
  have hw : (Real.exp 1 - 1) * (probability s * z) ≤ 3 * s ^ (19.955 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hx.le) he).trans ?_
    unfold probability
    rw [← Real.rpow_add hp, show (-0.1 : ℝ) + 20.055 = 19.955 by norm_num]
    exact mul_le_mul_of_nonneg_right (by linarith [exp_one]) (by positivity)
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_mul hn (rate_bounds hs h).2 (rate_pos hx).le (by positivity))
    (Real.rpow_nonneg hp.le (0.05 : ℝ))
  rw [← Real.rpow_add hp, ← Real.rpow_add hp] at hc
  have hg := gap hs h (show (0.0045 : ℝ) + 0.05 + 0.0001 ≤ 19.97 by norm_num)
  rw [Real.rpow_add hp] at hg
  unfold value
  rw [← Real.exp_add, Real.exp_le_exp, div_le_iff₀ (by positivity)]
  linarith only [hw, hc, hg, Real.rpow_nonneg hp.le (19.97 : ℝ),
    gap hs h (show (19.955 : ℝ) + 0.0001 ≤ 19.97 by norm_num),
    gap hs h (show (20.055 : ℝ) + -0.2 + 0.05 + 0.0001 ≤ 19.97 by norm_num)]

end Chvatal.Cells.Draw
