import Chvatal.LocalHall.Opening

/-!
# Numerical bounds for opening the cycles

The sample has density u to the power −0.46. Large balls have order
at least one sixteenth of the square root of u. The expected number
of selected vertices per enlarged test is at most four times u to
the power 0.54.
-/

noncomputable section

namespace Chvatal.LocalHall

open Cells Join.Sample Filter

structure OpeningScale (u r : ℕ) (p : ℝ) : Prop where
  positive : 0 < p
  prob : p ≤ 1
  large : 1 ≤ u
  small : 4 * (r + 1) ≤ ⌈Real.sqrt u⌉₊ - 1
  radius : r + 1 ≤ u
  quota : 8 * (2 * p * ((4 * u : ℕ) : ℝ)) ≤ (u : ℝ) ^ (0.55 : ℝ) / 2
  hit : Real.exp (-(p * r) / 12) ≤ 1 / (Real.exp 1 * (((20 * u^3 : ℕ) : ℝ) + 1))
  count : light p (4*u) ≤ 1 / (Real.exp 1 * (((20 * u^3 : ℕ) : ℝ) + 1))

theorem opening_scale : ∀ᶠ u : ℕ in atTop, ∃ r p, OpeningScale u r p := by
  filter_upwards [eventually_ge_atTop 256,
    eventually_power (show (0 : ℝ) ≤ 1000000 by norm_num) (show (0 : ℝ) < 0.0001 by norm_num)]
    with u hu he
  let r := ⌈Real.sqrt u⌉₊ / 8
  let p := (u : ℝ) ^ (-0.46 : ℝ)
  have hu₁ : 1 ≤ u := by omega
  have huv : 1 ≤ (u : ℝ) := by exact_mod_cast hu₁
  have hp := zero_lt_one.trans_le huv
  have hroot : 16 ≤ Real.sqrt u :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact_mod_cast hu)
  have hceil : 16 ≤ ⌈Real.sqrt u⌉₊ := by
    have he := hroot.trans (Nat.le_ceil _)
    exact_mod_cast he
  have hle : ⌈Real.sqrt u⌉₊ ≤ u :=
    Nat.ceil_le.mpr ((Real.sqrt_le_iff).mpr ⟨hp.le, by nlinarith⟩)
  have hr : (u : ℝ) ^ (0.5 : ℝ) ≤ 16 * (r : ℝ) := by
    rw [show (0.5 : ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    refine (Nat.le_ceil _).trans ?_
    have : ⌈Real.sqrt u⌉₊ ≤ 16 * r := by unfold r; omega
    exact_mod_cast this
  have hd : Real.exp (-((u : ℝ) ^ (0.0045 : ℝ))) ≤
      1 / (Real.exp 1 * (((20 * u^3 : ℕ) : ℝ) + 1)) := by
    refine (exp_small huv he).trans ?_
    rw [Real.rpow_neg hp.le, div_eq_mul_inv, ← mul_inv, one_div]
    refine (inv_le_inv₀ (by positivity) (by positivity)).mpr ?_
    have hx : Real.exp 1 ≤ 4 := by
      have hh : Real.exp (1/2) ≤ 2 := by
        have := Real.add_one_le_exp (-(1/2))
        rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at this
        linarith
      rw [show (1 : ℝ) = 1/2 + 1/2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1/2)]
    have hb := gap huv he (show (3 : ℝ) + 0.0001 ≤ 100 by norm_num)
    rw [show (3 : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hb
    push_cast
    refine (mul_le_mul_of_nonneg_right hx (by positivity)).trans ?_
    linarith only [hb, one_le_pow₀ (n := 3) huv]
  refine ⟨r,p,by unfold p; positivity,
    Real.rpow_le_one_of_one_le_of_nonpos huv (by norm_num),hu₁,
    by unfold r; omega, by unfold r; omega, ?_, ?_, ?_⟩
  · have hh := gap huv he (show (0.54 : ℝ) + 0.0001 ≤ 0.55 by norm_num)
    have hpu : p * u = (u : ℝ) ^ (0.54 : ℝ) := by
      unfold p
      rw [← Real.rpow_add_one hp.ne', show (-0.46 : ℝ) + 1 = 0.54 by norm_num]
    push_cast
    linarith only [hh, hpu, Real.rpow_nonneg hp.le (0.54 : ℝ)]
  · refine (Real.exp_le_exp.mpr ?_).trans hd
    have hh := gap huv he (show (0.0045 : ℝ) + 0.0001 ≤ 0.04 by norm_num)
    have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ p by unfold p; positivity)
    unfold p at hr' ⊢
    rw [← Real.rpow_add hp, show (-0.46 : ℝ) + 0.5 = 0.04 by norm_num] at hr'
    linarith only [hh, hr', Real.rpow_nonneg hp.le (0.0045 : ℝ)]
  · refine (Real.exp_le_exp.mpr ?_).trans hd
    have hh := gap huv he (show (0.0045 : ℝ) + 0.0001 ≤ 0.08 by norm_num)
    have hpu : p^2 * u = (u : ℝ) ^ (0.08 : ℝ) := by
      unfold p
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add_one hp.ne',
        show (-0.46 : ℝ) * (↑(2 : ℕ) : ℝ) + 1 = 0.08 by norm_num]
    unfold rate
    push_cast
    linarith only [hh,hpu,Real.rpow_nonneg hp.le (0.0045 : ℝ)]

end Chvatal.LocalHall
