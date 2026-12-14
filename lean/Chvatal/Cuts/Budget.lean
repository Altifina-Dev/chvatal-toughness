import Chvatal.Cuts.Plan

/-! # A test length that pays for both scale and boundary size -/

namespace Chvatal.Cuts

open Groups

variable {L a j n : ℕ} {D ζ : ℝ}

noncomputable def factor (L : ℕ) : ℝ := 64*L*(10^16)^2

noncomputable def threshold (D : ℝ) (r a : ℕ) := D * a * (r:ℝ)^(1/8:ℝ)

lemma stage_bound (hl : 1 ≤ L) (ha : 0 < a) (n : ℕ) :
    2 * cap (base (2^n)) a * (↑(1+L^a*a:ℕ) : ℝ) * 2^(a+1) * 2^(n+1) ≤
      (factor L * ((2:ℝ)^n)^5)^a := by
  let r : ℝ := 2^n
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have he : base (2^n) = 10^16*r^2 := by simp [base,r]
  have hk : 1 ≤ base (2^n) := by rw [he]; nlinarith
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hb : cap (base (2^n)) a ≤ (base (2^n))^(2*a) := by
    unfold cap
    exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ ha'))
  have hL : (↑(1+L^a*a:ℕ):ℝ) ≤ 2*(L:ℝ)^a*2^a := by
    push_cast
    have hu := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := a) hl') ha'
    have hv : (a:ℝ) ≤ 2^a := by exact_mod_cast (Nat.lt_two_pow_self (n := a)).le
    nlinarith [mul_le_mul_of_nonneg_left hv (pow_nonneg (Nat.cast_nonneg (α := ℝ) L) a)]
  have hs : 16*r ≤ (16*r)^a := by
    simpa using pow_le_pow_right₀ (show 1 ≤ 16*r by linarith) ha
  calc
    _ ≤ 2 * (base (2^n))^(2*a) * (2*(L:ℝ)^a*2^a) * 2^(a+1) * 2^(n+1) := by gcongr
    _ = (16*r) * ((base (2^n))^2)^a * (L:ℝ)^a * 2^a * 2^a := by
      rw [pow_mul,pow_succ,pow_succ]
      unfold r
      ring
    _ ≤ (16*r)^a * ((base (2^n))^2)^a * (L:ℝ)^a * 2^a * 2^a := by gcongr
    _ = _ := by
      rw [← mul_pow,← mul_pow,← mul_pow,← mul_pow,he]
      congr 1
      unfold factor r
      ring

lemma log_estimate {r Q : ℝ} (hr : 1 ≤ r) (hq : 1 ≤ Q) :
    Real.log (Q * r^5) ≤ (Real.log Q + 40) * r^(1/8:ℝ) := by
  have hr' : 0 < r := by linarith
  have hx : 1 ≤ r^(1/8:ℝ) := Real.one_le_rpow hr (by norm_num)
  have hy := Real.log_le_sub_one_of_pos (by positivity : 0 < r^(1/8:ℝ))
  rw [Real.log_rpow hr'] at hy
  rw [Real.log_mul (by linarith) (by positivity),Real.log_pow]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hx (Real.log_nonneg hq)]

lemma budget (hl : 1 ≤ L) (ha : 0 < a) (hz : 0 < ζ)
    (hd : Real.log (factor L) + 40 ≤ ζ * D)
    (hj : threshold D (2^n) a ≤ (j:ℝ)) :
    2 * cap (base (2^n)) a * (↑(1+L^a*a:ℕ) : ℝ) ≤ Real.exp (ζ * j) / 2^(n+1) / 2^(a+1) := by
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hq : 1 ≤ factor L := by unfold factor; linarith
  have hr : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  apply (stage_bound hl ha n).trans
  have hpos : 0 < factor L := by linarith
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  calc
    _ ≤ a * ((Real.log (factor L) + 40) * ((2:ℝ)^n)^(1/8:ℝ)) := by
      exact mul_le_mul_of_nonneg_left (log_estimate hr hq) (Nat.cast_nonneg a)
    _ ≤ a * (ζ * D * ((2:ℝ)^n)^(1/8:ℝ)) := by gcongr
    _ = ζ * threshold D (2^n) a := by unfold threshold; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hj hz.le

end Chvatal.Cuts
