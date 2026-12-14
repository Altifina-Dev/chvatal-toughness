import Chvatal.Cuts.CellControl

/-! # The multiplicity at a fixed scale for groups of cells -/

namespace Chvatal.Cuts

open Groups

variable {b a n j : ℕ} {D ζ : ℝ}

noncomputable def cellFactor (b : ℕ) : ℝ := 32*(b:ℝ)^15

lemma cell_stage_bound (hl : 1 ≤ b) (ha : 0 < a) (n : ℕ) :
    (b:ℝ)^2 * cap (cellBase b (2^n)) a * (↑(1+b^a*a:ℕ) : ℝ) * 2^(a+1) * 2^(n+1) ≤
      (cellFactor b * ((2:ℝ)^n)^5)^a := by
  let r : ℝ := 2^n
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have he : cellBase b (2^n) = (b:ℝ)^6*r^2 := by simp [cellBase,r]
  have hk : 1 ≤ cellBase b (2^n) := by
    rw [he]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hl)) (one_le_pow₀ hr)
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hl' : (1:ℝ) ≤ b := by exact_mod_cast hl
  have hb : cap (cellBase b (2^n)) a ≤ (cellBase b (2^n))^(2*a) := by
    unfold cap
    exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ ha'))
  have hL : (↑(1+b^a*a:ℕ):ℝ) ≤ 2*(b:ℝ)^a*2^a := by
    push_cast
    have hu := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := a) hl') ha'
    have hv : (a:ℝ) ≤ 2^a := by exact_mod_cast (Nat.lt_two_pow_self (n := a)).le
    nlinarith [mul_le_mul_of_nonneg_left hv (pow_nonneg (Nat.cast_nonneg (α := ℝ) b) a)]
  have hs : 8*(b:ℝ)^2*r ≤ (8*(b:ℝ)^2*r)^a := by
    simpa using pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (show 1 ≤ 8*(b:ℝ)^2 by nlinarith) hr) ha
  calc
    _ ≤ (b:ℝ)^2 * (cellBase b (2^n))^(2*a) * (2*(b:ℝ)^a*2^a) * 2^(a+1) * 2^(n+1) := by gcongr
    _ = (8*(b:ℝ)^2*r) * ((cellBase b (2^n))^2)^a * (b:ℝ)^a * 2^a * 2^a := by
      rw [pow_mul,pow_succ,pow_succ]
      unfold r
      ring
    _ ≤ (8*(b:ℝ)^2*r)^a * ((cellBase b (2^n))^2)^a * (b:ℝ)^a * 2^a * 2^a := by gcongr
    _ = _ := by
      rw [← mul_pow,← mul_pow,← mul_pow,← mul_pow,he]
      congr 1
      unfold cellFactor r
      ring

lemma cell_log_estimate {r Q : ℝ} (hr : 1 ≤ r) (hq : 1 ≤ Q) :
    Real.log (Q * r^5) ≤ (Real.log Q + 80) * r^(1/16:ℝ) := by
  have hr' : 0 < r := by linarith
  have hx : 1 ≤ r^(1/16:ℝ) := Real.one_le_rpow hr (by norm_num)
  have hy := Real.log_le_sub_one_of_pos (by positivity : 0 < r^(1/16:ℝ))
  rw [Real.log_rpow hr'] at hy
  rw [Real.log_mul (by linarith) (by positivity),Real.log_pow]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hx (Real.log_nonneg hq)]

lemma cell_budget (hl : 1 ≤ b) (ha : 0 < a) (hz : 0 < ζ)
    (hd : Real.log (cellFactor b) + 80 ≤ ζ * (D*b))
    (hj : cutoff D b (2^n) a ≤ (j:ℝ)) :
    (b:ℝ)^2 * cap (cellBase b (2^n)) a * (↑(1+b^a*a:ℕ) : ℝ) ≤ Real.exp (ζ * j) / 2^(n+1) / 2^(a+1) := by
  have hl' : (1:ℝ) ≤ b := by exact_mod_cast hl
  have hq : 1 ≤ cellFactor b := by
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hl')
  have hr : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  apply (cell_stage_bound hl ha n).trans
  have hpos : 0 < cellFactor b := by linarith
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  calc
    _ ≤ a * ((Real.log (cellFactor b) + 80) * ((2:ℝ)^n)^(1/16:ℝ)) := by
      exact mul_le_mul_of_nonneg_left (cell_log_estimate hr hq) (Nat.cast_nonneg a)
    _ ≤ a * (ζ * (D*b) * ((2:ℝ)^n)^(1/16:ℝ)) := by gcongr
    _ = ζ * cutoff D b (2^n) a := by unfold cutoff; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hj hz.le

end Chvatal.Cuts
