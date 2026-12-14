import Chvatal.Cuts.Power

/-! # The uniform logarithmic cost of the cell tests -/

namespace Chvatal.Cuts

open Filter

/-- Only the lower bound on p² b^(1/5) is used. -/
theorem logarithmic {κ α W : ℝ} (hk : 0 < κ) (ha : 0 < α) (A : ℝ) (hw : 0 ≤ W) :
    ∀ᶠ b : ℕ in atTop, ∀ p : ℝ, κ ≤ p^2*(b:ℝ)^(1/5:ℝ) →
      A + W*Real.log b ≤ α*p^2*b := by
  let K := (|A| + 3*W)/(α*κ)
  have hk' : 0 ≤ K := by unfold K; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (K^3)
  filter_upwards [eventually_ge_atTop N] with b hb
  intro p hp
  have hb' : K^3 < (b:ℝ) := hN.trans_le (Nat.cast_le.mpr hb)
  have hpos : (0:ℝ) < b := lt_of_le_of_lt (by positivity) hb'
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast (Nat.cast_pos.mp hpos)
  let r := (b:ℝ)^(2/5:ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow hb₁ (by norm_num)
  have hkr : K ≤ r := calc
    _ = (K^3)^(1/3:ℝ) := by
      rw [← Real.rpow_natCast_mul hk']
      norm_num
    _ ≤ (b:ℝ)^(1/3:ℝ) := Real.rpow_le_rpow (by positivity) hb'.le (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb₁ (by norm_num)
  have h₁ : |A| + 3*W ≤ r*(α*κ) := (div_le_iff₀ (by positivity)).mp hkr
  have h₂ : Real.log b ≤ 3*r := by
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (b:ℝ)^(2/5:ℝ))
    rw [Real.log_rpow hpos] at hh
    change 1 ≤ (b:ℝ)^(2/5:ℝ) at hr
    unfold r
    linarith
  have hr' : 0 ≤ r := by linarith
  calc
    _ ≤ (|A|+3*W)*r := by
      rw [add_mul,mul_assoc]
      exact add_le_add ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hr))
        (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h₂ hw)
    _ ≤ r*(α*κ)*r := mul_le_mul_of_nonneg_right h₁ hr'
    _ ≤ r*(α*(p^2*(b:ℝ)^(1/5:ℝ)))*r := by gcongr
    _ = α*p^2*((b:ℝ)^(1/5:ℝ)*r*r) := by ring
    _ = _ := by
      unfold r
      rw [← Real.rpow_add hpos,← Real.rpow_add hpos]
      norm_num

end Chvatal.Cuts
