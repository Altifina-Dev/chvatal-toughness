import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Depth and sparse-set cutoff for the quota lemma

Use five times the rounded-up binary logarithm as the number of
rounds. Its exponential dominates the obstruction size and remains
polynomial in the test scale. The exponent in that polynomial may
depend on the branching parameter.
-/

namespace Chvatal.LocalHall

open Filter

variable {u N : ℕ}

private lemma quota_rounds (hu : 3 ≤ u) :
    ∃ N : ℕ, 6*u^3 < 2^N ∧ 2^N ≤ u^10 ∧
      (N : ℝ) + 1 ≤ 1006 * (u : ℝ) ^ (0.01 : ℝ) := by
  have hr : 2 ≤ (u : ℝ) := by exact_mod_cast (show 2 ≤ u by omega)
  have hp : 0 < (u : ℝ) := by linarith
  have hs : 1 ≤ (u : ℝ) := by linarith
  have hb : (1:ℝ)/2 ≤ Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at this
    linarith
  have hb' : 0 < Real.log 2 := by linarith
  let L := ⌈Real.log u / Real.log 2⌉₊
  have hl : Real.log u ≤ L * Real.log 2 := (div_le_iff₀ hb').mp (Nat.le_ceil _)
  have hh : (L : ℝ) < Real.log u / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hs) hb'.le)
  have hL : (L : ℝ) * Real.log 2 < Real.log u + Real.log 2 := by
    have := (lt_div_iff₀ hb').mp (show (L : ℝ) - 1 < Real.log u / Real.log 2 by linarith)
    linarith
  have h₁ : u ≤ 2^L := by
    have hh : (u : ℝ) ≤ (2 : ℝ)^L := by
      rw [← Real.log_le_log_iff hp (by positivity),Real.log_pow]
      exact hl
    exact_mod_cast hh
  have h₂ : 2^L ≤ u^2 := by
    have hh : (2 : ℝ)^L ≤ (u : ℝ)^2 := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
      push_cast
      linarith [Real.log_le_log (by norm_num) hr]
    exact_mod_cast hh
  refine ⟨L*5,?_,?_,?_⟩
  · rw [pow_mul]
    have hn : 6 < u^2 := by nlinarith
    exact (Nat.mul_lt_mul_of_pos_right hn (by positivity : 0 < u^3)).trans_le
      (by rw [← pow_add]; exact Nat.pow_le_pow_left h₁ 5)
  · rw [pow_mul]
    exact (Nat.pow_le_pow_left h₂ 5).trans_eq (pow_mul u 2 5).symm
  · have hlog := Real.log_le_rpow_div hp.le (show (0:ℝ) < 0.01 by norm_num)
    rw [le_div_iff₀ (by norm_num)] at hlog
    have hh : 1 ≤ (u : ℝ) ^ (0.01 : ℝ) := Real.one_le_rpow hs (by norm_num)
    have hz : (L : ℝ) ≤ 2 * Real.log u + 1 := by
      by_cases h : (L : ℝ) ≤ 1
      · linarith [Real.log_nonneg hs]
      · linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (le_of_not_ge h))]
    push_cast
    linarith

private lemma quota_loss (hu : 8 ≤ u) (hN : (N : ℝ) + 1 ≤ 1006 * (u : ℝ) ^ (0.01 : ℝ))
    (hbig : 1000000 ≤ (u : ℝ) ^ (0.04 : ℝ)) :
    6*((N+1)*4)*((⌈Real.sqrt u⌉₊ - 1+2+1)*2) ≤ ⌊(u : ℝ) ^ (0.55 : ℝ) / 2⌋₊ := by
  have hr : 1 ≤ (u : ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
  have hp := zero_lt_one.trans_le hr
  have hs : 1 ≤ Real.sqrt u :=
    (Real.le_sqrt (by norm_num) hp.le).mpr (by simpa using hr)
  have hh : (((⌈Real.sqrt u⌉₊ - 1+2+1)*2 : ℕ) : ℝ) ≤ 10 * (u : ℝ) ^ (0.5 : ℝ) := by
    rw [show (0.5 : ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    have hb : ⌈Real.sqrt u⌉₊ - 1+2+1 ≤ ⌈Real.sqrt u⌉₊ + 3 := by omega
    refine (Nat.cast_le.mpr (Nat.mul_le_mul_right 2 hb)).trans ?_
    push_cast
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (u : ℝ))]
  have hh' := mul_le_mul hN hh (by positivity) (by positivity)
  have hg := mul_le_mul_of_nonneg_right hbig
    (mul_nonneg (Real.rpow_nonneg hp.le (0.01 : ℝ)) (Real.rpow_nonneg hp.le (0.5 : ℝ)))
  rw [← Real.rpow_add hp, ← Real.rpow_add hp,
    show (0.04 : ℝ) + (0.01 + 0.5) = 0.55 by norm_num] at hg
  rw [Real.rpow_add hp (0.01 : ℝ) (0.5 : ℝ)] at hg
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_add]
  push_cast
  push_cast at hh'
  linarith only [hh', hg, mul_nonneg (Real.rpow_nonneg hp.le (0.01 : ℝ))
    (Real.rpow_nonneg hp.le (0.5 : ℝ))]

theorem quota_scale (t : ℕ) :
    ∃ C : ℕ, ∀ᶠ u : ℕ in atTop, ∃ N : ℕ,
      1 ≤ ⌈Real.sqrt u⌉₊ - 1 ∧ 0 < ⌊(u : ℝ) ^ (0.55 : ℝ) / 2⌋₊ ∧
      6*u^3 < 2^N ∧
      6*((N+1)*4)*((⌈Real.sqrt u⌉₊ - 1+2+1)*2) ≤ ⌊(u : ℝ) ^ (0.55 : ℝ) / 2⌋₊ ∧
      (1+t)*((1+2*t)^N * ((2*(⌈Real.sqrt u⌉₊ - 1+2))*2)) ≤ u^C := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((1000000 : ℝ) ^ (0.04 : ℝ)⁻¹)
  refine ⟨1 + (10*(1+2*t) + 2), ?_⟩
  filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop (1+t), eventually_ge_atTop m]
    with u hu ht hm'
  have hu' : 8 ≤ (u : ℝ) := by exact_mod_cast hu
  have hh := Real.rpow_le_rpow (by positivity) (hm.le.trans (Nat.cast_le.mpr hm'))
    (show (0:ℝ) ≤ 0.04 by norm_num)
  rw [Real.rpow_inv_rpow (by norm_num) (by norm_num)] at hh
  obtain ⟨N,hN,hN',hN''⟩ := quota_rounds (show 3 ≤ u by omega)
  have hq := quota_loss hu hN'' hh
  have ha : 2 ≤ ⌈Real.sqrt u⌉₊ := by
    have hs : 2 ≤ Real.sqrt u :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    exact_mod_cast hs.trans (Nat.le_ceil _)
  refine ⟨N,by omega,lt_of_lt_of_le (by positivity) hq,hN,hq,?_⟩
  have hbase := (Nat.lt_two_pow_self (n := 1+2*t)).le
  have he : (1+2*t)^N ≤ u^(10*(1+2*t)) := by
    refine (Nat.pow_le_pow_left hbase _).trans ?_
    rw [← pow_mul,mul_comm (1+2*t),pow_mul,pow_mul u]
    exact Nat.pow_le_pow_left hN' _
  have hs : (2*(⌈Real.sqrt u⌉₊ - 1+2))*2 ≤ u^2 := by
    have hc : ⌈Real.sqrt u⌉₊ ≤ u :=
      Nat.ceil_le.mpr ((Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩)
    nlinarith [show 2*(⌈Real.sqrt u⌉₊ - 1+2)*2 ≤ 4*(u+1) by omega]
  rw [pow_add,pow_one,pow_add]
  exact Nat.mul_le_mul ht (Nat.mul_le_mul he hs)

end Chvatal.LocalHall
