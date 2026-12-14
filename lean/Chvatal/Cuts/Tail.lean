import Chvatal.Cuts.Growth
import Chvatal.Join.Matches

/-! # The incidence at a mark decreases faster than any inverse power -/

namespace Chvatal.Cuts

open Filter

variable {b k : ℕ} {D κ p ν : ℝ}

lemma denominator (hv : 0 < ν) (hv' : ν ≤ 1) (hb : 8 ≤ ν*b) :
    1 ≤ (1 - Real.exp (-(ν/2))) * b := by
  have he : Real.exp (-(ν/2)) ≤ 1 - ν/4 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hh := Real.add_one_le_exp (ν/2)
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ 1 - ν/4 by linarith)]
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) b)]

lemma geometric_tail (hv : 0 < ν) (hv' : ν ≤ 1)
    (hb : 8 ≤ ν*b) (hb' : 0 < b) (N : ℕ)
    (hh : (N+1:ℝ)*Real.log b ≤ ν/2*k) :
    Real.exp (-(ν/2)*k) / (1 - Real.exp (-(ν/2))) ≤ 1/(b:ℝ)^N := by
  have he : 0 < 1 - Real.exp (-(ν/2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hm : (b:ℝ)^(N+1) ≤ Real.exp (ν/2*k) := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_one]
    exact hh
  have hn := mul_le_mul_of_nonneg_right (denominator hv hv' hb) (pow_nonneg (Nat.cast_nonneg (α := ℝ) b) N)
  rw [neg_mul,Real.exp_neg,div_le_div_iff₀ he (by positivity),one_mul,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  rw [pow_succ] at hm
  nlinarith only [hn,mul_le_mul_of_nonneg_right hm he.le]

structure Tail (b k N : ℕ) (ν : ℝ) : Prop where
  half : ∀ j : ℕ, k ≤ j → Real.exp (-ν*j) ≤ 1/2
  small : Real.exp (-(ν/2)*k) / (1 - Real.exp (-(ν/2))) ≤ 1/(b:ℝ)^N
  usable : 1/(b:ℝ)^N ≤ ν/8

theorem tail (hk : 0 < κ) (hd : 0 < D) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᶠ b : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ 1 → κ ≤ p^2*(b:ℝ)^(1/5:ℝ) →
      Tail b ⌊D*b⌋₊ N (Join.Sample.rate p) := by
  have ha := logarithmic hk (show (0:ℝ) < 1/100000 by norm_num) 8
    (by norm_num : (0:ℝ) ≤ 0)
  have hc := logarithmic hk (show (0:ℝ) < D/400000 by positivity) 1
    (by positivity : 0 ≤ (N:ℝ)+1)
  obtain ⟨m,hm⟩ := exists_nat_gt (2/D)
  filter_upwards [eventually_ge_atTop m,ha,hc] with b hb h₁ h₂
  intro p hp hp' hκ
  let ν := Join.Sample.rate p
  let k := ⌊D*b⌋₊
  have hv : 0 < ν := Join.Sample.rate_pos hp
  have hv' : ν ≤ 1 := by unfold ν Join.Sample.rate; nlinarith
  have hb₁ : 2 ≤ D*b := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (hm.le.trans (Nat.cast_le.mpr hb))
  have hb₀ : 0 < b := by by_contra! h; rw [show b = 0 by omega] at hb₁; norm_num at hb₁
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb₀
  have h₃ : 8 ≤ ν*b := by
    unfold ν Join.Sample.rate
    linarith only [h₁ p hκ]
  have h₄ : D*b ≤ 2*(k:ℝ) := by
    have hh : D*b < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have h₅ : 1+(N+1:ℝ)*Real.log b ≤ ν/2*k := by
    have h₆ := mul_le_mul_of_nonneg_left h₄ hv.le
    unfold ν Join.Sample.rate at h₆ ⊢
    linarith only [h₂ p hκ,h₆]
  have h₇ := mul_nonneg (show 0 ≤ (N+1:ℝ) by positivity) (Real.log_nonneg hb')
  refine ⟨?_,geometric_tail hv hv' h₃ hb₀ N (by linarith),?_⟩
  · intro j hj
    change Real.exp (-ν*j) ≤ _
    rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hh : (k:ℝ) ≤ j := Nat.cast_le.mpr hj
    linarith [Real.add_one_le_exp (ν*j), mul_le_mul_of_nonneg_left hh hv.le]
  · change 1/(b:ℝ)^N ≤ ν/8
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact h₃.trans (mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_right₀ hb' hN) hv.le)

end Chvatal.Cuts
