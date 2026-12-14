import Chvatal.Cells.Charges

/-!
# Uniform scale for the spanning tree of the labels

These numerical conditions involve only d and the component power
constant. The ambient ball radii require a separate lower bound on
s in terms of g.
-/

noncomputable section

namespace Chvatal.Cells

variable {d s : ℕ} {c : ℝ}

def minSize (d s : ℕ) : ℝ := s / (3 * (D₀ d : ℝ))

def ratio (d : ℕ) : ℕ := 30 * (D₀ d) ^ 2

def chargeCoeff (d : ℕ) : ℝ := (201 / Real.log d + 1) * (d + 1)

private theorem charge_small (hd : 1 < d) (hs : 1 ≤ s)
    (hh : chargeCoeff d ≤ (s : ℝ) ^ (0.025 : ℝ)) :
    (1.002 * scale d s + 1) * ((d : ℝ) + 1) ≤ (s : ℝ) ^ (0.05 : ℝ) := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hlog := Real.log_pos hd'
  have hp := zero_lt_one.trans_le hs'
  have ht := Real.one_le_rpow hs' (show (0 : ℝ) ≤ 0.025 by norm_num)
  have he := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (0.025 : ℝ))
  rw [Real.log_rpow hp] at he
  have hh' : 1.002 * scale d s ≤ 201 / Real.log d * (s : ℝ) ^ (0.025 : ℝ) := by
    unfold scale
    rw [Real.log_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog]
    push_cast
    linarith
  rw [show (0.05 : ℝ) = 0.025 + 0.025 by norm_num, Real.rpow_add hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
  unfold chargeCoeff
  rw [mul_right_comm _ ((d : ℝ) + 1)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith

theorem layer_scale (hd : 1 < d) (hc : 0 < c) :
    ∃ n : ℕ, ∀ s : ℕ, n ≤ s → 1 ≤ s ∧ 200 ≤ minSize d s ∧
      minSize d s * c ≤ ((s ^ 100 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ∧
      (1.002 * scale d s + 1) * ((d : ℝ) + 1) ≤ (s : ℝ) ^ (0.05 : ℝ) ∧
      (s : ℝ) ^ (0.05 : ℝ) * (s : ℝ) ^ (0.601 : ℝ) * (s : ℝ) ^ (0.055 : ℝ) ≤
        minSize d s / 25 ∧
      (s : ℝ) ^ (19.7 : ℝ) * (2 * (s : ℝ) ^ (0.05 : ℝ)) ≤ (s : ℝ) ^ (19.8 : ℝ) := by
  let C := max (max (600 * (D₀ d : ℝ)) c) (max (chargeCoeff d) 2)
  have hc' : c ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC := hc.trans_le hc'
  obtain ⟨m, hm⟩ := exists_nat_ge (C ^ (0.025 : ℝ)⁻¹)
  refine ⟨max 1 m, fun s hs => ?_⟩
  obtain ⟨hs₁, hm'⟩ := max_le_iff.mp hs
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs₁
  have hp := zero_lt_one.trans_le hs'
  have hD : 1 ≤ (D₀ d : ℝ) := by
    exact_mod_cast (show 1 ≤ D₀ d from Nat.mul_pos (by decide : 0 < 10 ^ 16)
      (by omega : 0 < d))
  have hD' := zero_lt_one.trans_le hD
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) (hm.trans (Nat.cast_le.mpr hm'))
    (show (0 : ℝ) ≤ 0.025 by norm_num)
  rw [Real.rpow_inv_rpow hC.le (by norm_num)] at hh
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ :=
    (show (600 * (D₀ d : ℝ) ≤ (s : ℝ) ^ (0.025 : ℝ) ∧ c ≤ (s : ℝ) ^ (0.025 : ℝ)) ∧
      chargeCoeff d ≤ (s : ℝ) ^ (0.025 : ℝ) ∧ 2 ≤ (s : ℝ) ^ (0.025 : ℝ) by
        simpa only [C, max_le_iff] using hh)
  have hle : (s : ℝ) ^ (0.025 : ℝ) ≤ s := by
    simpa using Real.rpow_le_rpow_of_exponent_le hs' (show (0.025 : ℝ) ≤ 1 by norm_num)
  refine ⟨hs₁, ?_, ?_, charge_small hd hs₁ h₃, ?_, ?_⟩
  · rw [minSize, le_div_iff₀ (by positivity)]
    linarith
  · have hsize : minSize d s ≤ s := by
      rw [minSize, div_le_iff₀ (by positivity)]
      exact le_mul_of_one_le_right hp.le (by linarith)
    refine (mul_le_mul hsize (h₂.trans hle) hc.le hp.le).trans ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hp.le, ← sq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs' (by norm_num)
  · have hh' : 75 * (D₀ d : ℝ) ≤ (s : ℝ) ^ (0.294 : ℝ) := by
      exact le_trans (by linarith : 75 * (D₀ d : ℝ) ≤ (s : ℝ) ^ (0.025 : ℝ))
        (Real.rpow_le_rpow_of_exponent_le hs' (by norm_num))
    rw [minSize, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity),
      mul_assoc _ 25, show 25 * (3 * (D₀ d : ℝ)) = 75 * D₀ d by ring]
    refine (mul_le_mul_of_nonneg_left hh' (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp,
      show (0.05 : ℝ) + 0.601 + 0.055 + 0.294 = 1 by norm_num, Real.rpow_one]
  · have ht := h₄.trans (Real.rpow_le_rpow_of_exponent_le hs'
      (show (0.025 : ℝ) ≤ 0.05 by norm_num))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht
      (by positivity)) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp, ← Real.rpow_add hp,
      show (19.7 : ℝ) + (0.05 + 0.05) = 19.8 by norm_num]

end Chvatal.Cells
