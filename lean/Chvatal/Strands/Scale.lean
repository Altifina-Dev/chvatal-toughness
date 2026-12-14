import Chvatal.Strands.Spacing

/-!
# Comparing the cover parameter with the module parameter

Taking an integer part for the cover parameter keeps the short-cover
theorem on natural numbers. The exponent in the module parameter is
small enough that even its 200th power is below this integer part.
-/

noncomputable section

namespace Chvatal.Strands

open Filter LocalHall Cells

def quotaSize (m : ℕ) := ⌊(m : ℝ) ^ (0.000015 : ℝ)⌋₊

def quotaLength (u : ℕ) := 4 * ⌈Real.sqrt (u : ℝ)⌉₊

def strandLength (m : ℕ) := 2 * ⌈(m : ℝ) ^ (0.00001 : ℝ)⌉₊

def leafCount (t s : ℕ) := (pivotCount t)^depth t s

theorem quotaSize_top : Tendsto quotaSize atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro n
  exact (eventually_power (Nat.cast_nonneg n)
    (show (0 : ℝ) < 0.000015 by norm_num)).mono (fun _ h => Nat.le_floor h)

variable {m t C : ℕ}

lemma quotaSize_sandwich (hm : 1 ≤ m) : (moduleScale m)^200 ≤ quotaSize m ∧
    quotaSize m ≤ m := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hs : (moduleScale m : ℝ) ≤ (m : ℝ) ^ (0.0000000001 : ℝ) := Nat.floor_le (by positivity)
  have hu : (quotaSize m : ℝ) ≤ (m : ℝ) ^ (0.000015 : ℝ) := Nat.floor_le (by positivity)
  refine ⟨Nat.le_floor ?_, Nat.cast_le.mp (hu.trans ?_)⟩
  · rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hs _).trans ?_
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow_of_exponent_le hm' (by norm_num)
  · exact (Real.rpow_le_rpow_of_exponent_le hm' (by norm_num : (0.000015 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)

lemma quotaLength_bound (hm : 1 ≤ m) (hh : 4 ≤ (m : ℝ) ^ (0.0000025 : ℝ)) :
    quotaLength (quotaSize m) ≤ strandLength m := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hu : (quotaSize m : ℝ) ≤ (m : ℝ) ^ (0.000015 : ℝ) := Nat.floor_le (by positivity)
  have h₁ : Real.sqrt (quotaSize m : ℝ) ≤ (m : ℝ) ^ (0.0000075 : ℝ) := by
    refine (Real.sqrt_le_sqrt hu).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have h₂ := mul_le_mul_of_nonneg_right hh
    (Real.rpow_nonneg (Nat.cast_nonneg m) (0.0000075 : ℝ))
  rw [← Real.rpow_add (zero_lt_one.trans_le hm'),
    show (0.0000025 : ℝ) + 0.0000075 = 0.00001 by norm_num] at h₂
  apply (Nat.cast_le (α := ℝ)).mp
  unfold quotaLength strandLength
  push_cast
  linarith [Real.one_le_rpow hm' (show (0 : ℝ) ≤ 0.0000075 by norm_num),
    Nat.ceil_lt_add_one (Real.sqrt_nonneg (quotaSize m : ℝ)),
    Nat.le_ceil ((m : ℝ) ^ (0.00001 : ℝ))]

theorem Spacing.eventually (h : Spacing t) :
    ∀ᶠ m : ℕ in atTop, quotaSize m ≤ m ∧
      quotaLength (quotaSize m) ≤ strandLength m ∧
      Limits t (quotaSize m) m (moduleScale m) (slots t) (rounds t (moduleScale m))
        (depth t (moduleScale m)) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_power (show (0 : ℝ) ≤ 4 by norm_num) (show (0 : ℝ) < 0.0000025 by norm_num),
    moduleScale_top.eventually (eventually_ge_atTop 2),
    moduleScale_top.eventually (eventually_ge_atTop (slots t + 1)),
    moduleScale_top.eventually (Cuts.eventually_cast ((t : ℝ) ^ (1000 : ℝ)))]
      with m hm hh hs hd hj
  obtain ⟨h₁, h₂⟩ := quotaSize_sandwich hm
  exact ⟨h₂, quotaLength_bound hm hh, h.limits hs
    (ell_large h.scale.large (by omega) hj) h₁ h₂ hd⟩

end Chvatal.Strands
