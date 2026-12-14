import Chvatal.Cuts.Fibres

/-! # Expansion in cells at the large scales -/

namespace Chvatal.Cuts

open Finset
open scoped Classical

variable {V X : Type*} [Finite V] [Finite X] {G : SimpleGraph V} {cell : V → X}
    {B b r : ℕ} {h c : ℝ} {Y : Set V}

private lemma gain (hb : 0 < b) (hB : 0 < B) (hr : b^16 ≤ r) (hh : 0 < h)
    (hc : 100*h*(2*B)*(1+2*B*|c|) ≤ b) :
    100*h*(2*B)*(1+c*(2*B*b*(r:ℝ))^(1-(1/4:ℝ))) ≤ (r:ℝ)^(7/8:ℝ) := by
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hx : 1 ≤ 2*(B:ℝ)*b := by exact_mod_cast (show 0 < 2*B*b by positivity)
  have hy : 1 ≤ (r:ℝ)^(3/4:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hr') (by norm_num)
  have hz : (2*(B:ℝ)*b)^(3/4:ℝ) ≤ 2*B*b := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (3/4:ℝ) ≤ 1)
  have h₁ : (b:ℝ)^2 ≤ (r:ℝ)^(1/8:ℝ) := by
    have hh' : (b:ℝ)^16 ≤ r := by exact_mod_cast hr
    have ht := Real.rpow_le_rpow (by positivity) hh' (by norm_num : (0:ℝ) ≤ 1/8)
    rw [← Real.rpow_natCast_mul (by positivity)] at ht
    norm_num at ht
    exact ht
  have h₂ : 1+c*(2*B*b*(r:ℝ))^(1-(1/4:ℝ)) ≤
      (1+2*B*|c|)*b*(r:ℝ)^(3/4:ℝ) := by
    rw [show (1-(1/4:ℝ)) = 3/4 by norm_num,Real.mul_rpow (by positivity) (by positivity)]
    calc
      _ ≤ (b:ℝ)*(r:ℝ)^(3/4:ℝ) + |c| * (2*B*b*(r:ℝ)^(3/4:ℝ)) := by
        apply add_le_add (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hb) hy)
        exact (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz (by positivity)) (by positivity))
      _ = _ := by ring
  calc
    _ ≤ 100*h*(2*B)*((1+2*B*|c|)*b*(r:ℝ)^(3/4:ℝ)) := by gcongr
    _ = 100*h*(2*B)*(1+2*B*|c|)*b*(r:ℝ)^(3/4:ℝ) := by ring
    _ ≤ (b:ℝ)*b*(r:ℝ)^(3/4:ℝ) := by gcongr
    _ ≤ (r:ℝ)^(1/8:ℝ)*(r:ℝ)^(3/4:ℝ) := by rw [← sq]; gcongr
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num

theorem large_cells (s : Sizes cell b B) (hg : Power G (1/4) c)
    (hh : 0 < h) (hc : 100*h*(2*B)*(1+2*B*|c|) ≤ b)
    (hr : b^16 ≤ r) (hy : Small G cell r Y) :
    100*(h/(r:ℝ)^(7/8:ℝ))*Y.ncard ≤ (neighbors G Y \ Y).ncard := by
  have hb := s.pos
  have hB := s.one
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have he := power_expansion hg (by norm_num) (M := 2*B*b*r) (δ := 1/(2*B))
    (by positivity) (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith) Y fun C ↦ by
      obtain ⟨hl,hu⟩ := s.component hy C
      have hu' : 2*(B:ℝ)*C.supp.ncard + Nat.card V ≤ 2*(B:ℝ)*Nat.card V := by exact_mod_cast hu
      refine ⟨by exact_mod_cast hl,?_⟩
      field_simp
      linarith
  have hg' := gain hb hB hr hh hc
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = 100*h*(2*B)*(1/(2*B)*(Y.ncard:ℝ)) := by field_simp
    _ ≤ 100*h*(2*B)*((1+c*(2*B*b*(r:ℝ))^(1-(1/4:ℝ)))*(neighbors G Y \ Y).ncard) := by
      gcongr
    _ = (neighbors G Y \ Y).ncard*(100*h*(2*B)*(1+c*(2*B*b*(r:ℝ))^(1-(1/4:ℝ)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg' (by positivity)

end Chvatal.Cuts
