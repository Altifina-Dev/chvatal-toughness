import Chvatal.Cuts.CellPlan

/-! # Charging the labels of tested and untested cell groups -/

namespace Chvatal.Cuts

open Finset Join.Sample Groups
open scoped Classical

variable {V X : Type*} [Finite V] [Finite X] {cell : V → X} {U : Set X}
    {B b P r a m : ℕ} {D h : ℝ}

noncomputable def edgeGoal (cell : V → X) (h : ℝ) (r : ℕ) (U : Set X) :=
  demand (rate h (7/8) r) (cell ⁻¹' U)

noncomputable def cutoff (D : ℝ) (b r a : ℕ) :=
  D * b * a * (r:ℝ)^(1/16:ℝ)

lemma cutoff_lower (hr : 0 < r) (ha : 0 < a) (hd : 1 ≤ D*b) :
    D*b ≤ cutoff D b r a := by
  have he : 1 ≤ (r:ℝ)^(1/16:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hr) (by norm_num)
  have he' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hh : 0 ≤ D*b := by linarith
  exact (le_mul_of_one_le_right hh he').trans
    (le_mul_of_one_le_right (mul_nonneg hh (Nat.cast_nonneg a)) he)

lemma edges_of_labels (s : Sizes cell b B) (hh : 0 < h) (hr : 0 < r) (U : Set X) :
    h*b*U.ncard ≤ ((edgeGoal cell h r U:ℝ)+1)*(r:ℝ)^(7/8:ℝ) := by
  have hn : (b:ℝ)*U.ncard ≤ (cell ⁻¹' U).ncard := by exact_mod_cast (s.bounds U).1
  have hl : h/(r:ℝ)^(7/8:ℝ)*(cell ⁻¹' U).ncard < (edgeGoal cell h r U:ℝ)+1 :=
    Nat.lt_floor_add_one _
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hl
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hn hh.le).trans hl.le

lemma short_cell (s : Sizes cell b B) (hh : 0 < h) (hp : 0 < P) (hd : 1 ≤ D*b)
    (hr : 0 < r) (ha : 0 < a)
    (hj : (slots P (edgeGoal cell h r U):ℝ) < cutoff D b r a) :
    (U.ncard:ℝ) ≤ 16*P*D/h * (r:ℝ)^(15/16:ℝ) * a := by
  let l := edgeGoal cell h r U
  have hb := s.pos
  have he : (l:ℝ)+1 ≤ 8*P*((slots P l:ℝ)+1) := by
    exact_mod_cast (show l+1 ≤ 8*P*(slots P l+1) from slots_upper hp l)
  have hk : (slots P l:ℝ)+1 ≤ 2*cutoff D b r a := by
    have hc := hd.trans (cutoff_lower hr ha hd)
    unfold l
    linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < h*b)
  calc
    _ ≤ ((l:ℝ)+1)*(r:ℝ)^(7/8:ℝ) := edges_of_labels s hh hr U
    _ ≤ 8*P*(2*cutoff D b r a)*(r:ℝ)^(7/8:ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (he.trans (mul_le_mul_of_nonneg_left hk (by positivity))) (by positivity)
    _ = _ := by
      unfold cutoff
      rw [show (15/16:ℝ) = 1/16+7/8 by norm_num,Real.rpow_add (by positivity)]
      field_simp
      ring

lemma long_cell (s : Sizes cell b B) (hh : 0 < h) (hr : 0 < r)
    (hj : 0 < edgeGoal cell h r U) (hm : edgeGoal cell h r U ≤ 4*B*b*m) :
    (U.ncard:ℝ) ≤ 8*B/h * (r:ℝ)^(15/16:ℝ) * m := by
  have hb := s.pos
  have hl : (edgeGoal cell h r U:ℝ)+1 ≤ 8*B*b*(m:ℝ) := by
    have he : (edgeGoal cell h r U:ℝ) ≤ 4*B*b*(m:ℝ) := by exact_mod_cast hm
    have he' : (1:ℝ) ≤ edgeGoal cell h r U := by exact_mod_cast hj
    linarith
  have hv : (r:ℝ)^(7/8:ℝ) ≤ (r:ℝ)^(15/16:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) (by norm_num)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < h*b)
  calc
    _ ≤ ((edgeGoal cell h r U:ℝ)+1)*(r:ℝ)^(7/8:ℝ) := edges_of_labels s hh hr U
    _ ≤ 8*B*b*(m:ℝ)*(r:ℝ)^(15/16:ℝ) := by gcongr
    _ = _ := by field_simp

end Chvatal.Cuts
