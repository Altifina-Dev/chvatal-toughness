import Chvatal.LocalLemma.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative forms of the local lemma

The complementary product has an exponential lower bound when all values
are at most one half. For the symmetric form use the value 1/(D+1) if the
dependency bound D is positive. We treat D = 0 separately.
-/

namespace Chvatal.LocalLemma

variable {Ω I : Type*} {P : Law Ω} {bad : I → Set Ω} {near : I → Finset I}

theorem exp_neg_two_mul_le {y : ℝ} (h : 0 ≤ y) (h' : y ≤ 1 / 2) :
    Real.exp (-2 * y) ≤ 1 - y := by
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc
    1 ≤ (1 - y) * (2 * y + 1) := by nlinarith
    _ ≤ (1 - y) * Real.exp (2 * y) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)

/-- The complementary product bound following Lemma 2.1. -/
theorem complementary_product (x : I → ℝ) (T : Finset I)
    (hx : ∀ i ∈ T, 0 ≤ x i) (hx' : ∀ i ∈ T, x i ≤ 1 / 2) :
    Real.exp (-2 * ∑ i ∈ T, x i) ≤ ∏ i ∈ T, (1 - x i) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    fun i hi => exp_neg_two_mul_le (hx i hi) (hx' i hi)

/-- A bound on the sum of neighboring values suffices. -/
theorem exponential [Fintype I] (hind : Dependency P bad near)
    {x b : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1 / 2)
    (hs : ∀ i, ∑ j ∈ near i, x j ≤ b i)
    (hb : ∀ i, P.prob (bad i) ≤ x i * Real.exp (-2 * b i)) :
    0 < P.prob (avoid bad Finset.univ) := by
  apply asymmetric hind hx (fun i => (hx' i).trans_lt (by norm_num))
  intro i
  refine (hb i).trans (mul_le_mul_of_nonneg_left ?_ (hx i))
  refine le_trans ?_ (complementary_product x (near i) (fun j _ => hx j) (fun j _ => hx' j))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hs i) (by norm_num))

private theorem symmetric_power {d : ℕ} (hd : 0 < d) :
    Real.exp (-1) ≤ (1 - 1 / (d + 1 : ℝ)) ^ d := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hx : (0 : ℝ) < 1 - 1 / (d + 1 : ℝ) := by
    exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have h : Real.exp (-(1 / d)) ≤ 1 - 1 / (d + 1 : ℝ) := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    calc
      1 = (1 - 1 / (d + 1 : ℝ)) * (1 / d + 1) := by
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hx.le
  calc
    Real.exp (-1) = Real.exp (-(1 / d)) ^ d := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h _

/-- Symmetric form, including collections of mutually independent events. -/
theorem symmetric [Fintype I] (hind : Dependency P bad near)
    {d : ℕ} (hd : ∀ i, (near i).card ≤ d)
    (hb : ∀ i, P.prob (bad i) ≤ 1 / (Real.exp 1 * (d + 1 : ℝ))) :
    0 < P.prob (avoid bad Finset.univ) := by
  by_cases h : d = 0
  · subst d
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    apply asymmetric hind (x := fun _ => Real.exp (-1))
      (fun _ => (Real.exp_pos _).le) (fun _ => hlt)
    intro i
    have hne := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hd i))
    simpa [hne, Real.exp_neg, one_div] using hb i
  have hp : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero h
  let v : ℝ := 1 / (d + 1 : ℝ)
  have hv : 0 ≤ v := by unfold v; positivity
  have hv' : v < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  apply asymmetric hind (x := fun _ => v) (fun _ => hv) (fun _ => hv')
  intro i
  rw [Finset.prod_const]
  calc
    _ ≤ 1 / (Real.exp 1 * (d + 1 : ℝ)) := hb i
    _ = v * Real.exp (-1) := by simp [v, Real.exp_neg, one_div, mul_comm]
    _ ≤ v * (1 - v) ^ d := mul_le_mul_of_nonneg_left (symmetric_power (Nat.pos_of_ne_zero h)) hv
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (sub_nonneg.mpr hv'.le) (sub_le_self _ hv) (hd i)) hv

end Chvatal.LocalLemma
