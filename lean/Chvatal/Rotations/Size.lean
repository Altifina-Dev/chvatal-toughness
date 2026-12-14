import Chvatal.Rotations.Energy
import Mathlib.Analysis.Real.Sqrt

/-! # Euclidean size estimates used for histories of individual vertices -/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {x y : V → ℝ} {a : ℝ}

noncomputable def size (x : V → ℝ) := Real.sqrt (energy x)

lemma size_nonneg (x : V → ℝ) : 0 ≤ size x := Real.sqrt_nonneg _

lemma size_sq (x : V → ℝ) : size x ^ 2 = energy x :=
  Real.sq_sqrt (energy_nonneg _)

lemma size_le (ha : 0 ≤ a) (h : energy x ≤ a^2) : size x ≤ a :=
  le_of_sq_le_sq ((size_sq _).trans_le h) ha

lemma entry_le_size (x : V → ℝ) (v : V) : x v ≤ size x := by
  apply le_of_sq_le_sq _ (size_nonneg _)
  rw [size_sq]
  exact single_le_sum (f := fun u ↦ x u ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ v)

lemma size_add (x y : V → ℝ) : size (x+y) ≤ size x + size y := by
  have hh : (∑ v, x v * y v)^2 ≤ energy x * energy y :=
    sum_mul_sq_le_sq_mul_sq univ x y
  have hc : ∑ v, x v * y v ≤ size x * size y := by
    apply le_of_sq_le_sq _ (mul_nonneg (size_nonneg x) (size_nonneg y))
    rwa [mul_pow,size_sq,size_sq]
  apply size_le (add_nonneg (size_nonneg x) (size_nonneg y))
  have he : energy (x+y) = energy x + 2*(∑ v, x v*y v) + energy y := by
    unfold energy
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    ring
  rw [he,add_sq,size_sq,size_sq]
  linarith

lemma energy_le_sum (hx : ∀ v, 0 ≤ x v) (ha : ∀ v, x v ≤ a) :
    energy x ≤ a * ∑ v, x v := by
  rw [mul_sum]
  exact sum_le_sum fun v _ ↦ by rw [sq]; exact mul_le_mul_of_nonneg_right (ha v) (hx v)

lemma size_le_sum (hx : ∀ v, 0 ≤ x v) : size x ≤ ∑ v, x v := by
  apply size_le (sum_nonneg fun v _ ↦ hx v)
  rw [sq]
  exact energy_le_sum hx (fun v ↦ single_le_sum (f := x) (fun i _ ↦ hx i) (mem_univ v))

end Chvatal.Rotations
