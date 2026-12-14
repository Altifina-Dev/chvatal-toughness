import Chvatal.Rotations.Ownership
import Chvatal.MakeSwitch.Loads

/-!
# Spreading a weight vector along a sparse family of arcs

We work with squared norms throughout. The estimates here apply to
each active family of descendants separately.
-/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [DecidableEq V]
    {J : Finset E} {f g : E → V} {b d : ℕ}

noncomputable def energy {X : Type*} [Fintype X] (x : X → ℝ) := ∑ v, (x v)^2

noncomputable def send (J : Finset E) (f g : E → V) (x : V → ℝ) (v : V) :=
  ∑ e ∈ J with g e = v, x (f e)

lemma energy_nonneg {X : Type*} [Fintype X] (x : X → ℝ) : 0 ≤ energy x :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

lemma sum_sq_bound (J : Finset E) (w : E → ℝ) :
    (∑ e ∈ J, w e)^2 ≤ J.card * ∑ e ∈ J, (w e)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq J (fun _ ↦ (1:ℝ)) w

lemma group_by (J : Finset E) (f : E → V) (w : E → ℝ) :
    ∑ v, ∑ e ∈ J with f e = v, w e = ∑ e ∈ J, w e := by
  simp only [sum_filter]
  rw [sum_comm]
  simp

lemma Bound.pull (h : Bound J f b) (x : V → ℝ) :
    ∑ e ∈ J, (x (f e))^2 ≤ b * energy x := by
  rw [← group_by J f,energy,mul_sum]
  apply sum_le_sum
  intro v _
  calc
    _ = ∑ _e ∈ J with f _e = v, (x v)^2 := by
      exact sum_congr rfl fun e he ↦ by rw [(mem_filter.mp he).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h v)) (sq_nonneg _)

lemma energy_send (hf : Bound J f b) (hg : Bound J g d) (x : V → ℝ) :
    energy (send J f g x) ≤ (d:ℝ) * b * energy x := by
  calc
    _ ≤ ∑ v, (d:ℝ) * ∑ e ∈ J with g e = v, (x (f e))^2 := by
      apply sum_le_sum
      intro v _
      apply (sum_sq_bound _ (fun e ↦ x (f e))).trans
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hg v)) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (d:ℝ) * ∑ e ∈ J, (x (f e))^2 := by rw [← mul_sum,group_by J g]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf.pull x) (Nat.cast_nonneg _)

lemma energy_add {X : Type*} [Fintype X] (x y : X → ℝ) :
    energy (x+y) ≤ 2*(energy x + energy y) := by
  unfold energy
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro v _
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (x v-y v)]

lemma energy_mono {X : Type*} [Fintype X] {x y : X → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, x i ≤ y i) : energy x ≤ energy y :=
  sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hx i) (h i) _

lemma energy_scale {X : Type*} [Fintype X] (x : X → ℝ) (a : ℝ) :
    energy (fun i ↦ a * x i) = a^2 * energy x := by
  simp only [energy,mul_pow,← mul_sum]

lemma sparse_energy [DecidableEq E] (hs : Sparse J f g b)
    (hf : Bound J f d) (hg : Bound J g d) (x : V → ℝ) :
    energy (send J f g x) ≤ 4 * (b:ℝ) * d * energy x := by
  obtain ⟨L,hl,hf',hg'⟩ := ownership hs
  have he : send J f g x = send L f g x + send (J \ L) f g x := by
    funext v
    simp only [Pi.add_apply,send,sum_filter]
    rw [add_comm,sum_sdiff hl]
  rw [he]
  apply (energy_add _ _).trans
  have h₁ := energy_send hf' (hg.subset hl) x
  have h₂ := energy_send (hf.subset sdiff_subset) hg' x
  linarith

end Chvatal.Rotations
