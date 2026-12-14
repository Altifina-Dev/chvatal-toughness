import Chvatal.Rotations.Omit

/-! # Lower bound for the total offered and upper bound at one pivot -/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {V E W P : Type*} [DecidableEq V] [Fintype P]
  {J : Finset E} {f g : E → V} {t b d : ℕ} {α ρ τ : ℝ}
  {L : Level V W} {block : V → P}

structure Distribution (L : Level V W) (block : V → P) (τ : ℝ) (t d : ℕ)
    (J : Finset E) (f g : E → V) : Prop where
  out : Bound J f t
  incoming : Bound J g d
  use : ∀ v, L.Keep block τ v → #{e ∈ J | f e = v} = t
  unique : ∀ v, #{e ∈ J | g e = v ∧ τ ≤ L.mass (f e)} ≤ 1

omit [Fintype P] in
lemma send_cap (hin : Bound J g d) (hr : Rates t b d α ρ τ)
    (hc : ∀ v, L.mass v ≤ 1) (v : V)
    (hu : #{e ∈ J | g e = v ∧ τ ≤ L.mass (f e)} ≤ 1) :
    α * send J f g L.mass v ≤ 1/2 := by
  let S := {e ∈ J | g e = v}
  have hh : #{e ∈ S | τ ≤ L.mass (f e)} ≤ 1 := by
    simpa only [S,filter_filter] using hu
  have he : send J f g L.mass v ≤ 1 + d*τ := by
    calc
      _ ≤ ∑ e ∈ S, ((if τ ≤ L.mass (f e) then (1:ℝ) else 0) + τ) := by
        apply sum_le_sum
        intro e _
        split
        · exact (hc _).trans (le_add_of_nonneg_right hr.light.le)
        · rename_i hn
          simpa only [zero_add] using le_of_not_ge hn
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,sum_const,nsmul_eq_mul]
        exact add_le_add (by exact_mod_cast hh)
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hin v)) hr.light.le)
  exact (mul_le_mul_of_nonneg_left he hr.scale).trans hr.receive

variable [Fintype V]

lemma Distribution.offered (h : Distribution L block τ t d J f g)
    (hi : L.Invariant block ρ) (hr : Rates t b d α ρ τ) :
    6 * L.total ≤ ∑ e ∈ J, α * L.mass (f e) := by
  let S : Set V := {v | L.Keep block τ v}
  have hh (v : V) (hv : v ∈ S) :
      ∑ e ∈ J with f e = v, α * L.mass (f e) = 8 * L.mass v := by
    calc
      _ = ∑ _e ∈ J with f _e = v, α * L.mass v :=
        sum_congr rfl fun e he ↦ by rw [(mem_filter.mp he).2]
      _ = _ := by
        rw [sum_const,h.use v hv,nsmul_eq_mul,← mul_assoc,mul_comm (t:ℝ),hr.offers]
  rw [← group_by J f]
  calc
    _ ≤ 8 * ∑ v with L.Keep block τ v, L.mass v := by linarith [hi.kept hr]
    _ = ∑ v with L.Keep block τ v, ∑ e ∈ J with f e = v, α * L.mass (f e) := by
      rw [mul_sum]
      exact sum_congr rfl fun v hv ↦ (hh v (mem_filter.mp hv).2).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun v _ _ ↦ sum_nonneg fun e _ ↦ mul_nonneg hr.scale (L.mass_nonneg _)

end Chvatal.Rotations
