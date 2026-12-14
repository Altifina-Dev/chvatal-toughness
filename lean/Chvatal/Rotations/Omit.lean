import Chvatal.Rotations.Invariant

/-! # At least three quarters of the mass can be used -/

namespace Chvatal.Rotations

open Finset
open scoped Classical

structure Rates (t b d : ℕ) (α ρ τ : ℝ) : Prop where
  scale : 0 ≤ α
  offers : α*t = 8
  pos : 0 ≤ ρ
  small : ρ ≤ 1/12
  light : 0 < τ
  omit_cost : 160000*ρ^2 ≤ τ^2
  receive : α*(1+d*τ) ≤ 1/2
  spread : 16*b*d*α^2 ≤ ρ^2
  degree : t ≤ d

namespace Level

variable {V W P : Type*} [Fintype V] [Fintype P]
    {L : Level V W} {block : V → P}
    {ρ τ α : ℝ} {t b d : ℕ}

def Keep (L : Level V W) (block : V → P) (τ : ℝ) (x : V) :=
  L.mass x < τ ∨ L.Frequent block τ x

theorem Invariant.kept (h : L.Invariant block ρ) (hr : Rates t b d α ρ τ) :
    3*L.total ≤ 4 * ∑ v with L.Keep block τ v, L.mass v := by
  let cost := fun v ↦ energy (L.history block v)
  have he : ∑ v, cost v ≤ 4*ρ^2*L.total := by
    unfold cost history energy
    rw [sum_comm]
    exact h.blocks
  have ha (v : V) : τ^2 * L.mass v ≤
      τ^2*(if L.Keep block τ v then L.mass v else 0) + 10000*cost v := by
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (energy_nonneg _))
    · rename_i hn
      have hh : τ ≤ L.mass v := le_of_not_gt (fun hl ↦ hn (.inl hl))
      have ht : (L.mass v/100)^2 < cost v :=
        lt_of_not_ge (fun hc ↦ hn (.inr ⟨hh,hc⟩))
      nlinarith [mul_le_mul_of_nonneg_left (h.cap v) (sq_nonneg τ),
        pow_le_pow_left₀ hr.light.le hh 2]
  have hk := sum_le_sum (s := univ) (fun v _ ↦ ha v)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,← mul_sum] at hk
  change τ^2 * L.total ≤ _ at hk
  have hh := mul_le_mul_of_nonneg_right hr.omit_cost L.total_nonneg
  apply le_of_mul_le_mul_left _ (pow_pos hr.light 2)
  linarith

end Level
end Chvatal.Rotations
