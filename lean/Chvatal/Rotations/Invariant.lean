import Chvatal.Rotations.History

/-!
# Two bounds propagated from level to level

We need the sum of norms for single positions and the sum of squared
norms for intervals. Adding the present visit costs at most the total
mass in either estimate, before applying the triangle inequality.
-/

namespace Chvatal.Rotations.Level

open Finset
open scoped Classical

variable {V W W' P : Type*} [Fintype V] [Fintype P]
    {L : Level V W} {L' : Level V W'} {block : V → P} {ρ : ℝ}

structure Invariant (L : Level V W) (block : V → P) (ρ : ℝ) : Prop where
  cap : ∀ v, L.mass v ≤ 1
  points : ∑ v, size (L.trail {v}) ≤ L.total
  blocks : ∑ p, energy (L.trail (block ⁻¹' {p})) ≤ 4*ρ^2*L.total

lemma present_sum (L : Level V W) (block : V → P) :
    ∑ p, ∑ v, L.present (block ⁻¹' {p}) v = L.total := by
  rw [sum_comm]
  simp [present,total]

lemma Invariant.including_points (h : L.Invariant block ρ) :
    ∑ v, size (L.including {v}) ≤ 2*L.total := by
  calc
    _ ≤ ∑ v, (size (L.trail {v}) + ∑ x, L.present {v} x) := by
      apply sum_le_sum
      intro v _
      have hn (x : V) : 0 ≤ L.present {v} x := by
        unfold present
        split
        · exact L.mass_nonneg _
        · exact le_rfl
      have hh := energy_mono (L.including_nonneg {v}) (L.including_le {v})
      exact (Real.sqrt_le_sqrt hh).trans ((size_add _ _).trans
        (add_le_add le_rfl (size_le_sum hn)))
    _ ≤ _ := by
      rw [sum_add_distrib,show ∑ v, ∑ x, L.present {v} x = L.total from L.present_sum id]
      linarith [h.points]

lemma Invariant.including_blocks (h : L.Invariant block ρ) (hr : 4*ρ^2 ≤ 1) :
    ∑ p, energy (L.including (block ⁻¹' {p})) ≤ 4*L.total := by
  have hp (U : Set V) : energy (L.present U) ≤ ∑ v, L.present U v := by
    have hh (v : V) : 0 ≤ L.present U v ∧ L.present U v ≤ 1 := by
      unfold present
      split
      · exact ⟨L.mass_nonneg v,h.cap v⟩
      · exact ⟨le_rfl,zero_le_one⟩
    simpa only [one_mul] using energy_le_sum (fun v ↦ (hh v).1) (fun v ↦ (hh v).2)
  calc
    _ ≤ ∑ p, 2*(energy (L.trail (block ⁻¹' {p})) + ∑ x, L.present (block ⁻¹' {p}) x) := by
      apply sum_le_sum
      intro p _
      exact (energy_mono (L.including_nonneg _) (L.including_le _)).trans
        ((energy_add _ _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hp _)) (by norm_num)))
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,L.present_sum]
      linarith [h.blocks,mul_le_mul_of_nonneg_right hr L.total_nonneg]

def Contracts (L : Level V W) (L' : Level V W') (ρ : ℝ) (U : Set V) :=
  energy (L'.trail U) ≤ ρ^2 * energy (L.including U)

theorem Invariant.step (h : L.Invariant block ρ) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/2)
    (hc : ∀ v, L'.mass v ≤ 1) (hg : 2*L.total ≤ L'.total)
    (hs : ∀ v, Contracts L L' ρ {v})
    (hb : ∀ p, Contracts L L' ρ (block ⁻¹' {p})) :
    L'.Invariant block ρ := by
  refine ⟨hc,?_,?_⟩
  · calc
      _ ≤ ∑ v, ρ * size (L.including {v}) := by
        apply sum_le_sum
        intro v _
        apply size_le (mul_nonneg hr (size_nonneg _))
        rw [mul_pow,size_sq]
        exact hs v
      _ ≤ _ := by
        rw [← mul_sum]
        nlinarith [mul_le_mul_of_nonneg_left h.including_points hr,L.total_nonneg]
  · have hr₂ : 4*ρ^2 ≤ 1 := by nlinarith
    calc
      _ ≤ ∑ p, ρ^2 * energy (L.including (block ⁻¹' {p})) := sum_le_sum fun p _ ↦ hb p
      _ ≤ _ := by
        rw [← mul_sum]
        have hl : L.total ≤ L'.total := by linarith [L.total_nonneg]
        nlinarith [mul_le_mul_of_nonneg_left
          ((h.including_blocks hr₂).trans (mul_le_mul_of_nonneg_left hl (by norm_num))) (sq_nonneg ρ)]

end Chvatal.Rotations.Level
