import Chvatal.Rotations.Omit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Choosing the weight thresholds

The finite thinning estimate has density two and degree linear in t.
This lets us fix the light threshold and the contraction factor before
choosing t. We use no asymptotic power comparison here.
-/

namespace Chvatal.Rotations

lemma rates_exist (D : ℕ) (hD : 1 ≤ D) :
    ∃ n : ℕ, ∀ t : ℕ, n ≤ t →
      ∃ α ρ τ : ℝ, Rates t (2+1) (D*t+1) α ρ τ := by
  let τ : ℝ := 1/(32*(D+1:ℝ))
  have ht : 0 < τ := by unfold τ; positivity
  have he : 32*(D+1:ℝ)*τ = 1 := by unfold τ; field_simp
  have ht' : τ ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) ht.le]
  let ρ := τ / 400
  have hr : 0 < ρ := by unfold ρ; positivity
  obtain ⟨n,hn⟩ := exists_nat_ge (3072*((D:ℝ)+1) / ρ^2)
  refine ⟨max 32 n,fun t h ↦ ?_⟩
  have h₁ : (32:ℝ) ≤ t := by exact_mod_cast (max_le_iff.mp h).1
  have h₂ := (div_le_iff₀ (sq_pos_of_pos hr)).mp
    (hn.trans (Nat.cast_le.mpr (max_le_iff.mp h).2))
  have hp : (0:ℝ) < t := by linarith
  have hd : (D:ℝ)*t+1 ≤ (D+1:ℝ)*t := by linarith
  refine ⟨8/t,ρ,τ,by positivity,by field_simp,hr.le,?_,ht,?_,?_,?_,?_⟩
  · unfold ρ
    linarith
  · unfold ρ
    apply le_of_eq
    ring
  · push_cast
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hd ht.le,h₁,congrArg (· * (t:ℝ)) he]
  · push_cast
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hp)]
    linarith only [hd,mul_le_mul_of_nonneg_right h₂ hp.le]
  · have := Nat.mul_le_mul_right t hD
    omega

end Chvatal.Rotations
