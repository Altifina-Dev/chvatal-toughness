import Chvatal.Thinning.Neighbors
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The order of parameter choices in Lemma 2.7

First choose the repetition count large enough in terms of the neighborhood
fraction. Then choose the small-set density parameter, uniformly in the
degree bound, graph order and range of tested sizes.
-/

namespace Chvatal.Thinning

open SimpleGraph

private theorem eventually_rpow {a : ℝ} (ha : 0 < a) (b : ℝ) (hb : 0 ≤ b) :
    ∃ n : ℕ, ∀ g : ℕ, n ≤ g → b ≤ (g : ℝ) ^ a := by
  obtain ⟨n, hn⟩ := exists_nat_ge (b ^ a⁻¹)
  refine ⟨n, fun g hg => ?_⟩
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hb _) (hn.trans (Nat.cast_le.mpr hg)) ha.le
  rwa [Real.rpow_inv_rpow hb ha.ne'] at h

/-- An exponent of 1.000001 suffices for the degree and 0.00001 for the
internal edge density, for all sufficiently large repetition counts. -/
theorem scales {β : ℝ} (hb : 0 < β) :
    ∃ g₀ : ℕ, ∀ g : ℕ, g₀ ≤ g →
      1 ≤ 6 * (g : ℝ) / β ∧
      100 * (6 * (g : ℝ) / β) ≤ (g : ℝ) ^ (1.000001 : ℝ) - 1 ∧
      2 ≤ (g : ℝ) ^ (0.00001 : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max β 1)
  obtain ⟨p, hp⟩ := eventually_rpow (show (0 : ℝ) < 0.000001 by norm_num)
    (600 / β + 1) (by positivity)
  obtain ⟨q, hq⟩ := eventually_rpow (show (0 : ℝ) < 0.00001 by norm_num) 2 (by norm_num)
  refine ⟨max (max n p) q, fun g hg => ?_⟩
  obtain ⟨hnp, hq'⟩ := max_le_iff.mp hg
  obtain ⟨hn', hp'⟩ := max_le_iff.mp hnp
  obtain ⟨hβ, h₁⟩ := max_le_iff.mp (hn.trans (Nat.cast_le.mpr hn'))
  have hg' := zero_lt_one.trans_le h₁
  refine ⟨(le_div_iff₀ hb).mpr (by linarith), ?_, hq g hq'⟩
  rw [show (1.000001 : ℝ) = 1 + 0.000001 by norm_num, Real.rpow_add hg', Real.rpow_one]
  have h := mul_le_mul_of_nonneg_left (hp g hp') hg'.le
  have he : 100 * (6 * (g : ℝ) / β) = g * (600 / β) := by ring
  rw [he]
  linarith

/-- Lemma 2.7. The index of the target sets may have cardinality one,
two or three. The two thresholds are fixed before the graph and M. -/
theorem thin {β : ℝ} (hb : 0 < β) :
    ∃ g₀ : ℕ, ∀ g : ℕ, g₀ ≤ g → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ : ℝ, γ ≤ γ₀ → ∀ {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
        [DecidableEq I] (G : SimpleGraph V) (R : I → Set V) (f M : ℕ),
      Fintype.card I ≤ 3 → 0 < f →
      (∀ v, (G.neighborSet v).ncard ≤ f) →
      (∀ x i, β * (f : ℝ) ≤ (R i ∩ G.neighborSet x).ncard) →
      (∀ X : Finset V, X.card ≤ M →
        ((G.induce (↑X : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * X.card) →
      ∃ u : Trial V I g → V, Selected G R g M u
        ((g : ℝ) ^ (1.000001 : ℝ) - 1) ((g : ℝ) ^ (0.00001 : ℝ)) := by
  obtain ⟨g₀, hg₀⟩ := scales hb
  refine ⟨g₀, fun g hg => ?_⟩
  obtain ⟨hd, hd', he⟩ := hg₀ g hg
  have hp := zero_lt_one.trans_le hd
  refine ⟨threshold (6 * g / β) / (6 * g / β), div_pos (threshold_pos hd) hp, ?_⟩
  intro γ hγ V I _ _ _ _ G R f M hI hf hdeg hl hs
  obtain ⟨u, hu, h₁, h₂⟩ := thin_neighbors hI hb hf hd
    ((le_div_iff₀' hp).mp hγ) hdeg hl hs
  exact ⟨u, hu, fun v => (h₁ v).trans hd',
    fun X hX => (h₂ X hX).trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

end Chvatal.Thinning
