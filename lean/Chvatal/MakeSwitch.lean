import Chvatal.MakeSwitch.Extraction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A switch at any given vertex

This is Lemma 9.1 with real degree bounds and the natural logarithm.
The proof uses an integer reciprocal for the degree ratio, a discrete
penalty in the density maximum, and finite averaging for the disjoint
choice of paths. All constants are uniform in the graph and its order.
-/

namespace Chvatal

open SimpleGraph

universe u

namespace MakeSwitch

lemma reciprocal (c : ℝ) (hc : 0 < c) : ∃ d : ℕ, 0 < d ∧ 1 ≤ d * c := by
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / c)
  have hd' : (0 : ℝ) < d := lt_trans (by positivity) hd
  exact ⟨d, by exact_mod_cast hd', ((div_lt_iff₀ hc).mp hd).le⟩

lemma binary_bound {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) + 1 ≤ Real.log (8 * n) / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  have h : 2 ^ (Nat.log 2 n + 1) ≤ 8 * n := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 hn.ne'
    omega
  have he : (2 : ℝ) ^ (Nat.log 2 n + 1) ≤ 8 * n := by exact_mod_cast h
  have := Real.log_le_log (by positivity) he
  rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at this

end MakeSwitch

open MakeSwitch

/-- Lemma 9.1. The input c may be any positive real number. For c above
one the degree assumptions are incompatible on a nonempty graph. -/
theorem one_switch {c : ℝ} (hc : 0 < c) :
    ∃ K t₀ : ℝ, 0 < K ∧ 0 < t₀ ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (t : ℝ), t₀ ≤ t →
        (∀ x, c * t ≤ ((G.neighborSet x).ncard : ℝ)) →
        (∀ x, ((G.neighborSet x).ncard : ℝ) ≤ t) → ∀ v : V,
        ∃ S : AccessedSwitch G v, (S.vertices.ncard : ℝ) ≤
          K * Real.log (8 * Fintype.card V) ^ 4 := by
  obtain ⟨d, hd, he⟩ := reciprocal c hc
  let L := coefficient (denominator d)
  have hL : 0 < L := by unfold L coefficient; omega
  have ht := threshold_pos hd
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨L / Real.log 2 ^ 4, threshold d, by positivity, by positivity, ?_⟩
  intro V _ G t ht₀ lo hi v
  have ht' : 0 < t := lt_of_lt_of_le (by exact_mod_cast ht) ht₀
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo (x) : ⌊t⌋₊ ≤ d * (G.neighborSet x).ncard := by
    have h : t ≤ d * ((G.neighborSet x).ncard : ℝ) := calc
      _ ≤ (d * c) * t := le_mul_of_one_le_left ht'.le he
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (lo x) hd'.le
    exact_mod_cast (Nat.floor_le ht'.le).trans h
  obtain ⟨S, hS⟩ := of_degree_ratio G v hd (Nat.le_floor ht₀) hlo (fun x ↦ Nat.le_floor (hi x))
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  refine ⟨S, ?_⟩
  calc
    _ ≤ (L : ℝ) * ((Nat.log 2 (Fintype.card V) : ℝ) + 1) ^ 4 := by
      unfold L
      exact_mod_cast hS
    _ ≤ (L : ℝ) * (Real.log (8 * Fintype.card V) / Real.log 2) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (binary_bound hn) _) (by positivity)
    _ = _ := by rw [div_pow]; ring

end Chvatal
