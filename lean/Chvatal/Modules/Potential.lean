import Chvatal.Cuts.Power

/-!
# Accounting for recursive splits of the remainder

A component of order x has potential x + 16 x^(3/4) + 4t.
At a split of a large set, small components gain enough in the
power term to pay for a power-bound failure. The constant term
pays for any toughness failure. Thus the sum of the potentials
never decreases at a split. This gives a direct alternative to
summing the charges in dyadic intervals.
-/

namespace Chvatal.Modules

open Finset
open scoped Classical

noncomputable section

def potential (t n : ℕ) : ℝ := n + 16 * (n : ℝ)^(3/4 : ℝ) + 4 * t

def charge (n x : ℕ) : ℝ := if 2*x ≤ n then (x : ℝ)^(3/4 : ℝ) else 0

lemma rpow_split (x : ℕ) :
    (x : ℝ)^(3/4 : ℝ) * (x : ℝ)^(1/4 : ℝ) = x := by
  rw [← Real.rpow_add' (Nat.cast_nonneg x) (by norm_num : (3:ℝ)/4 + 1/4 ≠ 0)]
  norm_num

lemma charge_gain {x n : ℕ} (h : x ≤ n) :
    16 * (x : ℝ) ≤ (16 * (x : ℝ)^(3/4 : ℝ) - 2 * charge n x) * (n : ℝ)^(1/4 : ℝ) := by
  unfold charge
  split
  next h' =>
    have hh : 8 * (x : ℝ)^(1/4 : ℝ) ≤ 7 * (n : ℝ)^(1/4 : ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg x),
        ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      norm_num
      have hh : 2 * (x : ℝ) ≤ n := by exact_mod_cast h'
      linarith [Nat.cast_nonneg (α := ℝ) x]
    have he := mul_le_mul_of_nonneg_left hh
      (Real.rpow_nonneg (Nat.cast_nonneg x) (3/4 : ℝ))
    linarith only [he, rpow_split x]
  next =>
    have he := Real.rpow_le_rpow (Nat.cast_nonneg x) (Nat.cast_le.mpr h) (by norm_num : (0:ℝ) ≤ 1/4)
    have hh := mul_le_mul_of_nonneg_left he
      (Real.rpow_nonneg (Nat.cast_nonneg x) (3/4 : ℝ))
    linarith only [hh, rpow_split x]

lemma big_root {n : ℕ} (hn : 16^4 ≤ n) : 16 ≤ (n : ℝ)^(1/4 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num
  exact_mod_cast hn

variable {n s t : ℕ} {I : Type*} [Fintype I]

lemma charge_nonneg (n m : ℕ) : 0 ≤ charge n m := by
  unfold charge
  split <;> positivity

lemma power_gain (hn : 16^4 ≤ n) (m : I → ℕ) (he : n = s + ∑ i, m i) :
    16 * (n : ℝ)^(3/4 : ℝ) ≤ s +
      16 * (∑ i, (m i : ℝ)^(3/4 : ℝ)) - 2 * ∑ i, charge n (m i) := by
  have hh (i : I) : m i ≤ n := by
    rw [he]
    exact (single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_add_left _ _)
  have hc := sum_le_sum (s := (univ : Finset I)) (fun i _ ↦ charge_gain (hh i))
  rw [← mul_sum, ← sum_mul, sum_sub_distrib, ← mul_sum, ← mul_sum] at hc
  have he' : (n : ℝ) = s + ∑ i, (m i : ℝ) := by exact_mod_cast he
  have hroot := big_root hn
  apply le_of_mul_le_mul_right _ (by linarith : 0 < (n : ℝ)^(1/4 : ℝ))
  have hs := mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg s)
  linarith only [hc, hs, he', rpow_split n]

theorem potential_split (hn : 16^4 ≤ n) (m : I → ℕ) (he : n = s + ∑ i, m i)
    (hi : 2 ≤ Nat.card I)
    (hb : s ≤ t * Nat.card I ∨ (s : ℝ) ≤ ∑ i, charge n (m i)) :
    potential t n ≤ ∑ i, potential t (m i) := by
  have hp := power_gain hn m he
  have he' : (n : ℝ) = s + ∑ i, (m i : ℝ) := by exact_mod_cast he
  have hn' : 2 ≤ (Fintype.card I : ℝ) := by
    rw [Nat.card_eq_fintype_card] at hi
    exact_mod_cast hi
  have ht := mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg t)
  unfold potential
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rcases hb with hh | hh
  · rw [Nat.card_eq_fintype_card] at hh
    have hs : (s : ℝ) ≤ t * (Fintype.card I : ℝ) := by exact_mod_cast hh
    have hc := sum_nonneg (s := (univ : Finset I)) (fun i _ ↦ charge_nonneg n (m i))
    linarith only [hp, he', ht, hs, hc]
  · linarith only [hp, he', ht, hh, Nat.cast_nonneg (α := ℝ) t]

lemma potential_ge (t n : ℕ) : (n : ℝ) ≤ potential t n := by
  unfold potential
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma potential_small {k : ℕ} (h : n ≤ k) :
    potential t n ≤ ((17*k + 4*t : ℕ) : ℝ) := by
  have hn : (n : ℝ) ≤ k := Nat.cast_le.mpr h
  have hh : (n : ℝ)^(3/4 : ℝ) ≤ n := by
    by_cases hz : n = 0
    · simp [hz, Real.zero_rpow (by norm_num : (3:ℝ)/4 ≠ 0)]
    · have h₀ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le h₀ (by norm_num : (3:ℝ)/4 ≤ 1)
  unfold potential
  push_cast
  linarith

end

end Chvatal.Modules
