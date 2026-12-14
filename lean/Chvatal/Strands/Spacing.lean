import Chvatal.Strands.Numbers
import Chvatal.Cells.Conflicts

/-!
# Choosing the number of rotations and the depth of each tree

First choose t. The estimates on logarithms then hold for every
sufficiently large module size, with a threshold independent of the graph.
-/

noncomputable section

namespace Chvatal.Strands

open Filter LocalHall Cells

def slots (t : ℕ) := ⌊(t : ℝ) ^ (0.9 : ℝ)⌋₊

def rounds (t s : ℕ) := ⌈40 * ell t s⌉₊

def depth (t s : ℕ) := ⌊ell t s⌋₊

structure Spacing (t : ℕ) : Prop where
  scale : PivotScale t
  buffer : 4 ≤ (t : ℝ) ^ (0.000999 : ℝ)
  many : 16 ≤ slots t
  room : (t : ℝ) ^ (0.001 : ℝ) * (slots t + 1 : ℝ) < t
  growth : 4 * (t : ℝ) ^ (0.85 : ℝ) ≤ slots t

theorem spacing : ∀ᶠ t : ℕ in atTop, Spacing t := by
  filter_upwards [pivot_scale, eventually_power (show (0 : ℝ) ≤ 16 by norm_num)
    (show (0 : ℝ) < 0.000999 by norm_num)] with t h he
  have ht := h.large
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have hp := zero_lt_one.trans_le ht'
  refine ⟨h, by linarith, Nat.le_floor ?_, ?_, ?_⟩
  · push_cast
    exact he.trans (Real.rpow_le_rpow_of_exponent_le ht' (by norm_num))
  · have h₁ : (slots t + 1 : ℝ) ≤ 2 * (t : ℝ) ^ (0.9 : ℝ) := by
      have hh : (slots t : ℝ) ≤ (t : ℝ) ^ (0.9 : ℝ) := Nat.floor_le (by positivity)
      linarith [Real.one_le_rpow ht' (show (0 : ℝ) ≤ 0.9 by norm_num)]
    have h₂ : 2 < (t : ℝ) ^ (0.099 : ℝ) :=
      (show (2 : ℝ) < 16 by norm_num).trans_le
        (he.trans (Real.rpow_le_rpow_of_exponent_le ht' (by norm_num)))
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_lt ?_
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right h₂ (by positivity)) (by positivity)) ?_
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]
    norm_num
  · have h₁ : 16 ≤ (t : ℝ) ^ (0.05 : ℝ) :=
      he.trans (Real.rpow_le_rpow_of_exponent_le ht' (by norm_num))
    have h₂ := mul_le_mul_of_nonneg_right h₁
      (Real.rpow_nonneg hp.le (0.85 : ℝ))
    rw [← Real.rpow_add hp, show (0.05 : ℝ) + 0.85 = 0.9 by norm_num] at h₂
    have hh : (t : ℝ) ^ (0.9 : ℝ) < slots t + 1 := Nat.lt_floor_add_one _
    linarith [Real.one_le_rpow ht' (show (0 : ℝ) ≤ 0.85 by norm_num)]

variable {t s u M : ℕ}

lemma depth_bound (ht : 1 < t) (hs : 1 ≤ s) (h : 1000 ≤ ell t s) (hu : s^200 ≤ u) :
    1000 ≤ ell t u ∧ depth t s + 1 ≤ 2 * rotationDepth t u := by
  have ht' : 1 < (t : ℝ) := by exact_mod_cast ht
  have hu' : 1 ≤ u := (one_le_pow₀ hs).trans hu
  have hh : ell t s * (200 : ℕ) ≤ ell t u := by
    refine (Real.rpow_le_rpow_left_iff ht').mp ?_
    rw [Real.rpow_mul_natCast (Nat.cast_nonneg _), ell_power ht hu', ell_power ht hs]
    exact_mod_cast hu
  push_cast at hh
  have h₁ : (depth t s : ℝ) ≤ ell t s := Nat.floor_le (by linarith)
  have h₂ : 0.03 * ell t u < (rotationDepth t u : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨by linarith, (Nat.cast_le (α := ℝ)).mp ?_⟩
  push_cast
  linarith

lemma round_size (ht : 1 < t) (hs : 1 ≤ s) (h : 1000 ≤ ell t s) :
    ((t : ℝ) ^ (1.002 : ℝ)) ^ (2 * rounds t s + 2) ≤ (s^120 : ℕ) := by
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht.le
  have hj : (rounds t s : ℝ) < 40 * ell t s + 1 := Nat.ceil_lt_add_one (by linarith)
  rw [Nat.cast_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), ← ell_power ht hs,
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  apply Real.rpow_le_rpow_of_exponent_le ht'
  push_cast
  linarith

lemma round_growth (h : Spacing t) (hs : 1 ≤ s) (he : 1000 ≤ ell t s) :
    4^(rounds t s) * s^8 ≤ (slots t)^(rounds t s) := by
  have ht : 1 < t := h.scale.large
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht.le
  have hh : (s : ℝ)^8 ≤ ((t : ℝ) ^ (0.85 : ℝ)) ^ rounds t s := by
    rw [← ell_power ht hs, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    apply Real.rpow_le_rpow_of_exponent_le ht'
    push_cast
    linarith [show 40 * ell t s ≤ (rounds t s : ℝ) from Nat.le_ceil _]
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h.growth _

lemma depth_growth (ht : 1 < t) (hs : 1 ≤ s) (h : 1000 ≤ ell t s) :
    (s : ℝ) ^ (0.09 : ℝ) ≤ ((pivotCount t)^depth t s : ℕ) := by
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht.le
  have hp : (t : ℝ) ^ (0.1 : ℝ) ≤ pivotCount t := Nat.le_ceil _
  rw [Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hp _)
  rw [← ell_power ht hs, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  apply Real.rpow_le_rpow_of_exponent_le ht'
  linarith [show ell t s < (depth t s : ℝ) + 1 from Nat.lt_floor_add_one _]

lemma Spacing.limits (h : Spacing t) (hs : 2 ≤ s) (he : 1000 ≤ ell t s)
    (hu : s^200 ≤ u) (hM : u ≤ M) (hd : slots t + 1 ≤ s) :
    Limits t u M s (slots t) (rounds t s) (depth t s) := by
  have ht : 1 < t := h.scale.large
  have hs₁ : 1 ≤ s := by omega
  obtain ⟨h₁, h₂⟩ := depth_bound ht hs₁ he hu
  have hs' : s ≤ s^200 := Nat.le_self_pow (by decide) _
  refine ⟨h.scale, hs.trans (hs'.trans hu), h₁, hM, h₂, round_size ht hs₁ he, ?_,
    h.room, h.many, round_growth h hs₁ he, depth_growth ht hs₁ he⟩
  refine (Nat.mul_le_mul_right _ hd).trans ?_
  rw [← pow_succ']
  exact (pow_le_pow_right₀ hs₁ (show 120+1 ≤ 200 by decide)).trans (hu.trans hM)

end Chvatal.Strands
