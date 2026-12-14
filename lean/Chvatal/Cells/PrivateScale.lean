import Chvatal.Cells.Radii

/-!
# Depth and branching estimates for the private trees

Use the full ball bound on the roots and allow expansion by the volume
of a ball whose radius is the depth of a tree. The resulting bound is
compared directly to the cutoff in the local Hall lemma.
-/

noncomputable section

namespace Chvatal.Cells.Private

open scoped Classical

variable {g s : ℕ}

def arity (g : ℕ) := ⌈(g : ℝ) ^ (0.00002 : ℝ)⌉₊
def depth (g s : ℕ) := ⌊0.001 * ell g s⌋₊
def radius (g s : ℕ) := ⌊19.995 * ell g s⌋₊
def base (g : ℕ) := (g : ℝ) ^ (0.99991 : ℝ)

theorem fit (h : 2000 ≤ ell g s) : radius g s + depth g s ≤ full g s := by
  refine Nat.le_floor ?_
  rw [Nat.cast_add]
  have hr := Nat.floor_le (show 0 ≤ 19.995 * ell g s by linarith)
  have ha := Nat.floor_le (show 0 ≤ 0.001 * ell g s by linarith)
  unfold radius depth
  linarith

theorem leaf_goal (hg : 1 < g) (hs : 1 ≤ s) (h : 2000 ≤ ell g s) :
    (s : ℝ) ^ (0.00000001 : ℝ) ≤ ((arity g ^ depth g s : ℕ) : ℝ) := by
  have hg' : 1 ≤ (g : ℝ) := by exact_mod_cast hg.le
  rw [Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg g) (0.00002 : ℝ))
    (Nat.le_ceil _) (depth g s))
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg g), ← ell_power hg hs,
    ← Real.rpow_mul (Nat.cast_nonneg g)]
  apply Real.rpow_le_rpow_of_exponent_le hg'
  unfold depth
  linarith [Nat.lt_floor_add_one (0.001 * ell g s)]

theorem growth (hg : 1 < g) (h : 6 ≤ (g : ℝ) ^ (0.00001 : ℝ)) :
    2 ≤ base g ∧ 2 * (g : ℝ) ^ (0.00001 : ℝ) * ((arity g : ℝ) + 1) * base g ≤ g := by
  have hg' : 1 ≤ (g : ℝ) := by exact_mod_cast hg.le
  have hp := zero_lt_one.trans_le hg'
  refine ⟨le_trans (by linarith : 2 ≤ (g : ℝ) ^ (0.00001 : ℝ))
    (Real.rpow_le_rpow_of_exponent_le hg' (by norm_num : (0.00001 : ℝ) ≤ 0.99991)), ?_⟩
  have ha : (arity g : ℝ) + 1 ≤ 3 * (g : ℝ) ^ (0.00002 : ℝ) := by
    unfold arity
    linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hp.le (0.00002 : ℝ)),
      Real.one_le_rpow hg' (show (0 : ℝ) ≤ 0.00002 by norm_num)]
  unfold base
  calc
    _ ≤ 2 * (g : ℝ) ^ (0.00001 : ℝ) * (3 * (g : ℝ) ^ (0.00002 : ℝ)) *
        (g : ℝ) ^ (0.99991 : ℝ) := by gcongr
    _ = 6 * ((g : ℝ) ^ (0.00001 : ℝ) * (g : ℝ) ^ (0.00002 : ℝ) *
        (g : ℝ) ^ (0.99991 : ℝ)) := by ring
    _ ≤ (g : ℝ) ^ (0.00001 : ℝ) * ((g : ℝ) ^ (0.00001 : ℝ) *
        (g : ℝ) ^ (0.00002 : ℝ) * (g : ℝ) ^ (0.99991 : ℝ)) := by gcongr
    _ ≤ g := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
      exact (Real.rpow_le_rpow_of_exponent_le hg' (by norm_num : (0.00001 : ℝ) +
        (0.00001 + 0.00002 + 0.99991) ≤ 1)).trans_eq (Real.rpow_one _)

theorem close_count (hg : 4 ≤ g) (hs : 1 ≤ s) (h : 2000 ≤ ell g s) :
    2 * (s : ℝ) ^ (19.98 : ℝ) * ((g : ℝ) ^ (1.000001 : ℝ)) ^ depth g s <
      base g ^ (radius g s - 1) / 2 := by
  have hg' : 4 ≤ (g : ℝ) := by exact_mod_cast hg
  have hp : 0 < (g : ℝ) := by linarith
  have hr : 1 ≤ radius g s := Nat.le_floor (by push_cast; linarith)
  have hr' : 19.995 * ell g s < (radius g s : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha : (depth g s : ℝ) ≤ 0.001 * ell g s := Nat.floor_le (by linarith)
  unfold base
  rw [lt_div_iff₀ (by norm_num)]
  have he : (g : ℝ) * ((s : ℝ) ^ (19.98 : ℝ) * ((g : ℝ) ^ (1.000001 : ℝ)) ^ depth g s) <
      ((g : ℝ) ^ (0.99991 : ℝ)) ^ (radius g s - 1) := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
      ← ell_power (show 1 < g by omega) hs, ← Real.rpow_mul hp.le,
      ← Real.rpow_add hp]
    conv_lhs => lhs; rw [← Real.rpow_one (g : ℝ)]
    rw [← Real.rpow_add hp]
    refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    rw [Nat.cast_sub hr, Nat.cast_one]
    linarith
  refine lt_of_le_of_lt ?_ he
  linarith only [mul_le_mul_of_nonneg_right hg' (show 0 ≤ (s : ℝ) ^ (19.98 : ℝ) *
    ((g : ℝ) ^ (1.000001 : ℝ)) ^ depth g s by positivity)]

end Chvatal.Cells.Private
