import Chvatal.Cells.Metric

/-!
# Radii of the ambient balls used to choose the projected tree

The full radius is the integer part of 19.996 log base g of s. The
small radius is the integer part of 0.3 times this logarithm.
-/

noncomputable section

namespace Chvatal.Cells

open Finset
open scoped Classical

variable {V : Type*} {g s : ℕ}

def ell (g s : ℕ) := Real.log s / Real.log g

def full (g s : ℕ) : ℕ := ⌊19.996 * ell g s⌋₊

def small (g s : ℕ) : ℕ := ⌊0.3 * ell g s⌋₊

theorem ell_power (hg : 1 < g) (hs : 1 ≤ s) :
    (g : ℝ) ^ ell g s = (s : ℝ) := by
  have hg' : 1 < (g : ℝ) := by exact_mod_cast hg
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  rw [ell, Real.rpow_def_of_pos (zero_lt_one.trans hg'), mul_div_cancel₀ _ (Real.log_pos hg').ne',
    Real.exp_log hs']

theorem ell_large (hg : 1 < g) (hs : 1 ≤ s) (h : (g : ℝ) ^ (1000 : ℝ) ≤ s) : 1000 ≤ ell g s := by
  have hg' : 1 < (g : ℝ) := by exact_mod_cast hg
  apply (Real.rpow_le_rpow_left_iff hg').mp
  rw [ell_power hg hs]
  exact h

namespace Access

variable (M : Access V)

/-- The three bounds are respectively the ambient balls, the double
small balls and the possible centers of the small balls in the cover. -/
theorem radii (hg : 1 < g) (hs : 1 ≤ s) (hell : 1000 ≤ ell g s)
    (hdeg : ∀ x, ((M.step x).card : ℝ) ≤ (g : ℝ) ^ (1.000001 : ℝ)) :
    small g s ≤ full g s ∧
    (∀ x, ((M.ball x (full g s)).card : ℝ) ≤ (s : ℝ) ^ (20 : ℝ)) ∧
    (∀ x, ((M.ball x (small g s + small g s)).card : ℝ) ≤ (s : ℝ) ^ (0.601 : ℝ)) ∧
    (∀ x, ((M.ball x (full g s - small g s)).card : ℝ) ≤ (s : ℝ) ^ (19.7 : ℝ)) := by
  have hg' : 1 ≤ (g : ℝ) := by exact_mod_cast hg.le
  have he : 0 ≤ ell g s := by linarith
  have hb {n : ℕ} {u : ℝ} (hn : 1.000001 * (n : ℝ) ≤ ell g s * u) (x : V) :
      ((M.ball x n).card : ℝ) ≤ (s : ℝ) ^ u := by
    refine (M.volume (by positivity) hdeg x n).trans ?_
    rw [← Real.rpow_mul_natCast (by positivity), ← ell_power hg hs, ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hg' hn
  have hs₁ : (small g s : ℝ) ≤ 0.3 * ell g s := Nat.floor_le (by positivity)
  have hs₂ : 0.3 * ell g s < (small g s : ℝ) + 1 := Nat.lt_floor_add_one _
  have hf₁ : (full g s : ℝ) ≤ 19.996 * ell g s := Nat.floor_le (by positivity)
  have hf₂ : 19.996 * ell g s < (full g s : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsf : small g s ≤ full g s := (Nat.cast_le (α := ℝ)).mp (by linarith)
  refine ⟨hsf, hb (by linarith), hb ?_, hb ?_⟩
  · rw [Nat.cast_add]
    linarith
  · rw [Nat.cast_sub hsf]
    linarith

theorem incidence [Fintype V] {n : ℕ} {t : ℝ}
    (h : ∀ x, ((M.ball x n).card : ℝ) ≤ t) (v : V) :
    ((univ.filter fun x => v ∈ M.ball x n).card : ℝ) ≤ t := by
  exact (Nat.cast_le.mpr (card_le_card (fun _ hx => M.symmetric (mem_filter.mp hx).2))).trans
    (h v)

end Access

end Chvatal.Cells
