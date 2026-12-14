import Chvatal.Cells.Screen

/-!
# Number of conflicts in a module

The constants d, K and t are fixed first. The dependence on m from the
number of rotations, the size of a strand, the list incidence and the
multiplicity of contacts can then be absorbed in m to the power 0.0001.
-/

noncomputable section

namespace Chvatal.Cells

open Filter

def moduleScale (m : ℕ) := ⌊(m : ℝ) ^ (0.0000000001 : ℝ)⌋₊

def touches (t s : ℕ) := 4 * ⌈40 * ell t s⌉₊ + 2

def strandOrder (m : ℕ) := 2 * ⌈(m : ℝ) ^ (0.00001 : ℝ)⌉₊ + 1

def multiplicity (t : ℕ) := ⌊(t : ℝ) ^ (1.001 : ℝ)⌋₊

def conflicts (d K t s m : ℕ) :=
  (2 * touches t s * (strandOrder m * s ^ 120) + 2 * (10 * D₀ d * s * (K * s ^ 120))) *
    multiplicity t

theorem moduleScale_top : Tendsto moduleScale atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro n
  exact (eventually_power (Nat.cast_nonneg n)
    (show (0 : ℝ) < 0.0000000001 by norm_num)).mono (fun _ h => Nat.le_floor h)

variable {m t s d K : ℕ}

theorem touches_small (ht : 1 < t) : ∀ᶠ s : ℕ in atTop, touches t s ≤ s ^ 2 := by
  have hp := Real.log_pos (show 1 < (t : ℝ) by exact_mod_cast ht)
  filter_upwards [eventually_ge_atTop 1, Cuts.eventually_cast (160 / Real.log t + 6)]
    with s hs hh
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs₀ := zero_lt_one.trans_le hs'
  have hu : 0 ≤ 40 * ell t s :=
    mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg hs') hp.le)
  have hc := Nat.ceil_lt_add_one hu
  have hlog : ell t s ≤ (s : ℝ) / Real.log t :=
    div_le_div_of_nonneg_right ((Real.log_le_sub_one_of_pos hs₀).trans (by linarith)) hp.le
  have he : (touches t s : ℝ) ≤ (160 / Real.log t + 6) * s := by
    unfold touches
    push_cast
    rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
    linarith
  have h := he.trans (mul_le_mul_of_nonneg_right hh hs₀.le)
  rw [← sq] at h
  exact_mod_cast h

private theorem conflicts_nat (hd : 10 * D₀ d * K ≤ s) (ht : multiplicity t ≤ s)
    (ha : touches t s ≤ s ^ 2) :
    conflicts d K t s m ≤ 4 * strandOrder m * s ^ 123 := by
  have hl : 1 ≤ strandOrder m := Nat.succ_pos _
  have hx : 10 * D₀ d * s * (K * s ^ 120) ≤ s ^ 2 * (strandOrder m * s ^ 120) := by
    calc
      _ = 10 * D₀ d * K * s * s ^ 120 := by ring
      _ ≤ s * s * s ^ 120 := by gcongr
      _ = s ^ 2 * (1 * s ^ 120) := by ring
      _ ≤ _ := by gcongr
  unfold conflicts
  refine (Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 2 ha)) (Nat.mul_le_mul_left 2 hx)) ht).trans_eq ?_
  ring

private theorem conflicts_real (hm : 1 ≤ m) (hh : 20 ≤ (m : ℝ) ^ (0.00001 : ℝ)) :
    ((4 * strandOrder m * moduleScale m ^ 123 : ℕ) : ℝ) ≤ (m : ℝ) ^ (0.0001 : ℝ) := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hp := zero_lt_one.trans_le hm'
  have hs : (moduleScale m : ℝ) ≤ (m : ℝ) ^ (0.0000000001 : ℝ) := Nat.floor_le (by positivity)
  have hl : (strandOrder m : ℝ) ≤ 5 * (m : ℝ) ^ (0.00001 : ℝ) := by
    unfold strandOrder
    push_cast
    linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hp.le (0.00001 : ℝ))]
  push_cast
  calc
    _ ≤ 4 * (5 * (m : ℝ) ^ (0.00001 : ℝ)) * ((m : ℝ) ^ (0.0000000001 : ℝ)) ^ 123 := by
      gcongr
    _ = 20 * (m : ℝ) ^ (0.00001 : ℝ) * ((m : ℝ) ^ (0.0000000001 : ℝ)) ^ 123 := by ring
    _ ≤ (m : ℝ) ^ (0.00001 : ℝ) * (m : ℝ) ^ (0.00001 : ℝ) *
        ((m : ℝ) ^ (0.0000000001 : ℝ)) ^ 123 := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hm' (by norm_num)

theorem conflicts_bound (d K : ℕ) (ht : 1 < t) :
    ∀ᶠ m : ℕ in atTop, (conflicts d K t (moduleScale m) m : ℝ) ≤ (m : ℝ) ^ (0.0001 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_power (show (0 : ℝ) ≤ 20 by norm_num) (show (0 : ℝ) < 0.00001 by norm_num),
    moduleScale_top.eventually (eventually_ge_atTop (10 * D₀ d * K)),
    moduleScale_top.eventually (eventually_ge_atTop (multiplicity t)),
    moduleScale_top.eventually (touches_small ht)] with m hm hh hd ht' ha
  exact (Nat.cast_le.mpr (conflicts_nat hd ht' ha)).trans (conflicts_real hm hh)

end Chvatal.Cells
