import Chvatal.LocalHall.Pivots
import Chvatal.Cells.Screen

/-!
# The assignment constants for the spare pivots

Using closed neighborhoods costs one extra vertex in the one-step
bound. We absorb this into the exponent 1.002. The room in the local
Hall estimate also allows one forbidden target per parent.
-/

noncomputable section

namespace Chvatal.LocalHall

open Cells Finset Filter
open scoped Classical

variable {t u M : ℕ}

def pivotCount (t : ℕ) := ⌈(t : ℝ) ^ (0.1 : ℝ)⌉₊
def pivotRadius (t u : ℕ) := ⌊0.9 * ell t u⌋₊
def rotationDepth (t u : ℕ) := ⌊0.03 * ell t u⌋₊

structure PivotScale (t : ℕ) : Prop where
  large : 2 ≤ t
  step : (t : ℝ) ^ (1.001 : ℝ) + 1 ≤ (t : ℝ) ^ (1.002 : ℝ)
  base : 2 ≤ (t : ℝ) ^ (0.86 : ℝ)
  room : 2 * (t : ℝ) ^ (0.001 : ℝ) * (((3 * pivotCount t : ℕ) : ℝ) + 1) *
    (t : ℝ) ^ (0.86 : ℝ) ≤ t - 2 * (t : ℝ) ^ (0.001 : ℝ)

theorem pivot_scale : ∀ᶠ t : ℕ in atTop, PivotScale t := by
  filter_upwards [eventually_ge_atTop 2, eventually_power (show (0 : ℝ) ≤ 16 by norm_num)
    (show (0 : ℝ) < 0.001 by norm_num)] with t ht he
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have hp := zero_lt_one.trans_le ht'
  refine ⟨ht, ?_, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hp.le (1.001 : ℝ))
    rw [← Real.rpow_add hp, show (1.001 : ℝ) + 0.001 = 1.002 by norm_num] at hh
    linarith [Real.one_le_rpow ht' (show (0 : ℝ) ≤ 1.001 by norm_num)]
  · exact (show (2 : ℝ) ≤ 16 by norm_num).trans (he.trans
      (Real.rpow_le_rpow_of_exponent_le ht' (by norm_num)))
  have hc : ((3 * pivotCount t : ℕ) : ℝ) + 1 ≤ 7 * (t : ℝ) ^ (0.1 : ℝ) := by
    unfold pivotCount
    push_cast
    linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hp.le (0.1 : ℝ)),
      Real.one_le_rpow ht' (show (0 : ℝ) ≤ 0.1 by norm_num)]
  have hb : 16 * (t : ℝ) ^ (0.961 : ℝ) ≤ t := by
    refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
    rw [← Real.rpow_add hp]
    exact (Real.rpow_le_rpow_of_exponent_le ht' (show (0.001 : ℝ) + 0.961 ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have hu : 2 * (t : ℝ) ^ (0.001 : ℝ) * (((3 * pivotCount t : ℕ) : ℝ) + 1) *
      (t : ℝ) ^ (0.86 : ℝ) ≤ 14 * (t : ℝ) ^ (0.961 : ℝ) := by
    calc
      _ ≤ 2 * (t : ℝ) ^ (0.001 : ℝ) * (7 * (t : ℝ) ^ (0.1 : ℝ)) *
          (t : ℝ) ^ (0.86 : ℝ) := by gcongr
      _ = 14 * ((t : ℝ) ^ (0.001 : ℝ) * (t : ℝ) ^ (0.1 : ℝ) *
          (t : ℝ) ^ (0.86 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
  linarith [Real.rpow_le_rpow_of_exponent_le ht' (show (0.001 : ℝ) ≤ 0.961 by norm_num)]

theorem pivot_volume (h : PivotScale t) (hu : 1 ≤ u) (hell : 1000 ≤ ell t u) :
    ((t : ℝ) ^ (1.002 : ℝ)) ^ (pivotRadius t u + 2 * rotationDepth t u) ≤ u := by
  have ht : 1 < t := h.large
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht.le
  have hr : (pivotRadius t u : ℝ) ≤ 0.9 * ell t u := Nat.floor_le (by linarith)
  have ha : (rotationDepth t u : ℝ) ≤ 0.03 * ell t u := Nat.floor_le (by linarith)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg t), ← ell_power ht hu]
  apply Real.rpow_le_rpow_of_exponent_le ht'
  push_cast
  linarith

theorem pivot_room (h : PivotScale t) (hu : 1 ≤ u) (hell : 1000 ≤ ell t u) :
    (u : ℝ) ^ (0.55 : ℝ) * ((t : ℝ) ^ (1.002 : ℝ)) ^ (2 * rotationDepth t u) <
      ((t : ℝ) ^ (0.86 : ℝ)) ^ (pivotRadius t u - 1) / 2 := by
  have ht : 1 < t := h.large
  have ht' : 1 < (t : ℝ) := by exact_mod_cast ht
  have hp := zero_lt_one.trans ht'
  have hr : 1 ≤ pivotRadius t u := Nat.le_floor (by push_cast; linarith)
  have hr' : 0.9 * ell t u < (pivotRadius t u : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha : (rotationDepth t u : ℝ) ≤ 0.03 * ell t u := Nat.floor_le (by linarith)
  rw [lt_div_iff₀ (by norm_num)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (show (2 : ℝ) ≤ t by exact_mod_cast h.large) (by positivity)) ?_
  rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
    ← ell_power ht hu, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  conv_lhs => rhs; rw [← Real.rpow_one (t : ℝ)]
  rw [← Real.rpow_add hp]
  apply Real.rpow_lt_rpow_of_exponent_lt ht'
  rw [Nat.cast_sub hr]
  push_cast
  linarith

variable {V E : Type*} [Fintype V] [Fintype E]

theorem pivots (tail head : E → V) (K : Access V) (N Y : Set V) (ban : V → V)
    (ht : PivotScale t) (hu : 2 ≤ u) (hell : 1000 ≤ ell t u) (hM : u ≤ M)
    (hdeg : ∀ x, ((K.step x).card : ℝ) ≤ (t : ℝ) ^ (1.001 : ℝ) + 1)
    (harc : ∀ e, head e ∈ K.step (tail e)) (hsp : Density tail head M ((t : ℝ) ^ (0.001 : ℝ)))
    (hlist : ∀ y ∈ Y, (t : ℝ) ≤ ({e | tail e = y}.ncard : ℝ))
    (hy : Y ⊆ K.near N (2 * rotationDepth t u))
    (hn : ∀ x, ((N ∩ ↑(K.ball x (pivotRadius t u + 2 * rotationDepth t u))).ncard : ℝ) ≤
      (u : ℝ) ^ (0.55 : ℝ)) :
    ∃ a : ↥Y × Fin (3 * pivotCount t) ↪ V,
      ∀ i, a i ≠ ban i.1.val ∧ ∃ e, tail e = i.1.val ∧ head e = a i := by
  have ht' := ht.large
  have hu' : 1 ≤ u := by omega
  have hv := K.volume (by positivity) (fun x => (hdeg x).trans ht.step)
  have hb (x) : (K.ball x (pivotRadius t u)).card ≤ M := by
    have hh := (hv x _).trans (pivot_volume ht hu' hell)
    have hsub := K.ball_mono x (Nat.le_add_right (pivotRadius t u) (2 * rotationDepth t u))
    exact (card_le_card hsub).trans ((Nat.cast_le.mp hh).trans hM)
  refine avoiding tail head K Y ban (hu.trans hM) hb harc hsp hlist (by positivity)
    ht.base ht.room (fun x => ?_)
  exact (near_count K N Y (fun y => hv y _) (by positivity) hy hn x).trans_lt
    (pivot_room ht hu' hell)

end Chvatal.LocalHall
