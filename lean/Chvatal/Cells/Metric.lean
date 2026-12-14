import Chvatal.Thinning.Neighbors
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Balls of the access multigraph on the ambient vertices

A closed one-step neighborhood remembers all possible moves, including
staying put. Iteration gives closed balls. Both distance symmetry and the
cover by smaller balls hold in disconnected multigraphs as well.
-/

noncomputable section

namespace Chvatal.Cells

open Finset SimpleGraph
open scoped Classical

structure Access (V : Type*) where
  step : V → Finset V
  refl : ∀ x, x ∈ step x
  symm : ∀ x y, y ∈ step x → x ∈ step y

namespace Access

variable {V J I : Type*}

def ofArcs [Fintype J] (tail head : J → V) : Access V where
  step x := insert x ((univ.filter fun j => tail j = x ∨ head j = x).image
    fun j => if tail j = x then head j else tail j)
  refl _ := mem_insert_self _ _
  symm x y h := by
    rcases mem_insert.mp h with rfl | h
    · exact mem_insert_self _ _
    obtain ⟨j, hj, hj'⟩ := mem_image.mp h
    obtain ⟨_, hh⟩ := mem_filter.mp hj
    by_cases hxy : x = y
    · exact mem_insert.mpr (Or.inl hxy)
    refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨j, ?_⟩))
    split at hj'
    · rename_i h
      exact ⟨mem_filter.mpr ⟨mem_univ _, Or.inr hj'⟩, by simp [h, hxy]⟩
    · rename_i h
      exact ⟨mem_filter.mpr ⟨mem_univ _, Or.inl hj'⟩, by simp [hj', hh.resolve_left h]⟩

theorem ofArcs_degree [Fintype J] (tail head : J → V) {b : ℝ}
    (h : ∀ v, ((univ.filter fun j => tail j = v ∨ head j = v).card : ℝ) ≤ b - 1) (v) :
    (((ofArcs tail head).step v).card : ℝ) ≤ b := by
  refine (Nat.cast_le.mpr ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact (le_sub_iff_add_le.mp (h v))

variable (M : Access V)

def ball (x : V) : ℕ → Finset V
  | 0 => {x}
  | n + 1 => (ball x n).biUnion M.step

theorem step_ball {x y : V} {n : ℕ} :
    y ∈ M.ball x (n + 1) ↔ ∃ z ∈ M.ball x n, y ∈ M.step z := by rw [ball, mem_biUnion]

theorem center (x : V) (n : ℕ) : x ∈ M.ball x n := by
  induction n with
  | zero => simp [ball]
  | succ n ih => exact M.step_ball.mpr ⟨_, ih, M.refl x⟩

theorem add (x : V) (m n : ℕ) :
    M.ball x (m + n) = (M.ball x m).biUnion fun y => M.ball y n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [Nat.add_succ, ball, ih, biUnion_biUnion]
    rfl

theorem triangle {x y z : V} {m n : ℕ} (hy : y ∈ M.ball x m) (hz : z ∈ M.ball y n) :
    z ∈ M.ball x (m + n) := by
  rw [M.add]
  exact mem_biUnion.mpr ⟨y, hy, hz⟩

theorem symmetric {x y : V} {n : ℕ} (h : y ∈ M.ball x n) : x ∈ M.ball y n := by
  induction n generalizing y with
  | zero => simpa [ball, eq_comm] using h
  | succ n ih =>
    obtain ⟨z, hz, hz'⟩ := M.step_ball.mp h
    have hh : z ∈ M.ball y 1 := M.step_ball.mpr ⟨_, M.center _ _, M.symm _ _ hz'⟩
    rw [add_comm]
    exact M.triangle hh (ih hz)

theorem volume {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, ((M.step x).card : ℝ) ≤ b)
    (x : V) (n : ℕ) : ((M.ball x n).card : ℝ) ≤ b ^ n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball, pow_succ]
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ _ (fun y _ => h y)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ih hb

end Access

end Chvatal.Cells
