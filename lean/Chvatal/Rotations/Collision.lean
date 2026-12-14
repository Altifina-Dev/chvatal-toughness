import Chvatal.Rotations.Pair
import Chvatal.Basic

/-!
# Independence from few earlier visits

The counts in the proof are unnormalized. Summing over the Cartesian
product of the two witness sets avoids a separate probability space.
-/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {P I K : Type*} [DecidableEq P]
    {J : Finset (P × P)} {x y : P → ℝ} {a b : ℝ} {p q : P}

def Meet (J : Finset (P × P)) (x y : P → ℝ) (p q : P) (a b : ℝ) : Prop :=
  (∃ i j, (i,j) ∈ J ∧ a ≤ x i ∧ b ≤ y j) ∨
  (∃ i, (i,q) ∈ J ∧ a ≤ x i) ∨ (∃ j, (p,j) ∈ J ∧ b ≤ y j)

lemma Meet.cost (h : Meet J x y p q a b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    a*b ≤ pairs J x y + pairs J x (lastVisit q b) + pairs J (lastVisit p a) y := by
  have hp (i : P) : 0 ≤ lastVisit p a i := by unfold lastVisit; split <;> simp [ha]
  have hq (j : P) : 0 ≤ lastVisit q b j := by unfold lastVisit; split <;> simp [hb]
  have h₁ := pairs_nonneg (J := J) hx hy
  have h₂ := pairs_nonneg (J := J) hx hq
  have h₃ := pairs_nonneg (J := J) hp hy
  rcases h with ⟨i,j,he,hi,hj⟩|⟨i,he,hi⟩|⟨j,he,hj⟩
  · have := (mul_le_mul hi hj hb (hx i)).trans (pairs_hit hx hy he)
    linarith
  · have hh := pairs_hit hx hq he
    rw [show lastVisit q b q = b by simp [lastVisit]] at hh
    linarith [mul_le_mul_of_nonneg_right hi hb]
  · have hh := pairs_hit hp hy he
    rw [show lastVisit p a p = a by simp [lastVisit]] at hh
    linarith [mul_le_mul_of_nonneg_left hj ha]

lemma sum_last (S : Finset I) (w : I → ℝ) (p : P) :
    (fun q ↦ ∑ i ∈ S, lastVisit p (w i) q) = lastVisit p (∑ i ∈ S, w i) := by
  funext q
  by_cases h : p = q <;> simp [lastVisit,h]

variable [Fintype P]

theorem separated_pair (h : Neighbors J)
    {S : Finset I} {T : Finset K} {u : I → ℝ} {v : K → ℝ}
    {X : I → P → ℝ} {Y : K → P → ℝ}
    (hu : ∀ i ∈ S, 0 ≤ u i) (hv : ∀ j ∈ T, 0 ≤ v j)
    (hx : ∀ i ∈ S, ∀ p, 0 ≤ X i p) (hy : ∀ j ∈ T, ∀ p, 0 ≤ Y j p)
    (ha : 0 < ∑ i ∈ S, u i) (hb : 0 < ∑ j ∈ T, v j)
    (hX : energy (fun p ↦ ∑ i ∈ S, X i p) ≤ ((∑ i ∈ S, u i)/100)^2)
    (hY : energy (fun p ↦ ∑ j ∈ T, Y j p) ≤ ((∑ j ∈ T, v j)/100)^2)
    (p q : P) :
    ∃ i ∈ S, ∃ j ∈ T, ¬ Meet J (X i) (Y j) p q (u i) (v j) := by
  by_contra! hmeet
  have hh : (∑ i ∈ S, u i)*(∑ j ∈ T, v j) ≤
      ∑ i ∈ S, ∑ j ∈ T, (pairs J (X i) (Y j) + pairs J (X i) (lastVisit q (v j)) +
        pairs J (lastVisit p (u i)) (Y j)) := by
    rw [sum_mul]
    refine sum_le_sum fun i hi ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun j hj ↦ (hmeet i hi j hj).cost (hu i hi) (hv j hj) (hx i hi) (hy j hj)
  simp only [sum_add_distrib] at hh
  rw [pairs_sum S T X Y, pairs_sum S T X (fun j ↦ lastVisit q (v j)),
    pairs_sum S T (fun i ↦ lastVisit p (u i)) Y,sum_last,sum_last] at hh
  exact (total_close h ha hb hX hY p q).not_ge hh

end Chvatal.Rotations
