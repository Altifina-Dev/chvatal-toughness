import Chvatal.Rotations.Energy

/-! # Counting pairs of visits to neighboring intervals -/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {P : Type*} [Fintype P] [DecidableEq P]
    {J : Finset (P × P)} {x y : P → ℝ} {a b : ℝ}

noncomputable def pairs (J : Finset (P × P)) (x y : P → ℝ) :=
  ∑ e ∈ J, x e.1 * y e.2

structure Neighbors (J : Finset (P × P)) : Prop where
  left : Bound J Prod.fst 3
  right : Bound J Prod.snd 3

lemma pairs_bound (h : Neighbors J) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : energy x ≤ a^2) (hy : energy y ≤ b^2) :
    pairs J x y ≤ 3*a*b := by
  have he : pairs J x y ^ 2 ≤
      (∑ e ∈ J, (x e.1)^2) * (∑ e ∈ J, (y e.2)^2) :=
    sum_mul_sq_le_sq_mul_sq J (fun e ↦ x e.1) (fun e ↦ y e.2)
  have hl := (h.left.pull x).trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have hr := (h.right.pull y).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  have hh := he.trans (mul_le_mul hl hr (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  exact hh.trans_eq (by push_cast; ring)

noncomputable def lastVisit (p : P) (a : ℝ) (q : P) := if p = q then a else 0

lemma energy_last (p : P) (a : ℝ) : energy (lastVisit p a) = a^2 := by
  simp [energy,lastVisit,ite_pow]

lemma total_close (h : Neighbors J) (ha : 0 < a) (hb : 0 < b)
    (hx : energy x ≤ (a/100)^2) (hy : energy y ≤ (b/100)^2) (p q : P) :
    pairs J x y + pairs J x (lastVisit q b) + pairs J (lastVisit p a) y < a*b := by
  have h₁ := pairs_bound h (by positivity) (by positivity) hx hy
  have h₂ := pairs_bound h (by positivity) hb.le hx (energy_last q b).le
  have h₃ := pairs_bound h ha.le (by positivity) (energy_last p a).le hy
  linarith only [h₁,h₂,h₃,mul_pos ha hb]

omit [Fintype P] [DecidableEq P] in
lemma pairs_sum {I K : Type*} (S : Finset I) (T : Finset K)
    (x : I → P → ℝ) (y : K → P → ℝ) :
    ∑ i ∈ S, ∑ j ∈ T, pairs J (x i) (y j) =
      pairs J (fun p ↦ ∑ i ∈ S, x i p) (fun p ↦ ∑ j ∈ T, y j p) := by
  unfold pairs
  simp only [sum_mul,mul_sum]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

omit [Fintype P] [DecidableEq P] in
lemma pairs_hit (hx : ∀ p, 0 ≤ x p) (hy : ∀ p, 0 ≤ y p)
    {p q : P} (he : (p,q) ∈ J) : x p * y q ≤ pairs J x y :=
  single_le_sum (f := fun e ↦ x e.1*y e.2) (fun _ _ ↦ mul_nonneg (hx _) (hy _)) he

omit [Fintype P] [DecidableEq P] in
lemma pairs_nonneg (hx : ∀ p, 0 ≤ x p) (hy : ∀ p, 0 ≤ y p) :
    0 ≤ pairs J x y :=
  sum_nonneg fun _ _ ↦ mul_nonneg (hx _) (hy _)

end Chvatal.Rotations
