import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Discarding intersecting groups after the last merge

A group pays for all smaller or equal groups it meets. We can count a
discarded group several times. A telescoping bound on each payment gives
the loss in Lemma 3.1.
-/

namespace Chvatal.Groups

open Finset

/-- A finite form of the inverse-square estimate used in both parts
of the lemma. We only need a non-strict bound. -/
theorem sum_inverse_square (n : ℕ) :
    ∑ i ∈ range n, (1 : ℝ) / ((i : ℝ) + 1)^2 ≤ 2 := by
  suffices ∑ i ∈ range n, (1 : ℝ) / ((i : ℝ) + 1)^2 ≤
      2 - 2 / ((n : ℝ) + 1) from this.trans (sub_le_self _ (by positivity))
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h : (1 : ℝ) / ((n : ℝ) + 1)^2 ≤
        2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 1 + 1) := by
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith

variable {I : Type*} {w : I → ℕ} {S : Finset I} {J a : ℕ}

private lemma local_bill (hpos : ∀ i ∈ S, 0 < w i) (hmax : ∀ i ∈ S, w i ≤ a)
    (h : ∀ b : ℕ, 0 < b → b ≤ a → #{i ∈ S | w i = b} * J * b ^ 3 ≤ a) :
    J * ∑ i ∈ S, w i ≤ 2 * a := by
  classical
  have hf : ∀ i ∈ S, w i - 1 ∈ range a :=
    fun i hi ↦ mem_range.mpr (by have := hpos i hi; have := hmax i hi; omega)
  rw [← sum_fiberwise_of_maps_to hf w, mul_sum]
  have hstep (i : ℕ) (hi : i ∈ range a) :
      ((J * ∑ j ∈ S with w j - 1 = i, w j : ℕ) : ℝ) ≤
        a * ((1 : ℝ) / ((i : ℝ) + 1)^2) := by
    have he : {j ∈ S | w j - 1 = i} = {j ∈ S | w j = i + 1} := by
      apply filter_congr
      intro j hj
      have := hpos j hj
      omega
    rw [he, sum_congr rfl (g := fun _ ↦ i + 1) (fun j hj ↦ (mem_filter.mp hj).2),
      sum_const, smul_eq_mul]
    have hh := h (i + 1) (by omega) (mem_range.mp hi)
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    push_cast
    have hr : (#{j ∈ S | w j = i + 1} : ℝ) * J * ((i : ℝ) + 1)^3 ≤ a := by
      exact_mod_cast hh
    linarith only [hr]
  have ht := sum_le_sum hstep
  rw [← mul_sum] at ht
  have hr := ht.trans (mul_le_mul_of_nonneg_left (sum_inverse_square a) (Nat.cast_nonneg _))
  rw [mul_comm (a : ℝ)] at hr
  exact_mod_cast hr

lemma weight_biUnion_le {K : Type*} [DecidableEq K] (S : Finset I) (L : I → Finset K)
    (w : K → ℕ) :
    ∑ j ∈ S.biUnion L, w j ≤ ∑ i ∈ S, ∑ j ∈ L i, w j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have := sum_union_inter (s₁ := L i) (s₂ := S.biUnion L) (f := w)
    omega

/-- The termination condition for center i and satellites of size b.
If a suitable merge were possible, the left hand side would be at least
the weight of the center. -/
def Stopped (S : Finset I) (w : I → ℕ) (R : I → I → Prop) (J : ℕ) : Prop := by
  classical
  exact ∀ i ∈ S, ∀ b : ℕ, 0 < b → b ≤ w i →
    #{j ∈ S | R i j ∧ w j = b} * J * b ^ 3 < w i

/-- After pruning, the loss multiplied by J is at most twice the total
parameter. R excludes self-intersections. -/
theorem prune (R : I → I → Prop) (hs : ∀ i j, R i j → R j i)
    (hpos : ∀ i ∈ S, 0 < w i) (h : Stopped S w R J) :
    ∃ T : Finset I, T ⊆ S ∧ (∀ i ∈ T, ∀ j ∈ T, ¬ R i j) ∧
      J * ∑ i ∈ S, w i ≤ J * ∑ i ∈ T, w i + 2 * ∑ i ∈ S, w i := by
  classical
  let L (i : I) := {j ∈ S | R i j ∧ w j ≤ w i}
  let D := S.biUnion L
  have hd : D ⊆ S := by
    intro j hj
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp hi).1
  have hL (i : I) (hi : i ∈ S) : J * ∑ j ∈ L i, w j ≤ 2 * w i := by
    apply local_bill (fun j hj ↦ hpos j (mem_filter.mp hj).1)
      (fun j hj ↦ (mem_filter.mp hj).2.2)
    intro b hb hbi
    have e : {j ∈ L i | w j = b} = {j ∈ S | R i j ∧ w j = b} := by
      ext j
      simp only [L, mem_filter]
      grind
    rw [e]
    exact (h i hi b hb hbi).le
  have hw : ∑ j ∈ D, w j ≤ ∑ i ∈ S, ∑ j ∈ L i, w j :=
    weight_biUnion_le S L w
  have hb := sum_le_sum hL
  rw [← mul_sum, ← mul_sum] at hb
  have hh := (Nat.mul_le_mul_left J hw).trans hb
  refine ⟨S \ D, sdiff_subset, ?_, ?_⟩
  · intro i hi j hj hij
    obtain ⟨hi, hni⟩ := mem_sdiff.mp hi
    obtain ⟨hj, hnj⟩ := mem_sdiff.mp hj
    rcases le_total (w j) (w i) with hji | hij'
    · exact hnj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,hij,hji⟩⟩)
    · exact hni (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,hs i j hij,hij'⟩⟩)
  · have he := sum_sdiff hd (f := w)
    have hmul := congrArg (J * ·) he
    rw [mul_add] at hmul
    omega

end Chvatal.Groups
