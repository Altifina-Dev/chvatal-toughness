import Chvatal.LocalLemma.Incidence

/-!
# Exponential tails for sums of independent bounded terms

Each summand is a nonnegative function of one coordinate. The tilted
expectation factors exactly, and the chord bound for the exponential
controls each factor by the corresponding mean. Both signs of the tilt
are allowed.
-/

noncomputable section

namespace Chvatal.LocalLemma.ProductLaw

variable {J : Type*} [Fintype J] [DecidableEq J] {Y : J → Type*}
    [∀ j, Fintype (Y j)] (D : ProductLaw Y)

def mean (f : ∀ j, Y j → ℝ) : ℝ := ∑ j, ∑ y, D.mass j y * f j y

private theorem chord (t : ℝ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    Real.exp (t * y) ≤ 1 + (Real.exp t - 1) * y := by
  let u := t * y
  have tangent (x : ℝ) : Real.exp u * (x - u + 1) ≤ Real.exp x := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add, show u + (x - u) = x by ring]
  have h₀ := mul_le_mul_of_nonneg_left (tangent 0) (sub_nonneg.mpr hy')
  have h₁ := mul_le_mul_of_nonneg_left (tangent t) hy
  rw [Real.exp_zero] at h₀
  unfold u at h₀ h₁
  nlinarith only [h₀, h₁]

omit [DecidableEq J] [Fintype J] in
private theorem coordinate_bound (f : ∀ j, Y j → ℝ)
    (hf : ∀ j y, 0 ≤ f j y) (hf' : ∀ j y, f j y ≤ 1) (t : ℝ) (j : J) :
    ∑ y, D.mass j y * Real.exp (t * f j y) ≤
      Real.exp ((Real.exp t - 1) * ∑ y, D.mass j y * f j y) := by
  calc
    _ ≤ ∑ y, (D.mass j y + (Real.exp t - 1) * (D.mass j y * f j y)) := by
      refine Finset.sum_le_sum ?_
      intro y _
      refine (mul_le_mul_of_nonneg_left (chord t (hf j y) (hf' j y))
        (D.nonneg j y)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, D.total, ← Finset.mul_sum, add_comm]
      exact Real.add_one_le_exp _

/-- The moment-generating function for independent terms in [0,1]. -/
theorem exp_sum_le (f : ∀ j, Y j → ℝ)
    (hf : ∀ j y, 0 ≤ f j y) (hf' : ∀ j y, f j y ≤ 1) (t : ℝ) :
    ∑ u, D.weight u * Real.exp (t * ∑ j, f j (u j)) ≤
      Real.exp ((Real.exp t - 1) * D.mean f) := by
  let g (j : J) (y : Y j) := D.mass j y * Real.exp (t * f j y)
  calc
    _ = ∑ u : ∀ j, Y j, ∏ j, g j (u j) := by
      refine Finset.sum_congr rfl ?_
      intro u _
      rw [weight, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    _ ≤ _ := by
      rw [← Fintype.prod_sum, mean, Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (D.nonneg j y) (Real.exp_pos _).le) fun j _ =>
          D.coordinate_bound f hf hf' t j

/-- A common exponential estimate for either tail. -/
theorem tilted_bound (f : ∀ j, Y j → ℝ)
    (hf : ∀ j y, 0 ≤ f j y) (hf' : ∀ j y, f j y ≤ 1)
    (t b : ℝ) (A : Set (∀ j, Y j))
    (ha : ∀ u ∈ A, b ≤ t * ∑ j, f j (u j)) :
    D.law.prob A ≤ Real.exp ((Real.exp t - 1) * D.mean f - b) := by
  classical
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos b)]
  change (∑ u, if u ∈ A then D.weight u else 0) * Real.exp b ≤ _
  rw [Finset.sum_mul]
  refine le_trans ?_ (D.exp_sum_le f hf hf' t)
  refine Finset.sum_le_sum ?_
  intro u _
  split
  next hu =>
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ha u hu)) (D.weight_nonneg u)
  next =>
    rw [zero_mul]
    exact mul_nonneg (D.weight_nonneg _) (Real.exp_pos _).le

/-- Weighted upper tail, including the choices of marks in Section 8
and the added incidences in Section 6. -/
theorem weighted_upper (f : ∀ j, Y j → ℝ) {m : ℝ} (hm : 0 < m)
    (hf : ∀ j y, 0 ≤ f j y) (hf' : ∀ j y, f j y ≤ m) (b : ℝ) :
    D.law.prob {u | b ≤ ∑ j, f j (u j)} ≤
      Real.exp (((Real.exp 1 - 1) * D.mean f - b) / m) := by
  let g := fun j y => f j y * m⁻¹
  have hn (j y) : 0 ≤ g j y := mul_nonneg (hf _ _) (inv_nonneg.mpr hm.le)
  have hl (j y) : g j y ≤ 1 := by
    unfold g
    rw [← div_eq_mul_inv, div_le_iff₀ hm, one_mul]
    exact hf' j y
  have he : D.mean g = D.mean f * m⁻¹ := by
    simp only [mean, g, ← mul_assoc, ← Finset.sum_mul]
  have hs : ((Real.exp 1 - 1) * D.mean f - b) / m =
      (Real.exp 1 - 1) * D.mean g - b * m⁻¹ := by
    rw [he, div_eq_mul_inv]
    ring
  rw [hs]
  refine D.tilted_bound g hn hl 1 (b * m⁻¹) _ ?_
  intro u hu
  unfold g
  rw [one_mul, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr hm.le)

/-- A lower-tail bound for a sum of terms in [0,1]. It applies, in
particular, to the number of successes on an independently sampled list. -/
theorem lower_half (f : ∀ j, Y j → ℝ)
    (hf : ∀ j y, 0 ≤ f j y) (hf' : ∀ j y, f j y ≤ 1) :
    D.law.prob {u | (∑ j, f j (u j)) ≤ D.mean f / 2} ≤ Real.exp (-D.mean f / 12) := by
  have hh : Real.exp (-(1 / 2)) ≤ 2 / 3 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1 / 2)]
  have hn : 0 ≤ D.mean f := Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (D.nonneg j y) (hf j y)
  refine (D.tilted_bound f hf hf' (-(1 / 2)) (-D.mean f / 4) _ ?_).trans ?_
  · intro u hu
    change (∑ j, f j (u j)) ≤ D.mean f / 2 at hu
    linarith
  · exact Real.exp_le_exp.mpr (by nlinarith)

end Chvatal.LocalLemma.ProductLaw
