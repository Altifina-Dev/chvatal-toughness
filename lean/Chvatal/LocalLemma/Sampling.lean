import Chvatal.LocalLemma.Incidence

/-!
# Sampling by the lengths of tests

Section 4.1 allows many lengths of tests at the same vertex. Grouping by
length gives a geometric sum at each variable. The minimum admissible
length depends only on the exponent, uniformly in the number of variables
and tests.
-/

namespace Chvatal.LocalLemma

private theorem finite_geometric_tail {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (T : Finset ℕ) (m : ℕ) (hm : ∀ r ∈ T, m ≤ r) :
    ∑ r ∈ T, q ^ r ≤ q ^ m / (1 - q) := by
  have hp := sub_pos.mpr hq'
  induction T using Finset.induction_on_min generalizing m with
  | empty =>
    rw [Finset.sum_empty]
    positivity
  | insert r T hr ih =>
    have hn : r ∉ T := fun h => lt_irrefl _ (hr r h)
    rw [Finset.sum_insert hn]
    calc
      _ ≤ q ^ r + q ^ (r + 1) / (1 - q) := add_le_add le_rfl (ih _ hr)
      _ = q ^ r / (1 - q) := by
        rw [pow_succ]
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one hq hq'.le (hm r (Finset.mem_insert_self _ _))) hp.le

private theorem exp_neg_eventually_small {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → Real.exp (-a * n) ≤ b := by
  obtain ⟨m, hm⟩ := exists_nat_gt (b⁻¹ / a)
  refine ⟨m, fun n hn => ?_⟩
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm,
    ← inv_le_iff_one_le_mul₀ hb]
  have h : b⁻¹ ≤ (n : ℝ) * a :=
    (div_le_iff₀ ha).mp (hm.le.trans (Nat.cast_le.mpr hn))
  exact le_trans (by linarith) (Real.add_one_le_exp _)

/-- The cutoff used for test lengths. The first inequality controls individual
values and the second controls their sum at a fixed variable. -/
theorem sampling_threshold {ν : ℝ} (hν : 0 < ν) :
    ∃ m : ℕ, (∀ n : ℕ, m ≤ n → Real.exp (-ν * n) ≤ 1 / 2) ∧
      Real.exp (-(ν / 2) * m) / (1 - Real.exp (-(ν / 2))) ≤ ν / 8 := by
  have hq : 0 < 1 - Real.exp (-(ν / 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  obtain ⟨l, hl⟩ := exp_neg_eventually_small hν (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨m, hm⟩ := exp_neg_eventually_small (show 0 < ν / 2 by positivity)
    (mul_pos (show 0 < ν / 8 by positivity) hq)
  exact ⟨max l m, fun n hn => hl n ((le_max_left _ _).trans hn),
    (div_le_iff₀ hq).mpr (hm _ (le_max_right _ _))⟩

variable {I J : Type*} [Fintype I] [DecidableEq J]

/-- Group the tests using one variable by their length. -/
theorem load_by_length {ν : ℝ} (hν : 0 < ν)
    (scope : I → Finset J) (len : I → ℕ) {m : ℕ} (hm : ∀ i, m ≤ len i)
    (j : J) (hc : ∀ r : ℕ,
      (((testsAt scope j).filter fun i => len i = r).card : ℝ) ≤ Real.exp (ν * r / 2)) :
    load scope (fun i => Real.exp (-ν * len i)) j ≤
      Real.exp (-(ν / 2) * m) / (1 - Real.exp (-(ν / 2))) := by
  let T := testsAt scope j
  let lengths := T.image len
  have hh (i : I) (hi : i ∈ T) : len i ∈ lengths := Finset.mem_image_of_mem len hi
  let q := Real.exp (-(ν / 2))
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hl : ∀ r ∈ lengths, m ≤ r := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact hm i
  have ht := finite_geometric_tail (Real.exp_pos _).le hq lengths m hl
  have he (r : ℕ) : q ^ r = Real.exp (-(ν / 2) * r) := by
    rw [mul_comm, Real.exp_nat_mul]
  rw [he] at ht
  refine le_trans ?_ ht
  unfold load
  rw [← Finset.sum_fiberwise_of_maps_to' hh (fun r => Real.exp (-ν * r))]
  refine Finset.sum_le_sum ?_
  intro r _
  rw [Finset.sum_const, nsmul_eq_mul, he]
  calc
    _ ≤ Real.exp (ν * r / 2) * Real.exp (-ν * r) :=
      mul_le_mul_of_nonneg_right (hc r) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- The sampling observation in Section 4.1. The minimum length is chosen
before the test system and the product distribution. There is an outcome
meeting all tests, and the set of such outcomes has positive probability. -/
theorem sampling {ν : ℝ} (hν : 0 < ν) :
    ∃ m : ℕ, ∀ {I J : Type*} [Fintype I] [DecidableEq J] [Fintype J]
      {Y : J → Type*} [∀ j, Fintype (Y j)] (D : ProductLaw Y)
      (bad : I → Set (∀ j, Y j)) (scope : I → Finset J) (len : I → ℕ),
      (∀ i, Depends (bad i) (scope i)) →
      (∀ i, m ≤ len i) →
      (∀ i, (scope i).card ≤ 2 * len i) →
      (∀ i, D.law.prob (bad i) ≤ Real.exp (-2 * ν * len i)) →
      (∀ j (r : ℕ), (((testsAt scope j).filter fun i => len i = r).card : ℝ) ≤
        Real.exp (ν * r / 2)) →
      0 < D.law.prob (avoid bad Finset.univ) ∧ ∃ ω, ∀ i, ω ∉ bad i := by
  obtain ⟨m, hm, ht⟩ := sampling_threshold hν
  refine ⟨m, ?_⟩
  intro I J _ _ _ Y _ D bad scope len h hl hs hb hc
  have ha (j : J) : load scope (fun i => Real.exp (-ν * len i)) j ≤ ν / 8 :=
    (load_by_length hν scope len hl j (hc j)).trans ht
  have hp : 0 < D.law.prob (avoid bad Finset.univ) := by
    refine D.of_uniform_incidence h (fun _ => (Real.exp_pos _).le)
      (fun i => hm _ (hl i)) ha ?_
    intro i
    rw [← Real.exp_add]
    refine (hb i).trans (Real.exp_le_exp.mpr ?_)
    have hcard : ((scope i).card : ℝ) ≤ 2 * len i := by exact_mod_cast hs i
    have := mul_le_mul_of_nonneg_left hcard hν.le
    nlinarith [mul_nonneg hν.le (Nat.cast_nonneg (α := ℝ) (len i))]
  obtain ⟨ω, hω⟩ := D.law.nonempty_of_pos hp
  exact ⟨hp, ω, fun i => hω i (Finset.mem_univ _)⟩

end Chvatal.LocalLemma
