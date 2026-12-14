import Chvatal.LocalLemma.Incidence

/-!
# Prescribed outcomes of independent trials

The probability of fixing the outcomes at distinct trials is the product
of their probabilities. Counting such specifications with twice the weight
at each trial gives the local lemma step of Lemma 2.6.
-/

noncomputable section

namespace Chvatal.LocalLemma

variable {I J : Type*} {Y : J → Type*}

/-- The event specifying the coordinates of `v` on `S`. -/
def prescribed (S : Finset J) (v : ∀ j, Y j) : Set (∀ j, Y j) :=
  {u | ∀ j ∈ S, u j = v j}

theorem prescribed_depends (S : Finset J) (v : ∀ j, Y j) :
    Depends (prescribed S v) S := by
  intro u w he
  exact ⟨fun h j hj => (he j hj).symm.trans (h j hj),
    fun h j hj => (he j hj).trans (h j hj)⟩

namespace ProductLaw

variable [DecidableEq J] [Fintype J] [∀ j, Fintype (Y j)] (D : ProductLaw Y)

/-- A positive event has a witness all of whose coordinate masses are
positive. This excludes nominal choices with probability zero. -/
theorem supported_outcome {A : Set (∀ j, Y j)} (h : 0 < D.law.prob A) :
    ∃ u ∈ A, ∀ j, 0 < D.mass j (u j) := by
  classical
  by_contra hn
  have hz : D.law.prob A = 0 := by
    change (∑ u, if u ∈ A then D.weight u else 0) = 0
    refine Finset.sum_eq_zero ?_
    intro u _
    by_cases hu : u ∈ A
    · have hnot : ¬ ∀ j, 0 < D.mass j (u j) := fun hp => hn ⟨u, hu, hp⟩
      obtain ⟨j, hj⟩ := not_forall.mp hnot
      have hzero : D.weight u = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (le_antisymm (le_of_not_gt hj) (D.nonneg _ _))
      simp [hu, hzero]
    · simp [hu]
  exact h.ne hz.symm

theorem prob_prescribed (S : Finset J) (v : ∀ j, Y j) :
    D.law.prob (prescribed S v) = ∏ j ∈ S, D.mass j (v j) := by
  classical
  let f (j : J) (y : Y j) := if j ∈ S then if y = v j then D.mass j y else 0 else D.mass j y
  have h (u : ∀ j, Y j) :
      (if u ∈ prescribed S v then D.weight u else 0) = ∏ j, f j (u j) := by
    by_cases hu : u ∈ prescribed S v
    · simp only [hu, ↓reduceIte, weight]
      refine Finset.prod_congr rfl ?_
      intro j _
      by_cases hj : j ∈ S
      · simp [f, hj, hu j hj]
      · simp [f, hj]
    · simp only [hu, ↓reduceIte]
      change ¬ ∀ j ∈ S, u j = v j at hu
      obtain ⟨j, hj⟩ := not_forall.mp hu
      obtain ⟨hm, hne⟩ := not_imp.mp hj
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [f, hm, hne])).symm
  have hsum (j : J) : (∑ y, f j y) = if j ∈ S then D.mass j (v j) else 1 := by
    by_cases hj : j ∈ S <;> simp [f, hj, D.total]
  change (∑ u, if u ∈ prescribed S v then D.weight u else 0) = _
  rw [Finset.sum_congr rfl (fun u _ => h u), ← Fintype.prod_sum,
    Finset.prod_congr rfl (fun j _ => hsum j)]
  exact Finset.prod_ite_mem_eq S (fun j => D.mass j (v j))

/-- Give each specification the product of twice the indicated masses. -/
def doubled (S : Finset J) (v : ∀ j, Y j) : ℝ :=
  ∏ j ∈ S, (2 * D.mass j (v j))

theorem doubled_eq (S : Finset J) (v : ∀ j, Y j) :
    D.doubled S v = 2 ^ S.card * D.law.prob (prescribed S v) := by
  rw [doubled, Finset.prod_mul_distrib, Finset.prod_const, D.prob_prescribed]

/-- It suffices that each variable occur in specifications of total doubled
weight at most one quarter. The count used in Lemma 2.6 gives one fiftieth. -/
theorem avoid_specifications [Fintype I] (scope : I → Finset J) (v : I → ∀ j, Y j)
    (hne : ∀ i, (scope i).Nonempty)
    (ha : ∀ j, load scope (fun i => D.doubled (scope i) (v i)) j ≤ 1 / 4) :
    0 < D.law.prob (avoid (fun i => prescribed (scope i) (v i)) Finset.univ) := by
  have hn (i : I) : 0 ≤ D.doubled (scope i) (v i) :=
    Finset.prod_nonneg fun _ _ => mul_nonneg (by norm_num) (D.nonneg _ _)
  have hs (i : I) : D.doubled (scope i) (v i) ≤ 1 / 2 := by
    obtain ⟨j, hj⟩ := hne i
    have hi : i ∈ testsAt scope j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    exact (Finset.single_le_sum (f := fun k => D.doubled (scope k) (v k))
      (fun k _ => hn k) hi).trans ((ha j).trans (by norm_num))
  refine D.of_uniform_incidence (fun i => prescribed_depends (scope i) (v i)) hn hs ha ?_
  intro i
  rw [D.doubled_eq, mul_comm ((2 : ℝ) ^ _), mul_assoc]
  refine le_mul_of_one_le_right (D.law.nonneg _) ?_
  rw [show -2 * (((scope i).card : ℝ) * (1 / 4)) = (scope i).card * (-1 / 2 : ℝ) by ring,
    Real.exp_nat_mul, ← mul_pow]
  exact one_le_pow₀ (by linarith [Real.add_one_le_exp (-1 / 2)])

end ProductLaw

end Chvatal.LocalLemma
