import Chvatal.LocalLemma.Product
import Chvatal.LocalLemma.Quantitative

/-!
# Bounding the local lemma by sums at the variables

A test pays at most the sum, over its own coordinates, of the values of
all tests involving that coordinate. Counting a neighbor more than once can
only increase this bound. This is the form used to combine lists, cut tests
and estimates on retained paths.
-/

noncomputable section

namespace Chvatal.LocalLemma

variable {I J : Type*} [Fintype I] [DecidableEq J]

/-- All tests using a given variable. -/
def testsAt (scope : I → Finset J) (j : J) : Finset I :=
  Finset.univ.filter fun k => j ∈ scope k

/-- The sum of the values of the tests at one variable. -/
def load (scope : I → Finset J) (x : I → ℝ) (j : J) : ℝ :=
  ∑ k ∈ testsAt scope j, x k

theorem neighbor_sum_le (scope : I → Finset J) {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (i : I) :
    ∑ k ∈ neighbors scope i, x k ≤ ∑ j ∈ scope i, load scope x j := by
  simp only [load, testsAt, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hnon (k : I) (j : J) : 0 ≤ if j ∈ scope k then x k else 0 := by
    split
    · exact hx k
    · exact le_rfl
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (neighbors scope i)) (fun k _ _ => Finset.sum_nonneg fun j _ => hnon k j))
  refine Finset.sum_le_sum ?_
  intro k hk
  obtain ⟨j, hj, hj'⟩ := Finset.not_disjoint_iff.mp (mem_neighbors.mp hk).2
  have h := Finset.single_le_sum (f := fun j => if j ∈ scope k then x k else 0)
    (fun j _ => hnon k j) hj
  simpa only [hj', ↓reduceIte] using h

namespace ProductLaw

variable [Fintype J] {Y : J → Type*} [∀ j, Fintype (Y j)] (D : ProductLaw Y)
    {bad : I → Set (∀ j, Y j)} {scope : I → Finset J}

/-- Symmetric local lemma for tests on a product of finite distributions. -/
theorem symmetric_localLemma (h : ∀ i, Depends (bad i) (scope i))
    {d : ℕ} (hd : ∀ i, (neighbors scope i).card ≤ d)
    (hb : ∀ i, D.law.prob (bad i) ≤ 1 / (Real.exp 1 * (d + 1 : ℝ))) :
    0 < D.law.prob (avoid bad Finset.univ) :=
  symmetric (D.dependency h) hd hb

/-- Local lemma under possibly different bounds on the sum at each variable. -/
theorem of_incidence (h : ∀ i, Depends (bad i) (scope i))
    {x : I → ℝ} {a : J → ℝ} (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1 / 2)
    (ha : ∀ j, load scope x j ≤ a j)
    (hb : ∀ i, D.law.prob (bad i) ≤ x i * Real.exp (-2 * ∑ j ∈ scope i, a j)) :
    0 < D.law.prob (avoid bad Finset.univ) := by
  apply exponential (D.dependency h) hx hx' _ hb
  intro i
  exact (neighbor_sum_le scope hx i).trans (Finset.sum_le_sum fun j _ => ha j)

/-- Uniform upper bound on the sum at a variable. -/
theorem of_uniform_incidence (h : ∀ i, Depends (bad i) (scope i))
    {x : I → ℝ} {a : ℝ} (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1 / 2)
    (ha : ∀ j, load scope x j ≤ a)
    (hb : ∀ i, D.law.prob (bad i) ≤ x i * Real.exp (-2 * ((scope i).card * a))) :
    0 < D.law.prob (avoid bad Finset.univ) := by
  refine D.of_incidence h hx hx' (a := fun _ => a) ha ?_
  simpa [nsmul_eq_mul] using hb

/-- Assign the square roots of exponential bounds, as in the cell application
of the cut estimate. Here `c` is the exponent per variable. -/
theorem of_square_roots (h : ∀ i, Depends (bad i) (scope i))
    {c : ℝ} (hb : ∀ i, D.law.prob (bad i) ≤ Real.exp (-c * (scope i).card))
    (hsmall : ∀ i, Real.exp (-c * (scope i).card / 2) ≤ 1 / 2)
    (ha : ∀ j, load scope (fun i => Real.exp (-c * (scope i).card / 2)) j ≤ c / 4) :
    0 < D.law.prob (avoid bad Finset.univ) := by
  refine D.of_uniform_incidence h (fun _ => (Real.exp_pos _).le) hsmall ha ?_
  intro i
  rw [← Real.exp_add]
  refine (hb i).trans_eq ?_
  congr 1
  ring

end ProductLaw

end Chvatal.LocalLemma
