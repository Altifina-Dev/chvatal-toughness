import Chvatal.LocalLemma.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Events determined by independent variables

Each coordinate may have its own finite range and distribution. The
independence calculation exchanges coordinates in two independent copies
of the product. The exchange is an involution and preserves the product
of their masses.
-/

noncomputable section

namespace Chvatal.LocalLemma

open scoped Classical

variable {Ω I J : Type*}

/-- A finite collection of outcomes with a nonnegative mass function
of total mass one gives a probability on all subsets. -/
def ofMass [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) :
    Law Ω where
  prob A := ∑ ω, if ω ∈ A then w ω else 0
  univ := by simpa using h1
  nonneg A := Finset.sum_nonneg fun ω _ => by split <;> first | exact hw ω | exact le_rfl
  split A B := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro ω _
    by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]

/-- Variables used by a bad event. A coordinate not in the indicated set
can be changed without affecting membership. -/
def Depends {Y : J → Type*} (A : Set (∀ j, Y j)) (S : Finset J) : Prop :=
  ∀ u v, (∀ j ∈ S, u j = v j) → (u ∈ A ↔ v ∈ A)

/-- The other events sharing at least one variable. -/
def neighbors [Fintype I] (scope : I → Finset J) (i : I) : Finset I :=
  Finset.univ.filter fun k => i ≠ k ∧ ¬ Disjoint (scope i) (scope k)

@[simp] theorem mem_neighbors [Fintype I] {scope : I → Finset J} {i k : I} :
    k ∈ neighbors scope i ↔ i ≠ k ∧ ¬ Disjoint (scope i) (scope k) := by
  simp [neighbors]

variable {Y : J → Type*}

/-- A product of arbitrary finite probability distributions. -/
structure ProductLaw (Y : J → Type*) [∀ j, Fintype (Y j)] where
  mass : ∀ j, Y j → ℝ
  nonneg : ∀ j y, 0 ≤ mass j y
  total : ∀ j, ∑ y, mass j y = 1

namespace ProductLaw

variable [Fintype J] [∀ j, Fintype (Y j)] (D : ProductLaw Y)

def weight (u : ∀ j, Y j) : ℝ := ∏ j, D.mass j (u j)

theorem weight_nonneg (u : ∀ j, Y j) : 0 ≤ D.weight u :=
  Finset.prod_nonneg fun j _ => D.nonneg j (u j)

variable [DecidableEq J]

theorem total_weight : ∑ u, D.weight u = 1 := by
  unfold weight
  rw [← Fintype.prod_sum]
  simp [D.total]

def law : Law (∀ j, Y j) := ofMass D.weight D.weight_nonneg D.total_weight

private def mix (S : Finset J) (u v : ∀ j, Y j) (j : J) : Y j :=
  if j ∈ S then u j else v j

private def exchange (S : Finset J) :
    ((∀ j, Y j) × (∀ j, Y j)) ≃ ((∀ j, Y j) × (∀ j, Y j)) where
  toFun p := (mix S p.1 p.2, mix S p.2 p.1)
  invFun p := (mix S p.1 p.2, mix S p.2 p.1)
  left_inv p := by
    apply Prod.ext <;> funext j <;> by_cases hj : j ∈ S <;> simp [mix, hj]
  right_inv p := by
    apply Prod.ext <;> funext j <;> by_cases hj : j ∈ S <;> simp [mix, hj]

private theorem weight_mix (S : Finset J) (u v : ∀ j, Y j) :
    D.weight (mix S u v) * D.weight (mix S v u) = D.weight u * D.weight v := by
  unfold weight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro j _
  by_cases h : j ∈ S <;> simp [mix, h, mul_comm]

private theorem sum_pair (a b : (∀ j, Y j) → ℝ) :
    (∑ p : (∀ j, Y j) × (∀ j, Y j), a p.1 * b p.2) = (∑ u, a u) * ∑ v, b v := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp [Finset.mul_sum]

/-- Events involving disjoint sets of coordinates are independent. -/
theorem independent {A B : Set (∀ j, Y j)} {S T : Finset J}
    (hA : Depends A S) (hB : Depends B T) (hd : Disjoint S T) :
    D.law.prob (A ∩ B) = D.law.prob A * D.law.prob B := by
  let w (E : Set (∀ j, Y j)) (u : ∀ j, Y j) := if u ∈ E then D.weight u else 0
  have he (u v : ∀ j, Y j) :
      w A u * w B v = w (A ∩ B) (mix S u v) * D.weight (mix S v u) := by
    have ha := hA (mix S u v) u (fun j hj => by simp [mix, hj])
    have hb := hB (mix S u v) v (fun j hj => by
      simp [mix, Finset.disjoint_right.mp hd hj])
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ B <;>
      simp [w, ha, hb, hu, hv, D.weight_mix]
  change (∑ u, w (A ∩ B) u) = (∑ u, w A u) * ∑ v, w B v
  symm
  calc
    _ = ∑ p : (∀ j, Y j) × (∀ j, Y j), w A p.1 * w B p.2 := (sum_pair _ _).symm
    _ = ∑ p : (∀ j, Y j) × (∀ j, Y j), w (A ∩ B) p.1 * D.weight p.2 :=
      Fintype.sum_equiv (exchange S) _ _ (fun p => he p.1 p.2)
    _ = _ := by rw [sum_pair, D.total_weight, mul_one]

variable [Fintype I] {bad : I → Set (∀ j, Y j)} {scope : I → Finset J}

/-- Compute the dependency relation directly from the indicated variables.
Independence is needed against a whole family of nonneighbors at once. -/
theorem dependency (h : ∀ i, Depends (bad i) (scope i)) :
    Dependency D.law bad (neighbors scope) := by
  intro i T hi hd
  let S := T.biUnion scope
  have ha : Depends (avoid bad T) S := by
    intro u v huv
    have he (k : I) (hk : k ∈ T) : u ∈ bad k ↔ v ∈ bad k :=
      h k u v fun j hj => huv j (Finset.mem_biUnion.mpr ⟨k, hk, hj⟩)
    exact ⟨fun hu k hk hv => hu k hk ((he k hk).mpr hv),
      fun hv k hk hu => hv k hk ((he k hk).mp hu)⟩
  have hs : Disjoint (scope i) S := by
    refine Finset.disjoint_left.mpr ?_
    intro j hij hj
    obtain ⟨k, hk, hkj⟩ := Finset.mem_biUnion.mp hj
    have hne : i ≠ k := fun he => hi (he.symm ▸ hk)
    exact Finset.disjoint_left.mp hd hk (mem_neighbors.mpr
      ⟨hne, fun hdis => Finset.disjoint_left.mp hdis hij hkj⟩)
  rw [Set.inter_comm, D.independent (h i) ha hs]

/-- Lemma 2.1 for independent finite random variables. -/
theorem localLemma {x : I → ℝ} (h : ∀ i, Depends (bad i) (scope i))
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i < 1)
    (hb : ∀ i, D.law.prob (bad i) ≤ x i * ∏ j ∈ neighbors scope i, (1 - x j)) :
    0 < D.law.prob (avoid bad Finset.univ) :=
  asymmetric (D.dependency h) hx hx' hb

end ProductLaw

end Chvatal.LocalLemma
