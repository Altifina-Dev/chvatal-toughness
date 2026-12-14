import Chvatal.LocalLemma.Tests
import Chvatal.Thinning.Tails
import Mathlib.Data.Set.Card

/-!
# Separated centers, covering tests and weighted upper tails

Choose every possible center independently with probability p.
The close-pair and weighted tests are increasing. They pay only for
overlapping empty-ball tests in the local lemma.
-/

noncomputable section

namespace Chvatal.Cells

open LocalLemma Finset
open scoped Classical

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] {p x : ℝ}

def coin (J : Type*) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ProductLaw (fun _ : J => Bool) where
  mass _ b := if b then p else 1 - p
  nonneg _ _ := by split; exact hp; exact sub_nonneg.mpr hp'
  total _ := by simp

abbrev Pair (Q : J → Finset J) := {e : J × J // e.2 ∈ Q e.1 ∧ e.1 ≠ e.2}

def closeTests (Q : J → Finset J) (p : ℝ) (hp : 4 * p ^ 2 ≤ 1 / 2) : Tests J (Pair Q) where
  scope e := {e.val.1, e.val.2}
  bad e := prescribed {e.val.1, e.val.2} (fun _ => true)
  value _ := 4 * p ^ 2
  uses _ := prescribed_depends _ _
  nonneg _ := by positivity
  small _ := hp

def emptyTests (E : J → Finset J) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) : Tests J J where
  scope := E
  bad j := prescribed (E j) (fun _ => false)
  value _ := x
  uses _ := prescribed_depends _ _
  nonneg _ := hx
  small _ := hx'

def selected (w : J → ℝ) (u : J → Bool) : ℝ := ∑ j, if u j then w j else 0

def support (w : J → ℝ) : Finset J := univ.filter fun j => w j ≠ 0

def weightTests (w : I → J → ℝ) (t x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    Tests J I where
  scope i := support (w i)
  bad i := {u | t ≤ selected (w i) u}
  value _ := x
  uses i := by
    intro u v huv
    have hh : selected (w i) u = selected (w i) v := by
      refine sum_congr rfl ?_
      intro j _
      by_cases hj : w i j = 0
      · simp [hj]
      · rw [huv j (mem_filter.mpr ⟨mem_univ _, hj⟩)]
    simp [hh]
  nonneg _ := hx
  small _ := hx'

omit [Fintype I] in
theorem close_charge (Q : J → Finset J) (hs : ∀ i j, i ∈ Q j → j ∈ Q i)
    (hp : 4 * p ^ 2 ≤ 1 / 2) (j : J) :
    (closeTests Q p hp).charge j ≤ 2 * (Q j).card * (4 * p ^ 2) := by
  let T := testsAt (closeTests Q p hp).scope j
  have hsub : Subtype.val '' (↑T : Set (Pair Q)) ⊆
      (({j} : Set J) ×ˢ (↑(Q j) : Set J)) ∪ ((↑(Q j) : Set J) ×ˢ ({j} : Set J)) := by
    rintro _ ⟨e, he, rfl⟩
    have h : j = e.val.1 ∨ j = e.val.2 := by
      simpa [T, testsAt, closeTests] using he
    rcases h with rfl | rfl
    · exact Or.inl ⟨rfl, e.property.1⟩
    · exact Or.inr ⟨hs _ _ e.property.1, rfl⟩
  have hc := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
    Set.ncard_prod, Set.ncard_prod, Set.ncard_singleton, Set.ncard_coe_finset,
    one_mul, mul_one, ← two_mul] at hc
  change (∑ _ ∈ T, (4 * p ^ 2)) ≤ _
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

omit [Fintype I] in
theorem empty_charge (E : J → Finset J) (hs : ∀ i j, i ∈ E j → j ∈ E i)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (j : J) :
    (emptyTests E x hx hx').charge j ≤ (E j).card * x := by
  have h : testsAt (emptyTests E x hx hx').scope j ⊆ E j :=
    fun i hi => hs j i (mem_filter.mp hi).2
  unfold Tests.charge load
  change (∑ _ ∈ testsAt (emptyTests E x hx hx').scope j, x) ≤ _
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) hx

theorem weight_charge (w : I → J → ℝ) (t : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (j : J) :
    (weightTests w t x hx hx').charge j =
      ((univ.filter fun i => w i j ≠ 0).card : ℝ) * x := by
  have he : testsAt (weightTests w t x hx hx').scope j =
      univ.filter fun i => w i j ≠ 0 := by
    ext i
    simp [testsAt, weightTests, support]
  unfold Tests.charge load
  rw [he]
  change (∑ _ ∈ univ.filter (fun i => w i j ≠ 0), x) = _
  rw [sum_const, nsmul_eq_mul]

omit [Fintype I] in
theorem close_valid (Q : J → Finset J) (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : 4 * p ^ 2 ≤ 1 / 2)
    {b : ℝ} (hb : b ≤ 1 / 8) :
    (closeTests Q p hc).Valid (coin J p hp hp') b := by
  intro i
  have he : ({i.val.1, i.val.2} : Finset J).card = 2 := by simp [i.property.2]
  simp only [closeTests, ProductLaw.prob_prescribed, prod_const, he, coin, ↓reduceIte]
  push_cast
  have ha := Real.add_one_le_exp (-2 * (2 * b))
  have hl : 1 / 2 ≤ Real.exp (-2 * (2 * b)) := by linarith
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg p), sq_nonneg p]

omit [Fintype I] in
theorem empty_valid (E : J → Finset J) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) {a : ℝ}
    (hc : ∀ j, (E j).card * a ≤ (1 : ℝ) / 4)
    (he : ∀ j, Real.exp (-p * (E j).card) ≤ x / 2) :
    (emptyTests E x hx hx').Valid (coin J p hp hp') a := by
  intro j
  change (coin J p hp hp').law.prob (prescribed (E j) (fun _ => false)) ≤
    x * Real.exp (-2 * ((E j).card * a))
  rw [ProductLaw.prob_prescribed]
  change (∏ _ ∈ E j, (1 - p)) ≤ _
  rw [prod_const]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hp')
    (show 1 - p ≤ Real.exp (-p) by linarith [Real.add_one_le_exp (-p)]) _).trans ?_
  rw [← Real.exp_nat_mul, mul_comm]
  refine (he j).trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by
    linarith [hc j, Real.add_one_le_exp (-2 * ((E j).card * a))]) hx

omit [Fintype I] in
theorem weight_valid (w : I → J → ℝ) (t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) {b m : ℝ} (hm : 0 < m)
    (hw : ∀ i j, 0 ≤ w i j) (hw' : ∀ i j, w i j ≤ m)
    (hc : ∀ i, (support (w i)).card * b ≤ (1 : ℝ) / 4)
    (he : ∀ i, Real.exp (((Real.exp 1 - 1) * (p * ∑ j, w i j) - t) / m) ≤ x / 2) :
    (weightTests w t x hx hx').Valid (coin J p hp hp') b := by
  intro i
  let f := fun j (y : Bool) => if y then w i j else 0
  let D := coin J p hp hp'
  have hf (j y) : 0 ≤ f j y := by unfold f; split; exact hw _ _; exact le_rfl
  have hf' (j y) : f j y ≤ m := by unfold f; split; exact hw' _ _; exact hm.le
  have hmean : D.mean f = p * ∑ j, w i j := by
    simp [D, ProductLaw.mean, coin, f, mul_sum]
  have h := D.weighted_upper f hm hf hf' t
  rw [hmean] at h
  refine (h.trans (he i)).trans ?_
  change x / 2 ≤ x * Real.exp (-2 * ((support (w i)).card * b))
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by
    linarith [hc i, Real.add_one_le_exp (-2 * ((support (w i)).card * b))]) hx

omit [Fintype J] [DecidableEq J] [Fintype I] in
private theorem true_of_le {x y : Bool} (h : x ≤ y) (hx : x = true) : y = true := by
  subst x
  cases y
  · contradiction
  · rfl

omit [Fintype I] [DecidableEq J] in
theorem selected_mono {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {u v : J → Bool} (huv : u ≤ v) :
    selected w u ≤ selected w v := by
  refine sum_le_sum ?_
  intro j _
  by_cases h : u j = true
  · simp [h, true_of_le (huv j) h]
  · rw [ite_eq_right h]
    split; exact hw _; exact le_rfl

/-- Simultaneous separation, covering and weighted bounds for centers.
Q and E are symmetric families of small and large balls. The parameter b
bounds the incidence of empty-ball tests, and a bounds the incidence of
the remaining tests. -/
theorem centers_of_bounds (Q E : J → Finset J) (w : I → J → ℝ)
    {t m a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : 4 * p ^ 2 ≤ 1 / 2)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hm : 0 < m)
    (hs : ∀ i j, i ∈ Q j → j ∈ Q i) (hs' : ∀ i j, i ∈ E j → j ∈ E i)
    (hw : ∀ i j, 0 ≤ w i j) (hw' : ∀ i j, w i j ≤ m)
    (hb : b ≤ 1 / 8) (ha : ∀ j, 2 * (Q j).card * (4 * p ^ 2) +
      ((univ.filter fun i => w i j ≠ 0).card : ℝ) * x ≤ a)
    (hb' : ∀ j, (E j).card * x ≤ b) (hpay : ∀ j, (E j).card * (a + b) ≤ 1 / 4)
    (hpay' : ∀ i, (support (w i)).card * b ≤ 1 / 4)
    (he : ∀ j, Real.exp (-p * (E j).card) ≤ x / 2)
    (he' : ∀ i, Real.exp (((Real.exp 1 - 1) * (p * ∑ j, w i j) - t) / m) ≤ x / 2) :
    ∃ C : Finset J, (∀ i ∈ C, ∀ j ∈ C, j ∈ Q i → i = j) ∧
      (∀ j, ∃ i ∈ E j, i ∈ C) ∧ ∀ i, ∑ j ∈ C, w i j < t := by
  let F := (closeTests Q p hc).join (weightTests w t x hx hx')
  let G := emptyTests E x hx hx'
  let D := coin J p hp hp'
  have hinc (i) : Increasing (F.bad i) := by
    rcases i with e | i
    · intro u v huv hu j hj
      exact true_of_le (huv j) (hu j hj)
    · intro u v huv hu
      exact le_trans hu (selected_mono (hw i) huv)
  have hcF (j) : F.charge j ≤ a := by
    unfold F
    rw [Tests.charge_join, weight_charge]
    exact (add_le_add (close_charge Q hs hc _) le_rfl).trans (ha _)
  have hcG (j) : G.charge j ≤ b := (empty_charge E hs' hx hx' j).trans (hb' _)
  have hf : F.Valid D b := Tests.valid_join _ _ _ (close_valid Q hp hp' hc hb)
    (weight_valid w t hp hp' hx hx' hm hw hw' hpay' he')
  obtain ⟨u, hu, hu'⟩ := Tests.mixed F G D hinc hcF hcG hf
    (empty_valid E hp hp' hx hx' hpay he)
  let C := univ.filter fun j => u j = true
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    by_contra hne
    apply hu (.inl ⟨(i, j), hij, hne⟩)
    intro k hk
    have hh : k = i ∨ k = j := by simpa using hk
    rcases hh with rfl | rfl
    · exact (mem_filter.mp hi).2
    · exact (mem_filter.mp hj).2
  · intro j
    by_contra! h
    apply hu' j
    intro i hi
    have hh : ¬u i = true := fun he => h i hi (mem_filter.mpr ⟨mem_univ _, he⟩)
    exact Bool.eq_false_iff.mpr hh
  · intro i
    unfold C
    rw [sum_filter]
    exact lt_of_not_ge (hu (.inr i))

end Chvatal.Cells
