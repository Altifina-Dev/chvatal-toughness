import Chvatal.Join.Matches
import Chvatal.Cells.Bernoulli

/-!
# Sampling marks under three simultaneous conditions

The tests use the same vertex coins. The matching tests come from the
cut argument, the lists record possible activations, and a final family
bounds the sums of charges in balls. Separate incidence estimates add
without requiring independence between the three families.
-/

noncomputable section

namespace Chvatal.Cells.Draw

open Finset LocalLemma
open scoped Classical

variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]
    {p a t x m : ℝ} {k : ℕ}

open Join.Sample in
def cuts (W : Finset (Finset (V × V))) (hp : 0 < p) (h : Bundle k (rate p / 2) W)
    (hk : Real.exp (-rate p * k) ≤ 1 / 2) : Tests V ↥W where
  scope M := Join.Sample.support M.val
  bad M := failure p M.val
  value M := Real.exp (-rate p * M.val.card)
  uses _ := failure_depends _ _
  nonneg _ := (Real.exp_pos _).le
  small M := le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Nat.cast_le.mpr (h.long _ M.property)) (neg_nonpos.mpr (rate_pos hp).le))) hk

open Join.Sample in
theorem cuts_valid (W : Finset (Finset (V × V))) (hp : 0 < p) (hp' : p ≤ 1)
    (h : Bundle k (rate p / 2) W) (hk : Real.exp (-rate p * k) ≤ 1 / 2) :
    (cuts W hp h hk).Valid (coins V hp hp') (rate p / 4) := by
  intro M
  refine (failure_bound hp hp' (h.good _ M.property)).trans ?_
  simp only [light, cuts, ← Real.exp_add, Real.exp_le_exp]
  have hu : ((Join.Sample.support M.val).card : ℝ) ≤ 2 * M.val.card := by
    exact_mod_cast support_size M.val
  linarith only [mul_le_mul_of_nonneg_left hu (rate_pos hp).le]

open Join.Sample in
theorem cuts_charge (W : Finset (Finset (V × V))) (hp : 0 < p)
    (h : Bundle k (rate p / 2) W) (hk : Real.exp (-rate p * k) ≤ 1 / 2)
    (ht : Real.exp (-(rate p / 2) * k) / (1 - Real.exp (-(rate p / 2))) ≤ rate p / 8)
    (v : V) : (cuts W hp h hk).charge v ≤ rate p / 8 := by
  let scope (M : ↥W) := Join.Sample.support M.val
  refine (load_by_length (rate_pos hp) scope (fun M => M.val.card)
    (fun M => h.long _ M.property) v ?_).trans ht
  intro r
  let T := (testsAt scope v).filter fun M => M.val.card = r
  have he : T.image Subtype.val ⊆ W.filter (fun M => v ∈ Join.Sample.support M ∧ M.card = r) := by
    intro M hM
    obtain ⟨N, hN, rfl⟩ := mem_image.mp hM
    exact mem_filter.mpr ⟨N.property, (mem_filter.mp (mem_filter.mp hN).1).2, (mem_filter.mp hN).2⟩
  have hc := card_le_card he
  rw [card_image_of_injective _ Subtype.val_injective] at hc
  refine (Nat.cast_le.mpr hc).trans ((h.freq _ _).trans_eq ?_)
  congr 1
  ring

def lists (S : I → Finset V) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) : Tests V I where
  scope := S
  bad i := {u | (Join.Sample.selected (S i) u).card < 2}
  value _ := x
  uses i u v he := by simp only [Set.mem_ofPred_eq, Join.Sample.selected_eq (S i) he]
  nonneg _ := hx
  small _ := hx'

omit [Fintype V] in
theorem lists_charge (S : I → Finset V) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (v : V) :
    (lists S x hx hx').charge v = ((testsAt S v).card : ℝ) * x := by
  change (∑ _ ∈ testsAt S v, x) = _
  rw [sum_const, nsmul_eq_mul]

open Join.Sample in
omit [Fintype I] in
theorem lists_valid (S : I → Finset V) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hS : ∀ i, 2 ≤ p * (S i).card / 2)
    (hc : ∀ i, Real.exp (-rate p * (S i).card) ≤ x) :
    (lists S x hx hx').Valid (coins V hp hp') (rate p / 4) := by
  intro i
  have hl := lower hp hp' (S i) (S i).card (by linarith [Nat.cast_nonneg (α := ℝ) (S i).card])
  refine ((coins V hp hp').law.mono ?_).trans (hl.trans ?_)
  · intro u hu
    exact (show ((Join.Sample.selected (S i) u).card : ℝ) < 2 by
      exact_mod_cast (show (Join.Sample.selected (S i) u).card < 2 from hu)).trans_le (hS i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc i) (Real.exp_pos _).le)
  simp only [lists, light, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_nonneg (rate_pos hp).le (Nat.cast_nonneg (α := ℝ) (S i).card)]

open Join.Sample in
omit [Fintype J] in
theorem weights_valid (w : J → V → ℝ) (hp : 0 < p) (hp' : p ≤ 1) (hm : 0 < m)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hw : ∀ i v, 0 ≤ w i v) (hw' : ∀ i v, w i v ≤ m)
    (he : ∀ i, Real.exp (((Real.exp 1 - 1) * (p * ∑ v, w i v) - t) / m) ≤
      x * Real.exp (-2 * ((Cells.support (w i)).card * (rate p / 4)))) :
    (weightTests w t x hx hx').Valid (coins V hp hp') (rate p / 4) := by
  intro i
  let f := fun v (b : Bool) => if b then w i v else 0
  let D := coins V hp hp'
  have hf (v b) : 0 ≤ f v b := by unfold f; split; exact hw _ _; exact le_rfl
  have hf' (v b) : f v b ≤ m := by unfold f; split; exact hw' _ _; exact hm.le
  have hmean : D.mean f = p * ∑ v, w i v := by
    simp [D, ProductLaw.mean, coins, f, mul_sum]
  have h := D.weighted_upper f hm hf hf' t
  rw [hmean] at h
  exact h.trans (he i)

open Join.Sample in
/-- Uniform incidence criterion for a common sample of the marks. -/
theorem simultaneous (W : Finset (Finset (V × V))) (hp : 0 < p) (hp' : p ≤ 1)
    (h : Bundle k (rate p / 2) W) (hk : Real.exp (-rate p * k) ≤ 1 / 2)
    (ht : Real.exp (-(rate p / 2) * k) / (1 - Real.exp (-(rate p / 2))) ≤ rate p / 8)
    (S : I → Finset V) (w : J → V → ℝ) (hm : 0 < m)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hS : ∀ i, 2 ≤ p * (S i).card / 2)
    (hc : ∀ i, Real.exp (-rate p * (S i).card) ≤ x)
    (hw : ∀ i v, 0 ≤ w i v) (hw' : ∀ i v, w i v ≤ m)
    (he : ∀ i, Real.exp (((Real.exp 1 - 1) * (p * ∑ v, w i v) - t) / m) ≤
      x * Real.exp (-2 * ((Cells.support (w i)).card * (rate p / 4))))
    (ha : ∀ v, ((testsAt S v).card : ℝ) * x +
      ((univ.filter fun i => w i v ≠ 0).card : ℝ) * x ≤ rate p / 8) :
    ∃ U : Finset V,
      (∀ M ∈ W, p ^ 2 / 2 * M.card ≤ ((retain M U).card : ℝ)) ∧
      (∀ i, 2 ≤ ((S i) ∩ U).card) ∧ ∀ i, ∑ v ∈ U, w i v ≤ t := by
  let D := coins V hp hp'
  let A := cuts W hp h hk
  let B := lists S x hx hx'
  let C := weightTests w t x hx hx'
  let F := A.join (B.join C)
  have hv : F.Valid D (rate p / 4) :=
    Tests.valid_join _ _ _ (cuts_valid W hp hp' h hk)
      (Tests.valid_join _ _ _ (lists_valid S hp hp' hx hx' hS hc)
        (weights_valid w hp hp' hm hx hx' hw hw' he))
  have hi (v : V) : F.charge v ≤ rate p / 4 := by
    unfold F B C
    rw [Tests.charge_join, Tests.charge_join, lists_charge, weight_charge]
    exact (add_le_add (cuts_charge W hp h hk ht v) (ha v)).trans_eq (by ring)
  obtain ⟨u, hu⟩ := D.law.nonempty_of_pos (D.of_uniform_incidence F.uses F.nonneg F.small hi hv)
  refine ⟨Join.Sample.selected univ u, ?_, ?_, ?_⟩
  · intro M hM
    exact le_of_not_gt (hu (.inl ⟨M, hM⟩) (mem_univ _))
  · intro i
    rw [selected_inter]
    exact le_of_not_gt (hu (.inr (.inl i)) (mem_univ _))
  · intro i
    have hh : Cells.selected (w i) u < t := lt_of_not_ge (hu (.inr (.inr i)) (mem_univ _))
    simpa only [Join.Sample.selected, Cells.selected, sum_filter] using hh.le

end Chvatal.Cells.Draw
