import Chvatal.LocalLemma.Specifications

/-!
# Weighted sets of specifications

The product of one plus the weights is the sum of the weights of all
subsets. Multiplying the weights by a common factor penalizes large
subsets in this sum. A second use of the identity below gives a bound for
rooted connected edge sets without enumerating tree shapes.
-/

noncomputable section

namespace Chvatal.Thinning

open Finset

variable {E A B : Type*}

def wt (w : E → ℝ) (T : Finset E) : ℝ := ∏ e ∈ T, w e

def part (w : E → ℝ) (U : Finset E) : ℝ := ∏ e ∈ U, (1 + w e)

theorem wt_nonneg {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (T : Finset E) : 0 ≤ wt w T :=
  prod_nonneg fun e _ => hw e

theorem part_pos {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (U : Finset E) : 0 < part w U :=
  prod_pos fun e _ => by linarith [hw e]

theorem part_eq_sum (w : E → ℝ) (U : Finset E) :
    part w U = ∑ T ∈ U.powerset, wt w T := prod_one_add U

theorem part_le_exp {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (U : Finset E) :
    part w U ≤ Real.exp (∑ e ∈ U, w e) := by
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun e _ => by linarith [hw e])
    fun e _ => by linarith [Real.add_one_le_exp (w e)]

theorem wt_scale (w : E → ℝ) (c : ℝ) (T : Finset E) :
    wt (fun e => c * w e) T = c ^ T.card * wt w T := by
  rw [wt, prod_mul_distrib, prod_const, wt]

/-- Comparison of sums by an injective assignment of terms. -/
theorem sum_le_of_injection {s : Finset A} {t : Finset B} {f : A → ℝ} {g : B → ℝ}
    (hg : ∀ b, 0 ≤ g b) (p : A → B)
    (hp : ∀ a ∈ s, p a ∈ t) (hi : Set.InjOn p s)
    (hle : ∀ a ∈ s, f a ≤ g (p a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  calc
    _ ≤ ∑ a ∈ s, g (p a) := sum_le_sum hle
    _ = ∑ b ∈ s.image p, g b := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.mpr hp) (fun b _ _ => hg b)

/-- A family of subsets large enough to gain factor `L` upon scaling. -/
theorem scaled_sum_le {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    (U : Finset E) (s : Finset A) (p : A → Finset E)
    (hp : ∀ a ∈ s, p a ⊆ U) (hi : Set.InjOn p s)
    {c L : ℝ} (hc : 0 ≤ c) (hL : ∀ a ∈ s, L ≤ c ^ (p a).card) :
    L * ∑ a ∈ s, wt w (p a) ≤ Real.exp (c * ∑ e ∈ U, w e) := by
  let v := fun e => c * w e
  have hv : ∀ e, 0 ≤ v e := fun e => mul_nonneg hc (hw e)
  rw [mul_sum, mul_sum]
  refine le_trans ?_ (part_le_exp hv U)
  rw [part_eq_sum]
  refine sum_le_of_injection (wt_nonneg hv) p
    (fun a ha => mem_powerset.mpr (hp a ha)) hi ?_
  intro a ha
  unfold v
  rw [wt_scale]
  exact mul_le_mul_of_nonneg_right (hL a ha) (wt_nonneg hw _)

section Blocks

variable [Fintype E] [DecidableEq E]

/-- All edge sets with the prescribed restriction to `U`. -/
def block (U T : Finset E) : Finset (Finset E) :=
  univ.filter fun W => W ∩ U = T

@[simp] theorem mem_block {U T W : Finset E} : W ∈ block U T ↔ W ∩ U = T := by
  simp [block]

/-- The probability of seeing exactly `T` on `U` under the product weights
is at least its weight divided by the exponential of the sum on `U`. We
state the estimate with denominators cleared. -/
theorem block_lower {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    {U T : Finset E} (h : T ⊆ U) {b : ℝ} (hb : ∑ e ∈ U, w e ≤ b) :
    wt w T * part w univ ≤ Real.exp b * ∑ W ∈ block U T, wt w W := by
  have he : part w univ = part w U * part w (univ \ U) := by
    unfold part
    rw [mul_comm, prod_sdiff (subset_univ _)]
  rw [he, mul_left_comm]
  refine mul_le_mul ((part_le_exp hw U).trans (Real.exp_le_exp.mpr hb)) ?_
    (mul_nonneg (wt_nonneg hw _) (part_pos hw _).le) (Real.exp_pos b).le
  rw [part_eq_sum, mul_sum]
  have hdis (R : Finset E) (hR : R ∈ (univ \ U).powerset) : Disjoint T R := by
    exact disjoint_left.mpr fun _ ht hr => (mem_sdiff.mp (mem_powerset.mp hR hr)).2 (h ht)
  refine sum_le_of_injection (wt_nonneg hw) (fun R => T ∪ R) ?_ ?_ ?_
  · intro R hR
    rw [mem_block]
    ext e
    simp only [mem_inter, mem_union]
    exact ⟨fun h' => h'.1.resolve_right (fun hr =>
      (mem_sdiff.mp (mem_powerset.mp hR hr)).2 h'.2), fun ht => ⟨Or.inl ht, h ht⟩⟩
  · intro R hR S hS heq
    have recover (R) (hr : R ∈ (univ \ U).powerset) : (T ∪ R) \ T = R := by
      ext e
      simp only [mem_union, mem_sdiff]
      have : e ∈ R → e ∉ T := fun he => disjoint_right.mp (hdis R hr) he
      tauto
    exact (recover R hR).symm.trans ((congrArg (fun Z => Z \ T) heq).trans (recover S hS))
  · intro R hR
    exact (prod_union (hdis R hR)).symm.le

end Blocks

end Chvatal.Thinning
