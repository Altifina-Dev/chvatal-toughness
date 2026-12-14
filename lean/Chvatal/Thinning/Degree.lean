import Chvatal.Thinning.Dense

/-!
# Counting large stars

After fixing one edge there are at most two choices of center. The
remaining edges lie in the incidence set of this center. Scaling all
weights in that set by the exponential of one half bounds the sum over
all large subsets at once.
-/

noncomputable section

namespace Chvatal.Thinning.Frame

open Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (F : Frame E V) {w : E → ℝ} {D : ℝ}

/-- The degree violation to exclude. -/
def Star (D : ℝ) (W : Finset E) : Prop :=
  100 * D ≤ W.card ∧ ∃ v, W ⊆ F.incident v

private theorem fixed_vertex {v : V} (hw : ∀ e, 0 ≤ w e) (hd : 1 ≤ D)
    (hi : ∑ e ∈ F.incident v, w e ≤ 2 * D)
    (e : E) (s : Finset (Finset E))
    (hs : ∀ W ∈ s, e ∈ W ∧ W ⊆ F.incident v ∧ 100 * D ≤ W.card) :
    ∑ W ∈ s, wt w W ≤ w e / 32 := by
  let c := Real.exp (1 / 2)
  have hc : 0 < c := Real.exp_pos _
  have hc' : c ≤ 2 := by
    have hh := Real.add_one_le_exp (-(1 / 2))
    rw [Real.exp_neg] at hh
    change -(1 / 2 : ℝ) + 1 ≤ c⁻¹ at hh
    have hh' := mul_le_mul_of_nonneg_right hh hc.le
    rw [inv_mul_cancel₀ hc.ne'] at hh'
    linarith
  let p := fun W : Finset E => W.erase e
  have hp (W) (hW : W ∈ s) : p W ⊆ F.incident v :=
    (erase_subset _ _).trans (hs W hW).2.1
  have hinj : Set.InjOn p s := by
    intro W hW U hU h
    exact (insert_erase (hs W hW).1).symm.trans
      ((congrArg (insert e) h).trans (insert_erase (hs U hU).1))
  have hgain (W) (hW : W ∈ s) : Real.exp (99 * D / 2) ≤ c ^ (p W).card := by
    have hcard : ((p W).card : ℝ) + 1 = W.card := by
      exact_mod_cast card_erase_add_one (hs W hW).1
    unfold c
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith [(hs W hW).2.2]
  have hsc := scaled_sum_le hw _ s p hp hinj hc.le hgain
  have hh : 32 * Real.exp (c * ∑ e ∈ F.incident v, w e) ≤ Real.exp (99 * D / 2) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (show (32 : ℝ) ≤ Real.exp 31 by linarith [Real.add_one_le_exp 31])
      (Real.exp_pos _).le) ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hi hc.le
    nlinarith
  have he : 32 * ∑ W ∈ s, wt w (p W) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (99 * D / 2))
    rw [mul_one, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hsc (by norm_num : (0 : ℝ) ≤ 32)).trans hh
  have hsum : ∑ W ∈ s, wt w W = (∑ W ∈ s, wt w (p W)) * w e := by
    rw [sum_mul]
    exact sum_congr rfl fun W hW => (prod_erase_mul _ _ (hs W hW).1).symm
  rw [hsum]
  nlinarith [mul_le_mul_of_nonneg_right he (hw e)]

private theorem fixed_edge (hw : ∀ e, 0 ≤ w e) (hd : 1 ≤ D)
    (hi : ∀ v, ∑ e ∈ F.incident v, w e ≤ 2 * D)
    (e : E) (s : Finset (Finset E))
    (hs : ∀ W ∈ s, e ∈ W ∧ F.Star D W) :
    ∑ W ∈ s, wt w W ≤ w e / 16 := by
  let L : Finset V := {F.left e, F.right e}
  let C := fun v => s.filter fun W => W ⊆ F.incident v
  have hh (W) (hW : W ∈ s) : ∃ v ∈ L, W ∈ C v := by
    obtain ⟨he, _, v, hv⟩ := hs W hW
    refine ⟨v, ?_, mem_filter.mpr ⟨hW, hv⟩⟩
    simpa [L, eq_comm] using F.mem_incident.mp (hv he)
  have hc (v) : ∑ W ∈ C v, wt w W ≤ w e / 32 := by
    refine F.fixed_vertex hw hd (hi v) e _ ?_
    intro W hW
    obtain ⟨hW', hv⟩ := mem_filter.mp hW
    exact ⟨(hs W hW').1, hv, (hs W hW').2.1⟩
  have hl : (L.card : ℝ) ≤ 2 := by
    have h : L.card ≤ 2 := (card_insert_le _ _).trans (by simp)
    exact_mod_cast h
  refine (sum_covered C (wt_nonneg hw) hh).trans ?_
  refine (L.sum_le_card_nsmul _ (w e / 32) (fun v _ => hc v)).trans ?_
  rw [nsmul_eq_mul]
  nlinarith [hw e]

/-- Sum over all large stars using an outcome of the fixed trial. -/
theorem star_weight (hw : ∀ e, 0 ≤ w e) (hd : 1 ≤ D)
    (hi : ∀ v, ∑ e ∈ F.incident v, w e ≤ 2 * D)
    (trial : Finset E) (ht : ∑ e ∈ trial, w e ≤ 2)
    (s : Finset (Finset E))
    (hs : ∀ W ∈ s, F.Star D W ∧ ∃ e ∈ trial, e ∈ W) :
    ∑ W ∈ s, wt w W ≤ 1 / 8 := by
  let C := fun e => s.filter fun W => e ∈ W
  have hh (W) (hW : W ∈ s) : ∃ e ∈ trial, W ∈ C e := by
    obtain ⟨e, he, he'⟩ := (hs W hW).2
    exact ⟨e, he, mem_filter.mpr ⟨hW, he'⟩⟩
  refine (sum_covered C (wt_nonneg hw) hh).trans ?_
  have hc (e) : ∑ W ∈ C e, wt w W ≤ w e / 16 := by
    refine F.fixed_edge hw hd hi e _ ?_
    intro W hW
    obtain ⟨hW', he⟩ := mem_filter.mp hW
    exact ⟨he, (hs W hW').1⟩
  refine (sum_le_sum (s := trial) fun e _ => hc e).trans ?_
  simp only [div_eq_mul_inv, ← sum_mul]
  linarith

end Chvatal.Thinning.Frame
