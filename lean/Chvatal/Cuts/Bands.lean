import Chvatal.Cuts.Power
import Mathlib.Data.Nat.Log

/-!
# Summing bounds for components at dyadic scales

A single exponent e' dominates all three terms in the label count.
The strict inequality e' < 1 − d then gives one geometric series.
-/

namespace Chvatal.Cuts

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Finite V] {G : SimpleGraph V} {d e L : ℝ}

def band (B : Set G.ConnectedComponent) (n : ℕ) :=
  {C ∈ B | Nat.log 2 C.supp.ncard = n}

omit [Finite V] in
theorem order_range {B : Set G.ConnectedComponent} {n : ℕ}
    {C : G.ConnectedComponent} (hc : C ∈ band B n) (hp : C.supp.ncard ≠ 0) :
    2^n ≤ C.supp.ncard ∧ C.supp.ncard < 2 * 2^n := by
  rw [← hc.2, mul_comm, ← pow_succ]
  exact ⟨Nat.pow_log_le_self _ hp,Nat.lt_pow_succ_log_self (by decide) _⟩

private lemma geo {x : ℝ} (hx : 0 ≤ x) (h : x < 1) (k : ℕ) :
    ∑ i ∈ range k, x^i ≤ 1 / (1-x) := by
  have he : (∑ i ∈ range k, x^i) * (1-x) = 1 - x^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [le_div_iff₀ (by linarith), he]
  exact sub_le_self _ (pow_nonneg hx k)

lemma one_band (hd : d ≤ 1) (B : Set G.ConnectedComponent) (n : ℕ) :
    ∑ C ∈ B.toFinite.toFinset with Nat.log 2 C.supp.ncard = n, (C.supp.ncard : ℝ)^d ≤
      ((together (band B n)).ncard : ℝ) * ((2 : ℝ)^n)^(d-1) := by
  have he : {C ∈ B.toFinite.toFinset | Nat.log 2 C.supp.ncard = n} =
      (band B n).toFinite.toFinset := by
    ext C
    simp [band]
  rw [he,card_together, Nat.cast_sum,sum_mul]
  refine sum_le_sum fun C hc ↦ ?_
  have hp := (Set.ncard_pos (s := C.supp)).mpr C.nonempty_supp
  have hc' : C ∈ band B n := by simpa using hc
  have hl : (2 : ℝ)^n ≤ C.supp.ncard := by exact_mod_cast (order_range hc' hp.ne').1
  have hu := Real.rpow_le_rpow_of_nonpos (by positivity) hl (sub_nonpos.mpr hd)
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  have hv : (0 : ℝ) < C.supp.ncard := by exact_mod_cast hp
  rw [Real.rpow_sub hv, Real.rpow_one, mul_div_cancel₀ _ hv.ne']

theorem power_of_bands (hd : d ≤ 1) (he : e < 1-d) (hl : 0 ≤ L)
    (h : ∀ S : Set V, ∃ B : Set (G.induce Sᶜ).ConnectedComponent,
      ExceptLargest B ∧ ∀ n : ℕ, ((together (band B n)).ncard : ℝ) ≤
        L * ((2 : ℝ)^n)^e * S.ncard) :
    Power G d (L / (1 - 2^(e + (d-1)))) := by
  intro S
  obtain ⟨B,hb,hs⟩ := h S
  refine ⟨B,hb,?_⟩
  let k := Nat.card ↥(Sᶜ) + 1
  let x := (2 : ℝ)^(e + (d-1))
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hm : ∀ C ∈ B.toFinite.toFinset, Nat.log 2 C.supp.ncard ∈ range k :=
    fun C _ ↦ mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.log_le_self _ _).trans (Set.ncard_le_card C.supp)))
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans (b := ∑ i ∈ range k, (L * S.ncard) * x^i)
  · refine sum_le_sum fun i _ ↦ (one_band hd B i).trans ?_
    apply (mul_le_mul_of_nonneg_right (hs i) (by positivity)).trans
    unfold x
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm (e + (d-1)),
      Real.rpow_natCast_mul (by norm_num), Real.rpow_add (by positivity)]
    exact le_of_eq (by ring)
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (geo hx hx' k) (by positivity)).trans_eq (by unfold x; ring)

end Chvatal.Cuts
