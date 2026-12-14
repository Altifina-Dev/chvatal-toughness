import Chvatal.Cuts.Merge
import Chvatal.Groups.Stages

/-! # The initial groups fit the counting bound for all stages -/

namespace Chvatal.Cuts

open SimpleGraph Finset Groups
open scoped Classical

variable {V : Type*} [Finite V] {T : SimpleGraph V} {U : Set V}
    {r a J : ℕ} {K : ℝ} {F : Family V} {R : Lists V}

omit [Finite V] in
lemma Bounded.size (h : Bounded T r U) (hc : (T.induce U).Connected) :
    U.ncard ≤ 2*r := by
  obtain ⟨v⟩ := hc.nonempty
  let C := (T.induce U).connectedComponentMk v
  have he : C.supp = Set.univ := by
    refine Set.eq_univ_of_forall (fun x ↦ ?_)
    exact (C.mem_supp_iff x).mpr (ConnectedComponent.sound (hc x v))
  have hh := (h C).1
  rwa [he,Set.ncard_univ,Nat.card_coe_set_eq] at hh

lemma seed_count (hr : 0 < r) (hf : Generated T r J F R) (a : ℕ) (v : V) :
    #{U ∈ through F a v | ¬ ∃ b, Merged F R J a b U} ≤ 2 * (4*r)^a := by
  let _ : NeZero (4*r) := ⟨by omega⟩
  apply initial_bound (G := T) _ v
  intro U hu
  obtain ⟨hu,hn⟩ := mem_filter.mp hu
  obtain ⟨hu,hv⟩ := mem_filter.mp hu
  obtain ⟨he,hc⟩ := (hf _ _).mp hu
  have hc' := hc.resolve_right hn
  refine ⟨hv,hc',by have := he.1.size hc'; omega,?_⟩
  rw [outside_eq,← he.2.2]
  exact Set.ncard_image_le

lemma seed_cap (hr : 0 < r) (ha : 0 < a) (hk : 10^10 * (r:ℝ) ≤ K) :
    2 * (4*(r:ℝ))^a ≤ cap K a / 2 := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hk' : 1 ≤ K := by linarith
  have he : (a:ℝ) ≤ 2^a := by exact_mod_cast (Nat.lt_two_pow_self (n := a)).le
  have h4 : (4:ℝ) ≤ 4^a := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) ha
  rw [cap_eq (by linarith) ha,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  calc
    _ = 4 * (4*(r:ℝ))^a * (a:ℝ)^12 := by ring
    _ ≤ 4^a * (4*(r:ℝ))^a * ((2:ℝ)^a)^12 := by gcongr
    _ = (4 * (4*(r:ℝ)) * 2^12)^a := by
      rw [← mul_pow,← pow_mul, Nat.mul_comm a 12, pow_mul, ← mul_pow]
    _ ≤ K^a := by gcongr; linarith
    _ ≤ K^(2*a-1) := pow_le_pow_right₀ hk' (by omega)

lemma seeds (hr : 0 < r) (hk : 10^10 * (r:ℝ) ≤ K) (hf : Generated T r J F R)
    (a : ℕ) (ha : 0 < a) (v : V) :
    (#{U ∈ through F a v | ¬ ∃ b, Merged F R J a b U} : ℝ) ≤ cap K a / 2 := by
  apply le_trans _ (seed_cap hr ha hk)
  exact_mod_cast seed_count hr hf a v

end Chvatal.Cuts
