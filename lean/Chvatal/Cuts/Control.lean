import Chvatal.Cuts.Collect

/-! # What remains of one group after the tests are passed -/

namespace Chvatal.Cuts

open SimpleGraph Finset Join.Sample Groups
open scoped Classical

variable {V : Type*} {r a L : ℕ} {D h e θ : ℝ} {U : Set V}

noncomputable def rate (h e : ℝ) (r : ℕ) := h/(r:ℝ)^e

lemma short_group (hh : 0 < h) (hd : 1 ≤ D) (hr : 0 < r) (ha : 0 < a)
    (hj : (demand (rate h e r) U : ℝ) < threshold D r a) :
    (U.ncard:ℝ) ≤ 2*D/h * (r:ℝ)^(e+1/8) * a := by
  have ht := Nat.lt_floor_add_one (rate h e r * U.ncard)
  have he := threshold_lower hr ha (by linarith : 0 ≤ D)
  have hw : rate h e r * U.ncard ≤ 2 * threshold D r a := by
    change rate h e r * U.ncard < (demand (rate h e r) U : ℝ) + 1 at ht
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < rate h e r by unfold rate; positivity)
  apply hw.trans_eq
  unfold threshold rate
  rw [Real.rpow_add (by positivity)]
  field_simp

lemma long_group (hh : 0 < h) (hθ : 0 < θ) (hr : 0 < r)
    (hj : 0 < demand (rate h e r) U) {m : ℕ}
    (hm : θ * demand (rate h e r) U ≤ (m:ℝ)) :
    (U.ncard:ℝ) ≤ 2/(h*θ) * (r:ℝ)^(e+1/8) * m := by
  have ht : rate h e r * U.ncard < (demand (rate h e r) U : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hj' : 1 ≤ (demand (rate h e r) U : ℝ) := by exact_mod_cast hj
  have hw : rate h e r * U.ncard ≤ 2 * demand (rate h e r) U := by linarith
  have hv : (r:ℝ)^e ≤ (r:ℝ)^(e+1/8) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) (by linarith)
  calc
    _ ≤ 2/(h*θ) * (r:ℝ)^e * m := by
      apply le_of_mul_le_mul_left _ (show 0 < θ * rate h e r by unfold rate; positivity)
      calc
        _ = θ * (rate h e r * U.ncard) := mul_assoc _ _ _
        _ ≤ θ * (2 * demand (rate h e r) U) := mul_le_mul_of_nonneg_left hw hθ.le
        _ ≤ 2 * (m:ℝ) := by linarith
        _ = _ := by unfold rate; field_simp
    _ ≤ _ := by gcongr

variable [DecidableEq V] {G T H : SimpleGraph V} {A : Finset V}
    {F : Family V} {R : Lists V} {B : ℕ → Set V → Tests V}

theorem Plan.protected (p : Plan G T r L (rate h e r) θ F R B)
    (hh : 0 < h) (hd : 1 ≤ D) (hr : 0 < r) (hθ : 0 < θ)
    (hle : T ≤ H) (hpr : Preserves G H A)
    (hs : ∀ a, ∀ M ∈ collect F B D r a, θ * M.card ≤ ((retain M A).card:ℝ)) :
    Protected T H r r (2*D/h * (r:ℝ)^(e+1/8)) (2/(h*θ) * (r:ℝ)^(e+1/8)) := by
  refine ⟨F,R,p.generated,p.contain,?_⟩
  intro Z Y hy U hu hf
  have ha := ((p.generated _ _).mp hf).1.2.1
  by_cases hj : (demand (rate h e r) U : ℝ) < threshold D r (cost T U)
  · exact Or.inl (short_group hh hd hr ha hj)
  have hk : 1 ≤ (demand (rate h e r) U:ℝ) :=
    hd.trans ((threshold_lower hr ha (by linarith : 0 ≤ D)).trans (le_of_not_gt hj))
  have hk' : 0 < demand (rate h e r) U := by exact_mod_cast hk
  apply Or.inr
  apply long_group hh hθ hr hk'
  have ht := p.tests _ _ hf
  refine ht.effect hk' A H hle hpr (fun M hm ↦ hs _ M (mem_collect.mpr
    ⟨⟨U,hf,hm⟩,?_⟩)) Z Y hy hu
  rw [(ht.good _ hm).size]
  exact le_of_not_gt hj

end Chvatal.Cuts
