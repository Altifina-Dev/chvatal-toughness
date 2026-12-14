import Chvatal.Covers.Short
import Chvatal.LocalHall.QuotaScale
import Chvatal.LocalHall.Shorten

/-!
# The short cover lemma of Section 6.1

The upper limit on the tested sizes need only dominate a power of u.
The exponent is fixed once the number of offers t has been chosen.
The threshold for u is uniform in the degree parameter f.
-/

namespace Chvatal

open Filter LocalHall

universe v

theorem short_quota {β : ℝ} (hb : 0 < β) :
    ∀ᶠ t : ℕ in atTop, ∃ C : ℕ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ u₀ : ℕ,
      ∀ {γ : ℝ} {f u M : ℕ}, γ ≤ γ₀ → 0 < f → u₀ ≤ u → u^C ≤ M →
        ShortQuota.{v} β γ t f u M := by
  obtain ⟨t₀,ht₀⟩ := Rotations.tuning hb
  filter_upwards [eventually_ge_atTop t₀] with t ht
  obtain ⟨γ₀,hγ,hc⟩ := ht₀ t ht
  obtain ⟨C,h⟩ := quota_scale t
  obtain ⟨u₀,hu⟩ := eventually_atTop.1 (h.and opening.{v})
  refine ⟨C,γ₀,hγ,u₀,?_⟩
  intro γ f u M hγ' hf hu' hM
  obtain ⟨c⟩ := hc γ hγ'
  obtain ⟨⟨N,ha,hk,hn,hs,hm⟩,ho⟩ := hu u hu'
  exact Covers.finite_quota c hf ho ha hk hn hs (hm.trans hM)

end Chvatal
