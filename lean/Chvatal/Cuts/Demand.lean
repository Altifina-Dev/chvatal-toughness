import Chvatal.Cuts.External

/-! # Edge demand at one scale of the leaf problem -/

namespace Chvatal.Cuts

open SimpleGraph Finset
open scoped Classical

variable {V I : Type*} [Finite V] {G : SimpleGraph V} {U : I → Set V}
    {d c h t : ℝ} {r M : ℕ}

def Supply (G : SimpleGraph V) (r : ℕ) (t : ℝ) :=
  0 < t ∧ 100*t ≤ 1 ∧
  ∀ Y : Set V, Small G id r Y → 100*t*Y.ncard ≤ (neighbors G Y \ Y).ncard

noncomputable def demand (t : ℝ) (W : Set V) := ⌊t * W.ncard⌋₊

omit [Finite V] in
lemma demand_le (ht : 0 < t) (h1 : 100*t ≤ 1) (W : Set V) :
    demand t W ≤ W.ncard := by
  have hh : (demand t W : ℝ) ≤ W.ncard := calc
    _ ≤ t * W.ncard := Nat.floor_le (by positivity)
    _ ≤ 1 * (W.ncard : ℝ) := by gcongr; linarith
    _ = _ := one_mul _
  exact_mod_cast hh

theorem supply (hg : Power G d c) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hr : 0 < r) (hh : 0 < h) (hh' : 200*h*(1+2*|c|) ≤ 1) :
    Supply G r (h/(r:ℝ)^(1-d)) := by
  have hR : 1 ≤ (r:ℝ)^(1-d) :=
    Real.one_le_rpow (by exact_mod_cast hr) (by linarith)
  have hR' : 0 < (r:ℝ)^(1-d) := by linarith
  refine ⟨by positivity,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hR']
    nlinarith [mul_nonneg hh.le (abs_nonneg c)]
  intro Y hy
  have he := power_expansion hg hd' (M := 2*r) (δ := 1/2)
    (by positivity) (by norm_num) (by norm_num) Y fun C ↦ by
      have hc := hy (liftPart C) (part_sub C) (part_connected C)
      rw [Set.image_id,part_card] at hc
      have h₂ : 2 * (C.supp.ncard:ℝ) ≤ Nat.card V := by exact_mod_cast hc.2
      exact ⟨by exact_mod_cast hc.1,by linarith⟩
  have htwo : (2:ℝ)^(1-d) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1-d ≤ 1 by linarith)
  have hk : 1 + c * (2*(r:ℝ))^(1-d) ≤ (1+2*|c|)*(r:ℝ)^(1-d) := calc
    _ ≤ (r:ℝ)^(1-d) + |c| * (2*(r:ℝ))^(1-d) := by gcongr; exact le_abs_self _
    _ ≤ (r:ℝ)^(1-d) + |c| * (2*(r:ℝ)^(1-d)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg r)]
      gcongr
    _ = _ := by ring
  have he' := he.trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
  calc
    _ = 200*h / (r:ℝ)^(1-d) * (1/2 * Y.ncard) := by ring
    _ ≤ 200*h / (r:ℝ)^(1-d) * ((1+2*|c|)*(r:ℝ)^(1-d) *
          (neighbors G Y \ Y).ncard) := by gcongr
    _ = 200*h*(1+2*|c|) * (neighbors G Y \ Y).ncard := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hh'

theorem allocation [Finite I] (hs : Supply G r t)
    (hw : ∀ i, Weak G id r (demand t (U i)) (U i))
    (hm : ∀ v, {i | v ∈ U i}.ncard ≤ M) :
    Nonempty (Outside.Selection G U (fun i ↦ demand t (U i)) 1 M) := by
  choose C _ hc he using hw
  have hd : Outside.Data G U C (fun i ↦ demand t (U i)) 1 t := by
    refine ⟨hs.1,le_rfl,by simpa using hs.2.1,?_,?_,?_⟩
    · exact fun i ↦ Nat.floor_le (mul_nonneg hs.1.le (Nat.cast_nonneg _))
    · intro i
      simpa only [one_mul] using hc i
    · exact fun Y hp ↦ hs.2.2 Y (small_of_pieces he hp)
  simpa only [one_mul] using Outside.assign hd hm

end Chvatal.Cuts
