import Chvatal.Cells.Weights

/-!
# Centers for the cell trees in Section 8.4

The chosen centers are separated, cover the marks, and have controlled
total shallow weight in every prescribed ball. The small inner balls have
at least s vertices and the outer depth left beyond the shallow radius
allows at most s to the power 0.055 descendants.
-/

noncomputable section

namespace Chvatal.Cells

open Finset SimpleGraph
open scoped Classical

def scale (d s : ℕ) : ℝ := Real.log ((s : ℝ) ^ 5) / Real.log d

def nearRadius (d s : ℕ) : ℕ := ⌊0.45 * scale d s⌋₊

def coverRadius (d s : ℕ) : ℕ := ⌈1.001 * scale d s⌉₊

def shallowRadius (d s : ℕ) : ℕ := ⌊0.9901 * scale d s⌋₊

variable {d s : ℕ}

theorem scale_eq (hd : 1 < d) (hs : 1 ≤ s) :
    (d : ℝ) ^ scale d s = (s : ℝ) ^ 5 := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hp := zero_lt_one.trans_le hs'
  rw [scale, Real.rpow_def_of_pos (zero_lt_one.trans hd'),
    mul_div_cancel₀ _ (Real.log_pos hd').ne', Real.exp_log (by positivity)]

theorem centers_scale (hd : 1 < d) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → 1 ≤ (s : ℝ) ∧
      1000000 ≤ (s : ℝ) ^ (0.0001 : ℝ) ∧
      (d : ℝ) + 1 ≤ (s : ℝ) ^ (0.045 : ℝ) ∧ 1000000 ≤ scale d s := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  let c := max (1000000 : ℝ) (d + 1)
  have hc : 0 ≤ c := le_trans (by norm_num : (0 : ℝ) ≤ 1000000) (le_max_left _ _)
  obtain ⟨n, hn⟩ := exists_nat_ge (c ^ (0.0001 : ℝ)⁻¹)
  obtain ⟨m, hm⟩ := exists_nat_ge ((d : ℝ) ^ (1000000 : ℝ))
  refine ⟨max 1 (max n m), fun s hs => ?_⟩
  obtain ⟨hs₁, hs₂⟩ := max_le_iff.mp hs
  obtain ⟨hn', hm'⟩ := max_le_iff.mp hs₂
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs₁
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hc _) (hn.trans (Nat.cast_le.mpr hn'))
    (show (0 : ℝ) ≤ 0.0001 by norm_num)
  rw [Real.rpow_inv_rpow hc (by norm_num)] at hh
  refine ⟨hs', (le_max_left _ _).trans hh, ((le_max_right _ _).trans hh).trans
    (Real.rpow_le_rpow_of_exponent_le hs' (by norm_num)), ?_⟩
  apply (Real.rpow_le_rpow_left_iff hd').mp
  rw [scale_eq hd hs₁]
  exact (hm.trans (Nat.cast_le.mpr hm')).trans (le_self_pow₀ hs' (by decide))

theorem scale_mul (hd : 1 < d) (hs : 1 ≤ s) (x : ℝ) :
    (d : ℝ) ^ (scale d s * (x / 5)) = (s : ℝ) ^ x := by
  rw [Real.rpow_mul (by positivity), scale_eq hd hs,
    ← Real.rpow_natCast_mul (by positivity)]
  congr 1
  push_cast
  ring

namespace Links

variable {V I : Type*} [Fintype V] {G : SimpleGraph V} {R Z : Set V} (L : Links G R Z d)

/-- The properties of the centers used to construct the rooted trees. -/
structure Centers (s : ℕ) (B : I → Finset V) where
  chosen : Finset R
  separated : ∀ x ∈ chosen, ∀ y ∈ chosen, y ∈ L.ball x (nearRadius d s) → x = y
  covers : ∀ y, ∃ x ∈ L.ball y (coverRadius d s), x ∈ chosen
  shallow_bound : ∀ i, ∑ y ∈ L.shallow (shallowRadius d s) chosen, L.markWeight (B i) y ≤
    (s : ℝ) ^ (19.97 : ℝ)
  inner : ∀ x, s ≤ (L.ball x (nearRadius d s / 2)).card
  outer : ∀ x, ((L.ball x (coverRadius d s - shallowRadius d s)).card : ℝ) ≤
    (s : ℝ) ^ (0.055 : ℝ)
  depth : (coverRadius d s : ℝ) ≤ 1.002 * scale d s

theorem centers [Fintype I] (hd : 1 < d)
    (hD : (D₀ d : ℝ) + 1 ≤ (d : ℝ) ^ (1.00001 : ℝ)) (hdis : Disjoint R Z)
    (hs : 1 ≤ (s : ℝ)) (h : 1000000 ≤ (s : ℝ) ^ (0.0001 : ℝ))
    (hd' : (d : ℝ) + 1 ≤ (s : ℝ) ^ (0.045 : ℝ)) (ht : 1000000 ≤ scale d s)
    (hdeg : ∀ v, (L.incident v).card ≤ D₀ d)
    (hsmall : ∀ X : Finset R, X.card ≤ s ^ 10 →
      ((L.internal X).card : ℝ) ≤ (d : ℝ) ^ (0.00001 : ℝ) * X.card)
    (B : I → Finset V) (hb : ∀ i, ((B i).card : ℝ) ≤ (s : ℝ) ^ (20 : ℝ))
    (hb' : ∀ v, ((univ.filter fun i => v ∈ B i).card : ℝ) ≤ (s : ℝ) ^ (20 : ℝ)) :
    Nonempty (L.Centers s B) := by
  have hd₁ : 1 ≤ d := hd.le
  have hs₁ : 1 ≤ s := by exact_mod_cast hs
  have hd₂ : 1 ≤ (d : ℝ) := by exact_mod_cast hd₁
  have ht' : 0 ≤ scale d s := by linarith
  have h₀ : (nearRadius d s : ℝ) ≤ 0.45 * scale d s := Nat.floor_le (by positivity)
  have h₀' : 0.45 * scale d s < (nearRadius d s : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₁ : 1.001 * scale d s ≤ (coverRadius d s : ℝ) := Nat.le_ceil _
  have h₁' : (coverRadius d s : ℝ) < 1.001 * scale d s + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h₂ : (shallowRadius d s : ℝ) ≤ 0.9901 * scale d s := Nat.floor_le (by positivity)
  have h₂' : 0.9901 * scale d s < (shallowRadius d s : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu {n : ℕ} (hn : (n : ℝ) ≤ 1.002 * scale d s)
      {t : ℝ} (ht : 1.00001 * (n : ℝ) ≤ scale d s * (t / 5)) (x) :
      ((L.ball x n).card : ℝ) ≤ (s : ℝ) ^ t := by
    refine (L.growth hd₁ hD hdeg hsmall x n (scale_eq hd hs₁) hn).2.trans ?_
    rw [← scale_mul hd hs₁]
    exact Real.rpow_le_rpow_of_exponent_le hd₂ ht
  have hl {n : ℕ} (hn : (n : ℝ) ≤ 1.002 * scale d s)
      {t : ℝ} (ht : scale d s * (t / 5) ≤ 0.99997 * (n : ℝ)) (x) :
      (s : ℝ) ^ t ≤ ((L.ball x n).card : ℝ) := by
    refine le_trans ?_ (L.growth hd₁ hD hdeg hsmall x n (scale_eq hd hs₁) hn).1
    rw [← scale_mul hd hs₁]
    exact Real.rpow_le_rpow_of_exponent_le hd₂ ht
  have hr : (coverRadius d s : ℝ) ≤ 1.002 * scale d s := by linarith
  obtain ⟨C, hc, he, hw⟩ := L.centers_of_growth hdis hs h hd' B hb hb'
    (j₀ := nearRadius d s) (j₁ := coverRadius d s) (j₂ := shallowRadius d s)
    (hu (by linarith) (by linarith)) (hl hr (by linarith)) (hu hr (by linarith))
    (hu (by linarith) (by linarith))
  refine ⟨C, hc, he, hw, ?_, ?_, hr⟩
  · intro x
    have hu₀ : ((nearRadius d s / 2 : ℕ) : ℝ) ≤ nearRadius d s :=
      Nat.cast_le.mpr (Nat.div_le_self _ _)
    have hl₀ : (nearRadius d s : ℝ) ≤ 2 * ((nearRadius d s / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show nearRadius d s ≤ 2 * (nearRadius d s / 2) + 1 by omega)
    have hh := hl (n := nearRadius d s / 2) (t := 1) (by linarith) (by linarith) x
    rw [Real.rpow_one] at hh
    exact_mod_cast hh
  · have hle : shallowRadius d s ≤ coverRadius d s := by
      exact Nat.cast_le (α := ℝ) |>.mp (by linarith)
    apply hu
    · rw [Nat.cast_sub hle]
      linarith
    · rw [Nat.cast_sub hle]
      linarith

end Links

end Chvatal.Cells
