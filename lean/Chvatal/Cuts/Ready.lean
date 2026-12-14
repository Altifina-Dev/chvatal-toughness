import Chvatal.Cuts.CellTransfer
import Chvatal.Cuts.Growth

/-! # The cell inequalities hold uniformly at large cell sizes -/

namespace Chvatal.Cuts

open Filter

variable {B Δ P J b : ℕ} {D h c κ p : ℝ}

lemma auxiliary (hb : P*B+1 ≤ b) : spread P B b ≤ b^2 := by
  unfold spread
  have hh : 1 ≤ b := by omega
  calc
    _ ≤ b + P*(B*b) := Nat.add_le_add_right hh _
    _ = (P*B+1)*b := by ring
    _ ≤ b*b := Nat.mul_le_mul_right _ hb
    _ = _ := (sq _).symm

lemma enough_space (hj : 0 < J) (hb : 10^10*2*J ≤ b) (haux : spread P B b ≤ b^2) :
    (10:ℝ)^10 ≤ (b:ℝ)^6 ∧ (10:ℝ)^10*2*(spread P B b:ℝ)^2*J ≤ (b:ℝ)^6 := by
  have hb' : (10:ℝ)^10*2*J ≤ (b:ℝ) := by exact_mod_cast hb
  have hj' : (1:ℝ) ≤ J := by exact_mod_cast hj
  have h₁ : (1:ℝ) ≤ b := by linarith
  have h₂ : (spread P B b:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast haux
  refine ⟨le_trans (by linarith : (10:ℝ)^10 ≤ (b:ℝ)) (by simpa using pow_le_pow_right₀ h₁ (by decide : 1 ≤ 6)),?_⟩
  calc
    _ = (10:ℝ)^10*2*J*(spread P B b:ℝ)^2 := by ring
    _ ≤ (b:ℝ)*((b:ℝ)^2)^2 := by gcongr
    _ = (b:ℝ)^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)

lemma eventually_cast (x : ℝ) : ∀ᶠ b : ℕ in atTop, x ≤ (b:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt x
  exact (eventually_ge_atTop k).mono (fun _ hb ↦ hk.le.trans (Nat.cast_le.mpr hb))

theorem Target.ready (z : Target B Δ P J h D) (hB : 0 < B) (hk : 0 < κ) (c : ℝ) :
    ∀ᶠ b : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ 1 → κ ≤ p^2*(b:ℝ)^(1/5:ℝ) →
      Ready B Δ P J b D h (p^2/800000) c (p^2/2) := by
  have hd := z.cutoff
  have hh := z.height
  have hp : 0 < P := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) z.capacity)
  have ht := logarithmic hk (show (0:ℝ) < 1 by norm_num) 48 (show (0:ℝ) ≤ 0 by norm_num)
  have hl := logarithmic hk (show (0:ℝ) < 1/800000 by norm_num)
    (4*P*Real.log (24*B)) (show (0:ℝ) ≤ 4*P by positivity)
  have hg := logarithmic hk (show (0:ℝ) < D/800000 by positivity)
    (Real.log 32 + 80) (show (0:ℝ) ≤ 15 by norm_num)
  filter_upwards [eventually_ge_atTop (2*B),eventually_ge_atTop (P*B+1),
    eventually_ge_atTop (10^10*2*J),eventually_cast (1/D),
    eventually_cast (100*h*(2*B)*(1+2*B*|c|)),ht,hl,hg]
    with b hb hb' hJ hd' hc ht' hl' hg'
  intro p hpos hle hκ
  have hb₀ : 0 < b := by omega
  have haux := auxiliary hb'
  obtain ⟨hseeds,hstages⟩ := enough_space z.merge hJ haux
  have hmin : 1 ≤ D*b := by rw [mul_comm]; exact (div_le_iff₀ hd).mp hd'
  refine ⟨z,⟨hb₀,hB,hp,by positivity,hmin,haux,?_,?_⟩,hb,hc,hseeds,hstages,
    by positivity,by nlinarith,?_⟩
  · rw [Real.log_mul (by positivity) (by positivity)]
    linarith only [hl' p hκ]
  · unfold cellFactor
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    push_cast
    linarith only [hg' p hκ]
  · have hh' : 48 ≤ p^2*(b:ℝ) := by simpa using ht' p hκ
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith

end Chvatal.Cuts
