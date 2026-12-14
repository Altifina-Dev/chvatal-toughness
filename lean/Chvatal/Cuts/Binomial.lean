import Chvatal.Cuts.Avoid

/-! # Cost of avoiding small sets of labels -/

namespace Chvatal.Cuts

open Groups

variable {b B P l : ℕ} {ζ : ℝ}

lemma slots_le (P l : ℕ) : 8*P*slots P l ≤ l := Nat.mul_div_le _ _

lemma slots_upper (hp : 0 < P) (l : ℕ) : l < 8*P*(slots P l + 1) := by
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 8*P)).mp (Nat.lt_succ_self _)

lemma work (hp : 0 < P) (hj : 0 < slots P l) : l ≤ 16*P*slots P l := by
  apply (slots_upper hp l).le.trans
  calc
    _ ≤ 8*P*(2*slots P l) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

lemma binomial (hb : 0 < b) (hB : 0 < B) (hp : 0 < P)
    (hj : 0 < slots P l)
    (hc : 4*P*Real.log (24*B*b) ≤ ζ*b) :
    ((l.choose (avoidSize B b l)):ℝ) ≤ Real.exp (ζ * slots P l) := by
  let k := avoidSize B b l
  have hk : k ≠ 0 → (l:ℝ) ≤ k * (8*B*b:ℝ) := by
    intro hn
    have hu : l < (k+1)*(4*B*b) :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4*B*b)).mp (Nat.lt_succ_self _)
    have hl : l ≤ k*(8*B*b) := calc
      _ ≤ (2*k)*(4*B*b) := hu.le.trans (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
    exact_mod_cast hl
  have hu : 4*B*b*k ≤ l := Nat.mul_div_le _ _
  have hx : (b:ℝ) * k ≤ 4*P*(slots P l:ℝ) := by
    have h₁ : 4*b*k ≤ 4*B*b*k := by gcongr; exact Nat.le_mul_of_pos_right _ hB
    have h₂ : b*k ≤ 4*P*slots P l := by
      have hh := h₁.trans (hu.trans (work hp hj))
      nlinarith
    exact_mod_cast h₂
  have hq : (1:ℝ) ≤ 24*B*b := by exact_mod_cast (show 0 < 24*B*b by positivity)
  have he := choose_bound (by positivity : 0 ≤ (8*B*b:ℝ)) hk
  rw [show (3:ℝ)*(8*B*b) = 24*B*b by ring] at he
  apply he.trans
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (b:ℝ))
  have hs := mul_le_mul_of_nonneg_right hx (Real.log_nonneg hq)
  have ht := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) (slots P l))
  linarith

end Chvatal.Cuts
