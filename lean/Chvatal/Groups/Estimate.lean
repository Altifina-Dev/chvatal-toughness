import Chvatal.Groups.Merge
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.GCongr

/-! # The estimates for counting groups -/

namespace Chvatal.Groups

variable {J a b m : ℕ}

lemma Rule.le_three (h : Rule J a b m) (hj : 1 ≤ J) : a + m * b ≤ 3 * a := by
  have hb : b ≤ J * b ^ 3 :=
    (Nat.le_self_pow (by decide) b).trans (Nat.le_mul_of_pos_left _ hj)
  have he := Nat.mul_le_mul_left (m - 1) hb
  rw [← mul_assoc] at he
  have hmb : m * b = (m - 1) * b + b := by
    rw [← Nat.succ_mul, show (m - 1).succ = m by have := h.many; omega]
  have := h.lower
  have := h.smaller
  omega

lemma Rule.unique {c n : ℕ} (h : Rule J a b m) (h' : Rule J c b n)
    (he : a + m * b = c + n * b) : a = c ∧ m = n := by
  have aux {a c m n : ℕ} (ha : Rule J a b m) (hc : Rule J c b n)
      (e : a + m * b = c + n * b) (hlt : m < n) : False := by
    have h1 := (ha.upper.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right J
      (show m ≤ n - 1 by omega)))).trans_lt hc.lower
    have h2 := Nat.mul_le_mul_right b hlt.le
    omega
  have hm : m = n := le_antisymm (le_of_not_gt (aux h' h he.symm))
    (le_of_not_gt (aux h h' he))
  subst n
  exact ⟨by omega, rfl⟩

/-- A binomial estimate that also covers zero selected satellites. -/
theorem choose_bound {x : ℝ} {n k : ℕ} (hx : 0 ≤ x)
    (h : k ≠ 0 → (n : ℝ) ≤ k * x) :
    (n.choose k : ℝ) ≤ (3 * x) ^ k := by
  by_cases hk : k = 0
  · simp [hk]
  have hd : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  calc
    _ ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div _ _
    _ ≤ (k * x) ^ k / k.factorial := by gcongr; exact h hk
    _ = ((k : ℝ) ^ k / k.factorial) * x ^ k := by rw [mul_pow, div_mul_eq_mul_div]
    _ ≤ Real.exp k * x ^ k :=
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp k (by positivity) k) (by positivity)
    _ = Real.exp 1 ^ k * x ^ k := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := by
      rw [mul_pow]
      gcongr
      have he := Real.exp_le_two_add_div_two_sub (x := 1) (by norm_num) (by norm_num)
      norm_num at he
      exact he

/-- M at parameter r. Writing the exponent as 2r and including K
in the denominator avoids truncated subtraction. -/
noncomputable def cap (K : ℝ) (r : ℕ) := K ^ (2*r) / (K * (r : ℝ)^12)

lemma cap_nonneg {K : ℝ} (hK : 0 ≤ K) (r : ℕ) : 0 ≤ cap K r := by
  unfold cap
  positivity

lemma cap_eq {K : ℝ} (hK : 0 < K) {r : ℕ} (hr : 0 < r) :
    cap K r = K ^ (2*r-1) / (r : ℝ)^12 := by
  unfold cap
  rw [← div_div]
  congr 1
  rw [div_eq_iff hK.ne']
  rw [← pow_succ, Nat.sub_add_cancel (by omega)]

private lemma ratio_small {K L : ℝ} (hK : 0 < K) (hL : 0 ≤ L)
    (hKL : 10^10 * L ≤ K) (hb : 0 < b) (hm : 0 < m) :
    2 * 3^12 * (6 * L / (K * (b : ℝ)^9))^m ≤ (1 : ℝ) / (4 * (b : ℝ)^2) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hs : (b : ℝ)^2 ≤ (b : ℝ)^9 := pow_le_pow_right₀ hb' (by decide)
  have he : 6 * L / (K * (b : ℝ)^9) ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact (show 6 * L ≤ K by linarith).trans
      (le_mul_of_one_le_right hK.le (one_le_pow₀ hb'))
  have hp := pow_le_of_le_one (show 0 ≤ 6 * L / (K * (b : ℝ)^9) by positivity) he hm.ne'
  apply (mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ 2 * 3^12 by norm_num)).trans
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hr : 25509168 * L ≤ K := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg (b : ℝ)),
    mul_le_mul_of_nonneg_left hs hK.le]

theorem merge_estimate {K L : ℝ} (hK : 0 < K) (hL : 0 ≤ L)
    (hKL : 10^10 * L ≤ K) (h : Rule J a b m) (hj : 1 ≤ J) :
    2 * cap K a * (6 * L * (b : ℝ)^3 * cap K b)^m ≤
      cap K (a + m * b) * ((1 : ℝ) / (4 * (b : ℝ)^2)) := by
  let r := a + m*b
  have hb := h.positive
  have ha := hb.trans_le h.smaller
  have hr : 0 < r := by unfold r; omega
  have he : 6 * L * (b : ℝ)^3 * cap K b =
      K ^ (2*b) * (6 * L / (K * (b : ℝ)^9)) := by
    unfold cap
    field_simp
  have hp : cap K a * (K ^ (2*b))^m ≤ cap K r * 3^12 := by
    unfold cap
    rw [← pow_mul, div_mul_eq_mul_div, ← pow_add,
      show 2*a + 2*b*m = 2*r by unfold r; ring, div_mul_eq_mul_div]
    have h3 : (r : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast h.le_three hj
    have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ r by positivity) h3 12
    rw [mul_pow] at hh
    field_simp
    exact hh.trans_eq (mul_comm _ _)
  rw [he, mul_pow]
  calc
    _ = cap K a * (K ^ (2*b))^m * (2 * (6 * L / (K * (b : ℝ)^9))^m) := by ring
    _ ≤ cap K r * 3^12 * (2 * (6 * L / (K * (b : ℝ)^9))^m) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = cap K r * (2 * 3^12 * (6 * L / (K * (b : ℝ)^9))^m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ratio_small hK hL hKL hb h.many) (cap_nonneg hK.le r)

end Chvatal.Groups
