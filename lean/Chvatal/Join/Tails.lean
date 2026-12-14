import Chvatal.LocalLemma
import Chvatal.LocalLemma.Specifications
import Chvatal.Thinning.Tails

/-!
# Bernoulli sampling for the two choices in Section 4.4

An ordinary test has a declared length and may only partially meet
the vertex set being sampled. For long tests the incidence of the two
tails is absorbed by half the exponential allowance at each variable.
This leaves the other half for independent sets or matchings.
-/

namespace Chvatal.Join.Sample

open Finset LocalLemma
open scoped Classical

noncomputable section

variable {V I J : Type*} {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)

def coins (V : Type*) (hp : 0 < p) (hp' : p ≤ 1) : ProductLaw (fun _ : V ↦ Bool) where
  mass _ b := if b then p else 1 - p
  nonneg := by
    intro _ b
    cases b
    · exact sub_nonneg.mpr hp'
    · exact hp.le
  total := by intro _; simp

variable [DecidableEq V]

def toss (S : Finset V) (x : V) (b : Bool) : ℝ :=
  if x ∈ S ∧ b = true then 1 else 0

def selected (S : Finset V) (u : V → Bool) := S.filter (fun x ↦ u x = true)

def rate (p : ℝ) := p ^ 2 / 100000

lemma rate_pos (hp : 0 < p) : 0 < rate p := by unfold rate; positivity

variable [Fintype V]
lemma mean (S : Finset V) :
    (coins V hp hp').mean (toss S) = p * S.card := by
  unfold ProductLaw.mean
  have he : ∀ x, (∑ b, (coins V hp hp').mass x b * toss S x b) =
      if x ∈ S then p else 0 := by
    intro x
    by_cases h : x ∈ S <;> simp [coins, toss, h]
  rw [sum_congr rfl (fun x _ ↦ he x), ← sum_filter]
  simp [nsmul_eq_mul, mul_comm]

lemma total (S : Finset V) (u : V → Bool) :
    (∑ x, toss S x (u x)) = ((selected S u).card : ℝ) := by
  have hh : univ.filter (fun x ↦ x ∈ S ∧ u x = true) = selected S u := by
    ext x
    simp [selected]
  unfold toss
  rw [← sum_filter, hh]
  simp

/-- Single-event rate used on both draws. -/
def light (p : ℝ) (n : ℕ) := Real.exp (-2 * rate p * n)

lemma lower (S : Finset V) (n : ℕ) (h : (n : ℝ) ≤ 2000 * S.card) :
    (coins V hp hp').law.prob {u | ((selected S u).card : ℝ) < p * S.card / 2} ≤ light p n := by
  have hle := (coins V hp hp').lower_half (toss S)
    (fun _ _ ↦ by unfold toss; split <;> norm_num)
    (fun _ _ ↦ by unfold toss; split <;> norm_num)
  rw [mean] at hle
  refine le_trans ((coins V hp hp').law.mono ?_) (hle.trans (Real.exp_le_exp.mpr ?_))
  · intro u hu
    change (∑ x, toss S x (u x)) ≤ _
    rw [total]
    exact le_of_lt hu
  · have hh : p ^ 2 ≤ p := by nlinarith
    unfold rate
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left h hp.le, mul_nonneg hp.le (Nat.cast_nonneg S.card)]

lemma upper (S : Finset V) (n : ℕ) (h : S.card ≤ n) :
    (coins V hp hp').law.prob {u | 2 * p * n < ((selected S u).card : ℝ)} ≤ light p n := by
  have he : Real.exp (1 / 3) ≤ 3 / 2 := by
    have hh := Real.add_one_le_exp (-(1 / 3))
    rw [Real.exp_neg] at hh
    have h' : (2 : ℝ) / 3 ≤ (Real.exp (1 / 3))⁻¹ := by linarith
    rw [← one_div, le_div_iff₀ (Real.exp_pos (1 / 3))] at h'
    linarith
  have hc : (S.card : ℝ) ≤ n := by exact_mod_cast h
  refine ((coins V hp hp').tilted_bound (toss S)
    (fun _ _ ↦ by unfold toss; split <;> norm_num)
    (fun _ _ ↦ by unfold toss; split <;> norm_num)
    (1 / 3) (2 * p * n / 3) _ ?_).trans (Real.exp_le_exp.mpr ?_)
  · intro u hu
    rw [total]
    change 2 * p * n < ((selected S u).card : ℝ) at hu
    linarith
  · rw [mean]
    have hh : p ^ 2 ≤ p := by nlinarith
    unfold rate
    linarith only [mul_le_mul_of_nonneg_right he
      (mul_nonneg hp.le (Nat.cast_nonneg S.card)),
      mul_le_mul_of_nonneg_left hc hp.le, mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n),
      mul_nonneg hp.le (Nat.cast_nonneg n)]

/-- A common cutoff handles the polynomial incidences of the ordinary
lists and the incidence bound from the independent-list lemma. -/
theorem incidence_threshold (hp : 0 < p) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧
      (∀ n : ℕ, ℓ ≤ n → 4 * (n : ℝ)^4 ≤ Real.exp (rate p * n / 2)) ∧
      (∀ T j : ℕ, ℓ ≤ T → 0 < j →
        2 * (100 * (T : ℝ) * (10^16 * (T : ℝ)^2)^(2*j-1)) ≤
          Real.exp (rate p * (T * j : ℕ) / 2)) := by
  let a := rate p / 12
  have ha : 0 < a := div_pos (rate_pos hp) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt ((10 : ℝ)^40 / a^6)
  have hlo : ∀ n : ℕ, m ≤ n → (10 : ℝ)^40 * (n : ℝ)^5 ≤ Real.exp (rate p * n / 2) := by
    intro n hn
    have hh := (div_le_iff₀ (pow_pos ha 6)).mp (hm.le.trans (Nat.cast_le.mpr hn))
    have he : a * n ≤ Real.exp (a * n) :=
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _)
    calc
      _ ≤ ((n : ℝ) * a^6) * (n : ℝ)^5 :=
        mul_le_mul_of_nonneg_right hh (by positivity)
      _ = (a * (n : ℝ))^6 := by ring
      _ ≤ Real.exp (a * n)^6 := pow_le_pow_left₀ (by positivity) he 6
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        unfold a
        push_cast
        ring
  refine ⟨max 1 m, le_max_left _ _, ?_, ?_⟩
  · intro n hn
    have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left 1 m).trans hn
    exact (mul_le_mul (by norm_num : (4 : ℝ) ≤ 10^40)
      (pow_le_pow_right₀ h₁ (by decide : 4 ≤ 5)) (by positivity) (by positivity)).trans
        (hlo n ((le_max_right _ _).trans hn))
  · intro T j hT hj
    have h₁ : (1 : ℝ) ≤ T := by exact_mod_cast (le_max_left 1 m).trans hT
    have h₂ : (1 : ℝ) ≤ 10^16 * (T : ℝ)^2 :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h₁)
    have h₃ : (1 : ℝ) ≤ 200 * T := by linarith
    have h₄ : (200 : ℝ) * T ≤ (200 * T : ℝ)^j := by
      simpa only [pow_one] using pow_le_pow_right₀ h₃ (show 1 ≤ j from hj)
    have h₅ := pow_le_pow_right₀ h₂ (Nat.sub_le (2*j) 1)
    calc
      _ = 200 * T * (10^16 * (T : ℝ)^2)^(2*j-1) := by ring
      _ ≤ (200 * T : ℝ)^j * (10^16 * (T : ℝ)^2)^(2*j) :=
        mul_le_mul h₄ h₅ (by positivity) (by positivity)
      _ = ((200 * 10^32 : ℝ) * (T : ℝ)^5)^j := by
        rw [pow_mul, ← mul_pow]
        congr 1
        ring
      _ ≤ Real.exp (rate p * T / 2)^j := by
        apply pow_le_pow_left₀ (by positivity)
        exact (mul_le_mul_of_nonneg_right (by norm_num : (200 * 10^32 : ℝ) ≤ 10^40)
          (by positivity)).trans (hlo T ((le_max_right _ _).trans hT))
      _ = _ := by
        rw [← Real.exp_nat_mul, Nat.cast_mul]
        congr 1
        ring

end

end Chvatal.Join.Sample
