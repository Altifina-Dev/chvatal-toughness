import Chvatal.Access.Scaling

/-!
# The two floors and the first level

For a fixed positive exponent, the tenth term of the exponential series
already bounds a fixed multiple of the ninth power of the logarithm.
For a large argument, taking its integer part costs less than replacing
it by its square root. These two estimates give one threshold independent
of the number of levels or vertices.
-/

noncomputable section

namespace Chvatal.Access.Scales

open Levels MakeSwitch Real

variable {a : ℝ} {f : ℕ}

lemma dominate (K : ℕ) (ha : 0 < a) :
    ∃ n : ℕ, ∀ f : ℕ, n ≤ f → ((K * (Nat.log 2 f + 1)^9 : ℕ) : ℝ) ≤ (f : ℝ)^a := by
  let L := (K : ℝ) * (2 / Real.log 2)^9
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (L * Nat.factorial 10 / a^10))
  refine ⟨max 8 n, fun f hf ↦ ?_⟩
  have hf₁ : 8 ≤ f := (le_max_left _ _).trans hf
  have hf₂ : n ≤ f := (le_max_right _ _).trans hf
  have hp : (8 : ℝ) ≤ f := by exact_mod_cast hf₁
  have hp' : (0 : ℝ) < f := by linarith
  have hlog : 0 ≤ Real.log f := Real.log_nonneg (by linarith)
  have hc : L * Nat.factorial 10 / a^10 ≤ Real.log f :=
    (Real.le_log_iff_exp_le hp').mpr (hn.le.trans (by exact_mod_cast hf₂))
  have hd : (Nat.log 2 f : ℝ) + 1 ≤ 2 / Real.log 2 * Real.log f := by
    refine (binary_bound (by omega : 0 < f)).trans ?_
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 8) hp
    rw [Real.log_mul (by norm_num) hp'.ne', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le
  push_cast
  calc
    _ ≤ (K : ℝ) * (2 / Real.log 2 * Real.log f)^9 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) (by positivity)
    _ = L * Real.log f ^ 9 := by unfold L; ring
    _ ≤ (Real.log f * a)^10 / Nat.factorial 10 := by
      rw [le_div_iff₀ (by positivity)]
      have he := (div_le_iff₀ (by positivity : 0 < a ^ 10)).mp hc
      calc
        _ = (L * Nat.factorial 10) * Real.log f^9 := by ring
        _ ≤ (Real.log f * a^10) * Real.log f^9 :=
          mul_le_mul_of_nonneg_right he (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos hp']
      exact Real.pow_div_factorial_le_exp (x := Real.log f * a) (mul_nonneg hlog ha.le) 10

lemma floor_sqrt {x : ℝ} (h : 4 ≤ x) : x ^ (1 / 2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
  have hn : 0 ≤ x := by linarith
  have he : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← Real.rpow_mul_natCast hn, show (1 / 2 : ℝ) * (↑(2 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  have ha := Nat.lt_floor_add_one x
  nlinarith [sq_nonneg (x ^ (1 / 2 : ℝ) - 2)]

def first (a : ℝ) (f i : ℕ) := ⌊(f : ℝ)^((1000:ℝ)^i * a)⌋₊

def second (a : ℝ) (f i : ℕ) := ⌊(first a f i : ℝ) ^ (1 / 10000000000 : ℝ)⌋₊

def rate (a : ℝ) (f i : ℕ) := scale (second a f i)

lemma floor_growth {x y : ℝ} (hx : 0 ≤ x) (h : x^1000 ≤ y) :
    ⌊x⌋₊ ^ 1000 ≤ ⌊y⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) (Nat.floor_le hx) _).trans h

lemma first_growth (i : ℕ) : first a f i ^ 1000 ≤ first a f (i+1) := by
  unfold first
  apply floor_growth (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), pow_succ]
  apply le_of_eq
  congr 1
  push_cast
  ring

lemma second_growth (i : ℕ) : second a f i ^ 1000 ≤ second a f (i+1) := by
  unfold second
  apply floor_growth (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm, Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast first_growth i) (by norm_num)

lemma rate_growth (i : ℕ) : rate a f i ^ 1000 ≤ rate a f (i+1) :=
  scale_growth (s := fun j ↦ (second a f j : ℝ)) (l := i+2)
    (fun _ _ ↦ by positivity) (fun j _ ↦ by exact_mod_cast second_growth j) i (by omega)

lemma rate_zero (K : ℕ) (ha : 0 < a) :
    ∃ n : ℕ, ∀ f : ℕ, n ≤ f → ((K * (Nat.log 2 f + 1)^9 : ℕ) : ℝ) ≤ rate a f 0 := by
  let b := a * (1/2) * (1/10000000000)
  let c := b * (1/2) * (1/1000000000000)
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n₁, h₁⟩ := dominate 4 ha
  obtain ⟨n₂, h₂⟩ := dominate 4 hb
  obtain ⟨n₃, h₃⟩ := dominate K hc
  refine ⟨n₁+n₂+n₃, fun f hf ↦ ?_⟩
  have h4 : (4 : ℝ) ≤ ((4 * (Nat.log 2 f + 1)^9 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right (4 : ℕ) (by positivity : 0 < (Nat.log 2 f + 1)^9)
  have hfirst : (f : ℝ)^b ≤ (first a f 0 : ℝ)^(1/10000000000 : ℝ) := by
    unfold b first
    rw [pow_zero, one_mul, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_mul (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (floor_sqrt (h4.trans (h₁ f (by omega)))) (by norm_num)
  have hsecond : (f : ℝ)^(b*(1/2)) ≤ (second a f 0 : ℝ) := by
    rw [Real.rpow_mul (Nat.cast_nonneg _)]
    exact (Real.rpow_le_rpow (by positivity) hfirst (by norm_num : (0:ℝ) ≤ 1/2)).trans
      (floor_sqrt (h4.trans ((h₂ f (by omega)).trans hfirst)))
  refine (h₃ f (by omega)).trans ?_
  unfold c rate scale
  rw [Real.rpow_mul (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow (by positivity) hsecond (by norm_num)

/-- A single threshold suffices simultaneously at every level. -/
theorem uniform (d k m : ℕ) (ha : 0 < a) :
    ∃ n : ℕ, ∀ f : ℕ, n ≤ f → ∀ i, 2 ≤ rate a f i ∧
      conflictBound d k m (order f) i ≤ conflicts (rate a f) i := by
  obtain ⟨n, hn⟩ := rate_zero (factor d + constant d k m) ha
  refine ⟨n, fun f hf ↦ propagate rate_growth ?_ ?_⟩
  · have h : factor d ≤ (factor d + constant d k m) * (Nat.log 2 f + 1)^9 :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    exact le_trans (by exact_mod_cast h) (hn f hf)
  · have h := (cost_zero d k m f).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ (factor d)))
    exact le_trans (by exact_mod_cast h) (hn f hf)

end Chvatal.Access.Scales
