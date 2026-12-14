import Chvatal.MakeSwitch.Growth
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log

/-!
# An explicit growth schedule

In the size interval [4096^j, 4096^(j+1)) every step increases the target
by more than 4096^j divided by D(j+1)^2. There are at most 4096 D(j+1)^2
such steps. Discarding 64^j heavy vertices permits cutoff 1/8^j. The total
cost from the first interval J is at most 3 * 4096 D / 2^J.
-/

namespace Chvatal.MakeSwitch.Schedule

open Finset

variable {D J i k j N : ℕ}

def factor (D : ℕ) : ℕ := 4096 * D

def band (n : ℕ) : ℕ := Nat.log 4096 n

def divisor (D j : ℕ) : ℕ := D * (j + 1) ^ 2

def increment (D j : ℕ) : ℕ := 4096 ^ j / divisor D j + 1

def target (D J : ℕ) : ℕ → ℕ
  | 0 => 4096 ^ J
  | i + 1 => target D J i + increment D (band (target D J i))

def phase (D J i : ℕ) := band (target D J i)

lemma target_step : target D J (i + 1) = target D J i + increment D (phase D J i) := rfl

lemma target_strict : StrictMono (target D J) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [target_step]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

lemma phase_mono : Monotone (phase D J) :=
  fun _ _ h ↦ Nat.log_mono_right (b := 4096) ((target_strict (D := D) (J := J)).monotone h)

lemma phase_zero : phase D J 0 = J := Nat.log_pow (by decide : 1 < 4096) J

lemma phase_min : J ≤ phase D J i :=
  (phase_zero (D := D) (J := J)).symm.trans_le (phase_mono (Nat.zero_le i))

lemma band_floor (i : ℕ) : 4096 ^ phase D J i ≤ target D J i := by
  have h : 0 < target D J 0 := by rw [target]; positivity
  exact Nat.pow_log_le_self _ (h.trans_le (target_strict.monotone (Nat.zero_le i))).ne'

lemma band_ceiling (i : ℕ) : target D J i < 4096 ^ (phase D J i + 1) :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 4096) _

lemma within_band (hik : i ≤ k) (hi : phase D J i = j) (hk : phase D J k = j) :
    target D J k = target D J i + (k - i) * increment D j := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have h : phase D J k = j :=
      le_antisymm ((phase_mono (Nat.le_succ k)).trans_eq hk) (hi ▸ phase_mono hik)
    rw [target_step, h, ih h, Nat.succ_sub hik, Nat.succ_mul, Nat.add_assoc]

/-- Number of steps in one size interval, for an arbitrary finite prefix. -/
theorem count_band (hD : 0 < D) (J N j : ℕ) :
    #{i ∈ range N | phase D J i = j} ≤ factor D * (j + 1) ^ 2 := by
  let S := (range N).filter fun i ↦ phase D J i = j
  change S.card ≤ _
  by_cases hn : S.Nonempty
  · let i := S.min' hn
    have hi : phase D J i = j := (mem_filter.mp (S.min'_mem hn)).2
    have hs : S ⊆ Ico i (i + factor D * (j + 1) ^ 2) := by
      intro k hk
      have hik : i ≤ k := S.min'_le k hk
      have he : phase D J k = j := (mem_filter.mp hk).2
      have ht := band_ceiling (D := D) (J := J) k
      rw [he, within_band hik hi he, pow_succ] at ht
      have hd : 0 < divisor D j := by unfold divisor; positivity
      have hinc : 4096 ^ j < increment D j * divisor D j :=
        (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
      have hk' : k - i < factor D * (j + 1) ^ 2 := by
        by_contra! h
        have hle : 4096 * divisor D j ≤ k - i := by
          simpa only [factor, divisor, Nat.mul_assoc] using h
        have hbad : 4096 ^ j * 4096 ≤ (k - i) * increment D j := calc
          _ ≤ increment D j * divisor D j * 4096 := Nat.mul_le_mul_right _ hinc.le
          _ = 4096 * divisor D j * increment D j := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hle
        omega
      exact mem_Ico.mpr ⟨hik, by omega⟩
    exact (card_le_card hs).trans (by rw [Nat.card_Ico, Nat.add_sub_cancel_left])
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    omega

/-- Elapsed time at the beginning of a step depends only on the current
size band, even if the vertex set of the graph is very large. -/
theorem time_bound (hD : 0 < D) (h : ∀ i < N, phase D J i ≤ j) :
    N ≤ factor D * (j + 1) ^ 3 := by
  have hh : Set.MapsTo (phase D J) (range N) (range (j + 1)) :=
    fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (h i (mem_range.mp hi)))
  calc
    N = ∑ u ∈ range (j + 1), #{i ∈ range N | phase D J i = u} :=
      (card_range N).symm.trans (card_eq_sum_card_fiberwise hh)
    _ ≤ ∑ _u ∈ range (j + 1), factor D * (j + 1) ^ 2 := by
      refine sum_le_sum fun u hu ↦ (count_band hD J N u).trans ?_
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_range.mp hu) _)
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring

lemma cutoff_square (j : ℕ) : (64 ^ j : ℝ) * (1 / (8 : ℝ) ^ j) ^ 2 = 1 := by
  rw [div_pow, one_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul,
    show (8 : ℝ) ^ 2 = 64 by norm_num, mul_one_div, div_self (by positivity)]

/-- Use the current band to define the cutoff for the following step. -/
noncomputable def plan (D J N : ℕ) : Growth where
  steps := N
  size := target D J
  discard i := 64 ^ phase D J (i - 1)
  cutoff i := 1 / 8 ^ phase D J (i - 1)
  nonneg := fun _ _ ↦ by positivity
  tail := fun i _ ↦ by push_cast; exact (cutoff_square _).ge

private lemma band_cost (hD : 0 < D) (J N j : ℕ) :
    (∑ _i ∈ (range N).filter (fun i ↦ phase D J i = j), 1 / (8 : ℝ) ^ j) ≤
      factor D / (2 : ℝ) ^ j := by
  have h : (j + 1) ^ 2 ≤ 4 ^ j := calc
    _ ≤ (2 ^ j) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self _
    _ = _ := by rw [← pow_mul, Nat.mul_comm j 2, pow_mul]; rfl
  have hc := (count_band hD J N j).trans (Nat.mul_le_mul_left _ h)
  rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (8 : ℝ) ^ j = 4 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private lemma geometric (F : ℝ) (hf : 0 ≤ F) (J k : ℕ) :
    (∑ j ∈ Ico J k, F / (2 : ℝ) ^ j) ≤ 2 * F / (2 : ℝ) ^ J := by
  by_cases hk : J ≤ k
  · suffices (∑ j ∈ Ico J k, F / (2 : ℝ) ^ j) + 2 * F / (2 : ℝ) ^ k =
        2 * F / (2 : ℝ) ^ J from
      le_of_le_of_eq (le_add_of_nonneg_right (by positivity)) this
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk, pow_succ, ← ih]
      ring
  · rw [Ico_eq_empty_of_le (by omega), sum_empty]
    positivity

theorem cost_bound (hD : 0 < D) (J N : ℕ) :
    (plan D J N).cost N ≤ 3 * factor D / (2 : ℝ) ^ J := by
  let k := phase D J N + 1
  have hm : ∀ i ∈ range N, phase D J i ∈ Ico J k := by
    intro i hi
    exact mem_Ico.mpr ⟨phase_min, Nat.lt_succ_of_le (phase_mono (mem_range.mp hi).le)⟩
  have hp : (∑ i ∈ range N, 1 / (8 : ℝ) ^ phase D J i) ≤ 2 * factor D / (2 : ℝ) ^ J := by
    rw [← sum_fiberwise_of_maps_to' hm (fun j ↦ 1 / (8 : ℝ) ^ j)]
    exact (sum_le_sum fun j _ ↦ band_cost hD J N j).trans (geometric _ (by positivity) _ _)
  have he : 1 / (8 : ℝ) ^ J ≤ factor D / (2 : ℝ) ^ J := by
    have hf : 1 ≤ (factor D : ℝ) := by exact_mod_cast (show 1 ≤ factor D by unfold factor; omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul hf (pow_le_pow_left₀ (by norm_num) (by norm_num) J)
      (by positivity) (by positivity)
  rw [Growth.cost, sum_range_succ']
  simp only [plan, Nat.add_sub_cancel, Nat.zero_sub, phase_zero]
  exact (add_le_add hp he).trans (by exact le_of_eq (by ring))

end Chvatal.MakeSwitch.Schedule
