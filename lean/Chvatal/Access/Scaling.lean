import Chvatal.Access.Conflicts

/-!
# Uniform propagation of the conflict bound

Levels start at zero. Raising the order bound to its thousandth power
increases the logarithmic terms by at most a fixed factor. It therefore
suffices to check a single inequality at level zero.
-/

namespace Chvatal.Access.Scales

open Levels MakeSwitch

def order (f i : ℕ) := f ^ (8 * 1000 ^ i)

def cost (d k m f i : ℕ) := conflictBound d k m (order f) i

def factor (d : ℕ) := 1000 ^ 9 * (d+1)

def constant (d k m : ℕ) :=
  let c := coefficient (denominator (4 * d))
  (1 + c * 8 ^ 4 + m * (9 * (3 * k))) * (2 * (d * (2*d+1)) * c * 8 ^ 5 + 1)

variable {f d k m : ℕ}

lemma order_mono (hf : 0 < f) : Monotone (order f) := by
  intro i j h
  exact Nat.pow_le_pow_right hf (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))

lemma log_power (f n : ℕ) (hn : 0 < n) :
    Nat.log 2 (f ^ n) + 1 ≤ n * (Nat.log 2 f + 1) := by
  apply Nat.log_lt_of_lt_pow' (by positivity)
  rw [mul_comm n, pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) f) hn.ne'

lemma order_step (f i : ℕ) : Nat.log 2 (order f (i+1)) + 1 ≤
    1000 * (Nat.log 2 (order f i) + 1) := by
  have he : order f (i+1) = order f i ^ 1000 := by
    unfold order
    rw [pow_succ, ← mul_assoc, pow_mul]
  rw [he]
  exact log_power _ _ (by decide)

lemma cost_step (d k m f i : ℕ) : cost d k m f (i+1) ≤ factor d * cost d k m f i := by
  have hl := order_step f i
  have hs : sizeBound d (order f (i+1)) ≤ 1000^4 * sizeBound d (order f i) := by
    exact (Nat.mul_le_mul_left (coefficient (denominator (4*d)))
      (Nat.pow_le_pow_left hl 4)).trans_eq (by unfold sizeBound; ring)
  have hc : loadBound d (order f (i+1)) ≤ 1000^5 * loadBound d (order f i) := by
    exact (Nat.mul_le_mul hl (Nat.mul_le_mul_left _ hs)).trans_eq (by unfold loadBound; ring)
  have hu : useBound d (order f) (i+1) ≤ 1000^5 * (d+1) * useBound d (order f) i := by
    have hc' : loadBound d (order f (i+1)) + 1 ≤ 1000^5 * (loadBound d (order f i) + 1) := by
      omega
    exact (Nat.mul_le_mul_right ((d+1)^(i+1)) hc').trans_eq (by unfold useBound; ring)
  have hw : i+1+1 + sizeBound d (order f (i+1)) + m * (9 * (3 * k)) ≤
      1000^4 * (i+1 + sizeBound d (order f i) + m * (9 * (3 * k))) := by omega
  calc
    _ = (i+1+1 + sizeBound d (order f (i+1)) + m * (9 * (3 * k))) *
        useBound d (order f) (i+1) := by unfold cost conflictBound; ring
    _ ≤ _ := Nat.mul_le_mul hw hu
    _ = _ := by unfold cost conflictBound factor; ring

lemma cost_zero (d k m f : ℕ) : cost d k m f 0 ≤ constant d k m * (Nat.log 2 f + 1)^9 := by
  let c := coefficient (denominator (4*d))
  let z := Nat.log 2 f + 1
  have hl : Nat.log 2 (order f 0) + 1 ≤ 8*z := by
    unfold order; rw [pow_zero, mul_one]
    exact log_power _ _ (by decide)
  have hs : sizeBound d (order f 0) ≤ c * 8^4 * z^4 :=
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hl 4)).trans_eq (by ring)
  have hc : loadBound d (order f 0) ≤ 2 * (d * (2*d+1)) * c * 8^5 * z^5 :=
    (Nat.mul_le_mul hl (Nat.mul_le_mul_left _ hs)).trans_eq (by ring)
  have hc' : loadBound d (order f 0) + 1 ≤ (2 * (d * (2*d+1)) * c * 8^5 + 1) * z^5 := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add hc (Nat.one_le_pow _ z (Nat.succ_pos _))
  have hw : 1 + sizeBound d (order f 0) + m * (9 * (3*k)) ≤
      (1 + c * 8^4 + m * (9 * (3*k))) * z^4 := by
    have h : 1 ≤ z^4 := Nat.one_le_pow _ z (Nat.succ_pos _)
    rw [add_mul, add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add h hs) (Nat.le_mul_of_pos_right _ h)
  calc
    _ = (1 + sizeBound d (order f 0) + m * (9 * (3*k))) *
        (loadBound d (order f 0) + 1) := by unfold cost conflictBound useBound; ring
    _ ≤ _ := Nat.mul_le_mul hw hc'
    _ = _ := by unfold constant c z; ring

lemma propagate {r : ℕ → ℝ} (growth : ∀ i, r i ^ 1000 ≤ r (i+1))
    (hf : (factor d : ℝ) ≤ r 0) (hc : (cost d k m f 0 : ℝ) ≤ r 0) :
    ∀ i, 2 ≤ r i ∧ cost d k m f i ≤ conflicts r i := by
  have hf' : (2 : ℝ) ≤ factor d := by
    have h : 2 ≤ factor d := by unfold factor; omega
    exact_mod_cast h
  have h (i : ℕ) : (factor d : ℝ) ≤ r i ∧ (cost d k m f i : ℝ) ≤ r i := by
    induction i with
    | zero => exact ⟨hf, hc⟩
    | succ i ih =>
      have h₁ : 1 ≤ r i := (by norm_num : (1 : ℝ) ≤ 2).trans (hf'.trans ih.1)
      have h₂ : r i ^ 2 ≤ r (i+1) := (pow_le_pow_right₀ h₁ (by decide : 2 ≤ 1000)).trans
        (growth i)
      refine ⟨ih.1.trans ((le_self_pow₀ h₁ (by decide : 2 ≠ 0)).trans h₂), ?_⟩
      have h₃ : (cost d k m f (i+1) : ℝ) ≤ (factor d : ℝ) * cost d k m f i := by
        exact_mod_cast cost_step d k m f i
      rw [pow_two] at h₂
      exact h₃.trans ((mul_le_mul ih.1 ih.2 (by positivity) (zero_le_one.trans h₁)).trans h₂)
  intro i
  have h₂ := hf'.trans (h i).1
  refine ⟨h₂, ?_⟩
  exact Nat.le_floor ((h i).2.trans (le_self_pow₀ (by linarith) (by decide : 3 ≠ 0)))

end Chvatal.Access.Scales
