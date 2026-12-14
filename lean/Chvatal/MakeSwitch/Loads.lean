import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small loads for a family of paths

The middle of a path is chosen by a weighted bound. Its extensions are
charged separately. Instead of taking a minimum over probability measures,
choose a long finite list, always using the current middle loads as weights.
Averaging the list loses a factor of three in the norm bound.
-/

namespace Chvatal.MakeSwitch

noncomputable section

open Finset

variable {V D : Type*}

def mark (U : Set V) (x : V) : ℝ := by classical exact if x ∈ U then 1 else 0

lemma mark_of_mem {U : Set V} {x : V} (hx : x ∈ U) : mark U x = 1 := by
  simp [mark, hx]

lemma mark_nonneg (U : Set V) : 0 ≤ mark U := by
  intro x
  change (0 : ℝ) ≤ mark U x
  unfold mark
  split <;> simp

variable [Fintype V]

def dot (p q : V → ℝ) : ℝ := ∑ x, p x * q x

lemma dot_nonneg {p q : V → ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ dot p q :=
  sum_nonneg fun x _ ↦ mul_nonneg (hp x) (hq x)

lemma dot_self_nonneg (p : V → ℝ) : 0 ≤ dot p p :=
  sum_nonneg fun _ _ ↦ mul_self_nonneg _

lemma dot_comm (p q : V → ℝ) : dot p q = dot q p := by
  simp only [dot, mul_comm]

lemma dot_add_left (p q r : V → ℝ) : dot (p + q) r = dot p r + dot q r := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

lemma dot_add_right (p q r : V → ℝ) : dot p (q + r) = dot p q + dot p r := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

lemma dot_self_add (p q : V → ℝ) :
    dot (p + q) (p + q) = dot p p + 2 * dot p q + dot q q := by
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm q p]
  ring

lemma dot_div (p q : V → ℝ) (N : ℝ) : dot p (fun x ↦ q x / N) = dot p q / N := by
  simp only [dot, div_eq_mul_inv, sum_mul, mul_assoc]

lemma dot_div_self (p : V → ℝ) (N : ℝ) :
    dot (fun x ↦ p x / N) (fun x ↦ p x / N) = dot p p / N ^ 2 := by
  simp only [dot, div_mul_div_comm, sq]
  simp only [div_eq_mul_inv, sum_mul]

lemma dot_bound {p q : V → ℝ} {a b d : ℝ} (hp : dot p p ≤ a) (hq : dot q q ≤ b)
    (hd : 0 ≤ d) (hab : a * b ≤ d ^ 2) : dot p q ≤ d := by
  have hc : dot p q ^ 2 ≤ dot p p * dot q q := by
    simpa only [dot, sq] using sum_mul_sq_le_sq_mul_sq univ p q
  exact le_of_sq_le_sq (hc.trans ((mul_le_mul hp hq (dot_self_nonneg q)
    ((dot_self_nonneg p).trans hp)).trans hab)) hd

lemma dot_mark (U : Set V) : dot (mark U) (mark U) = U.ncard := by
  classical
  have h (x) : mark U x * mark U x = if x ∈ U then (1 : ℝ) else 0 := by
    by_cases hx : x ∈ U <;> simp [mark, hx]
  simp only [dot, h, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  simpa using (Set.ncard_coe_finset (univ.filter fun x ↦ x ∈ U)).symm

/-- Both pieces of a chosen walk, before removing repeated vertices. -/
def charge (P E : D → Set V) (c : D) : V → ℝ := mark (P c) + mark (E c)

/-- A finite average with a small squared load on the middle paths.
For any test weights, some individual choice is at least as good as this
average. The extension load vanishes off the union of possible extensions. -/
structure Loads (P E : D → Set V) (η H : ℝ) where
  p : V → ℝ
  q : V → ℝ
  p_nonneg : 0 ≤ p
  q_nonneg : 0 ≤ q
  p_sq : dot p p ≤ 9 * η
  q_sq : dot q q ≤ H
  support : ∀ x, (∀ c, x ∉ E c) → q x = 0
  choose : ∀ w : V → ℝ, ∃ c, dot w (charge P E c) ≤ dot w (p + q)

private lemma accumulate (P E : D → Set V) {η H : ℝ} (hη : 0 < η) (hH : 0 ≤ H)
    (light : ∀ w : V → ℝ, 0 ≤ w → ∃ c, dot w (mark (P c)) ^ 2 ≤ η * dot w w)
    (short : ∀ c, ((E c).ncard : ℝ) ≤ H)
    (N : ℕ) (large : (Fintype.card V : ℝ) ≤ N * η) (k : ℕ) (hk : k ≤ N) :
    ∃ p q : V → ℝ, 0 ≤ p ∧ 0 ≤ q ∧
      dot p p ≤ 9 * k * N * η ∧ dot q q ≤ (k : ℝ) ^ 2 * H ∧
      (∀ x, (∀ c, x ∉ E c) → q x = 0) ∧
      ∀ w : V → ℝ, ∃ c, (k : ℝ) * dot w (charge P E c) ≤ dot w (p + q) := by
  induction k with
  | zero =>
    obtain ⟨c, _⟩ := light 0 le_rfl
    refine ⟨0, 0, le_rfl, le_rfl, ?_, ?_, fun _ _ ↦ rfl, fun _ ↦ ⟨c, ?_⟩⟩ <;> simp [dot]
  | succ k ih =>
    obtain ⟨p, q, hp, hq, hp', hq', hs, hw⟩ := ih (by omega)
    obtain ⟨c, hc⟩ := light p hp
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast (show k ≤ N by omega)
    have hpc : dot p (mark (P c)) ≤ 3 * N * η := by
      apply le_of_sq_le_sq _ (by positivity)
      calc
        _ ≤ η * dot p p := hc
        _ ≤ η * (9 * k * N * η) := mul_le_mul_of_nonneg_left hp' hη.le
        _ ≤ (3 * (N : ℝ) * η) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ (N : ℝ) * η ^ 2 by positivity)]
    have he : dot (mark (E c)) (mark (E c)) ≤ H := by rw [dot_mark]; exact short c
    have hqe : dot q (mark (E c)) ≤ k * H :=
      dot_bound hq' he (by positivity) (by exact le_of_eq (by ring))
    have hmid : dot (mark (P c)) (mark (P c)) ≤ N * η := by
      rw [dot_mark]
      have h := Set.ncard_le_card (P c)
      rw [Nat.card_eq_fintype_card] at h
      exact le_trans (by exact_mod_cast h) large
    refine ⟨p + mark (P c), q + mark (E c), fun x ↦ add_nonneg (hp x) (mark_nonneg _ x),
      fun x ↦ add_nonneg (hq x) (mark_nonneg _ x), ?_, ?_, ?_, ?_⟩
    · rw [dot_self_add, Nat.cast_succ]
      nlinarith [show 0 ≤ (N : ℝ) * η by positivity]
    · rw [dot_self_add, Nat.cast_succ]
      nlinarith
    · intro x hx
      simp [hs x hx, mark, hx c]
    · intro w
      obtain ⟨b, hb⟩ := hw w
      rw [add_add_add_comm, dot_add_right, Nat.cast_succ]
      change ∃ d, ((k : ℝ) + 1) * dot w (charge P E d) ≤ dot w (p + q) + dot w (charge P E c)
      rcases le_total (dot w (charge P E b)) (dot w (charge P E c)) with h | h
      · exact ⟨b, by linarith⟩
      · exact ⟨c, by linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]⟩

theorem exists_loads (P E : D → Set V) {η H : ℝ} (hη : 0 < η) (hH : 0 ≤ H)
    (light : ∀ w : V → ℝ, 0 ≤ w → ∃ c, dot w (mark (P c)) ^ 2 ≤ η * dot w w)
    (short : ∀ c, ((E c).ncard : ℝ) ≤ H) : Nonempty (Loads P E η H) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((Fintype.card V : ℝ) / η)
  have hn : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  obtain ⟨p, q, hp, hq, hp', hq', hs, hw⟩ :=
    accumulate P E hη hH light short N ((div_lt_iff₀ hη).mp hN).le N le_rfl
  refine ⟨{
    p := fun x ↦ p x / N
    q := fun x ↦ q x / N
    p_nonneg := fun x ↦ div_nonneg (hp x) hn.le
    q_nonneg := fun x ↦ div_nonneg (hq x) hn.le
    p_sq := ?_
    q_sq := ?_
    support := fun x hx ↦ by rw [hs x hx, zero_div]
    choose := ?_
  }⟩
  · rw [dot_div_self, div_le_iff₀ (by positivity)]
    linarith
  · rw [dot_div_self, div_le_iff₀ (by positivity), mul_comm H]
    exact hq'
  · intro w
    obtain ⟨c, hc⟩ := hw w
    refine ⟨c, ?_⟩
    rw [dot_add_right, dot_div, dot_div, ← add_div, le_div_iff₀ hn, mul_comm]
    rwa [← dot_add_right]

end

end Chvatal.MakeSwitch
