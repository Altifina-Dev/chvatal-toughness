import Chvatal.MakeSwitch.Schedule
import Chvatal.MakeSwitch.Geodesic

/-!
# Verifying the growth and collision bounds

At band j the target increment is one plus the integer quotient of 4096^j
by D(j+1)^2. The remaining expansion pays for the heavy vertices and the
two fixed deletions. The initial band J only has to make 2^J large compared
with D(h+1)^3, where h is the depth of the branches.
-/

namespace Chvatal.MakeSwitch.Schedule

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {Z : Set V} {D J h g i m N : ℕ}

/-- An integral version of the cut estimate in Section 9.1. -/
def Expander (G : SimpleGraph V) (Z : Set V) (D : ℕ) : Prop :=
  ∀ U ⊆ Z, 0 < U.ncard → 2 * U.ncard ≤ Z.ncard →
    4 * U.ncard ≤ ((step G Z U).ncard - U.ncard) * divisor D (band U.ncard)

def startBound (D h : ℕ) := 16384 * factor D * (h + 1) ^ 3

def exponent (D : ℕ) := 16384 * factor D + 3

def branching (D : ℕ) := 2 * 4096 ^ exponent D

lemma initial_power (D : ℕ) (hh : 1 ≤ h) :
    startBound D h ≤ 2 ^ (exponent D * h) := by
  let k := 16384 * factor D
  calc
    startBound D h = k * (h + 1) ^ 3 := rfl
    _ ≤ 2 ^ k * (2 ^ h) ^ 3 := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left Nat.lt_two_pow_self _)
    _ = 2 ^ (k + h * 3) := by rw [pow_add, pow_mul 2 h 3]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      change k + h * 3 ≤ (k + 3) * h
      rw [add_mul, Nat.mul_comm 3]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hh) _)

lemma initial_size (D N : ℕ) (hh : 1 ≤ h) :
    (plan D (exponent D * h) N).size 0 + (plan D (exponent D * h) N).discard 0 ≤
      branching D ^ h := by
  simp only [plan, target, Nat.zero_sub, phase_zero, branching, mul_pow, ← pow_mul]
  have h₁ : 2 ≤ 2 ^ h := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hh
  have h₂ : 64 ^ (exponent D * h) ≤ 4096 ^ (exponent D * h) :=
    Nat.pow_le_pow_left (by decide) _
  exact (by omega : _ ≤ 2 * 4096 ^ (exponent D * h)).trans (Nat.mul_le_mul_right _ h₁)

/-- Stop when the target first exceeds half the order. -/
lemma stopping (hD : 0 < D) (J n : ℕ) :
    ∃ N, n < 2 * target D J N ∧ (∀ i < N, 2 * target D J i ≤ n) ∧
      N ≤ factor D * (Nat.log 2 n + 1) ^ 3 := by
  classical
  have hex : ∃ i, n < 2 * target D J i :=
    ⟨n + 1, by
      have h : n + 1 ≤ target D J (n + 1) := target_strict.id_le _
      omega⟩
  let N := Nat.find hex
  have hsmall (i) (hi : i < N) : 2 * target D J i ≤ n := le_of_not_gt (Nat.find_min hex hi)
  refine ⟨N, Nat.find_spec hex, hsmall, time_bound (J := J) hD ?_⟩
  intro i hi
  exact Nat.log_mono (by decide : 1 < 2) (by decide : 2 ≤ 4096) (by have := hsmall i hi; omega)

private lemma coarse (hD : 0 < D) (hs : startBound D h ≤ 2 ^ J) :
    32 ≤ 2 ^ J ∧ factor D ≤ 2 ^ J ∧ h ≤ 2 ^ J := by
  have hf : 0 < factor D := Nat.mul_pos (by decide) hD
  have hp : h + 1 ≤ (h + 1) ^ 3 := Nat.le_self_pow (by decide) _
  unfold startBound at hs
  have h₁ := Nat.le_mul_of_pos_right (16384 * factor D) (show 0 < (h + 1) ^ 3 by positivity)
  have h₂ := Nat.le_mul_of_pos_left ((h + 1) ^ 3) (show 0 < 16384 * factor D by positivity)
  omega

/-- At each step even the full discard allowance and the local deletion
cost fit in one additional increment. -/
lemma overhead (hD : 0 < D) (hs : startBound D h ≤ 2 ^ J) (hg : g ≤ 16 * h)
    (i : ℕ) :
    (64 ^ phase D J i + (g + 1) + (2 * (h + i + 1) + 1) + 1) *
      divisor D (phase D J i) ≤ 4096 ^ phase D J i := by
  let j := phase D J i
  let R := 2 ^ j
  have hs' : startBound D h ≤ R := hs.trans (Nat.pow_le_pow_right (by decide) phase_min)
  obtain ⟨hr, hf, hh⟩ := coarse hD hs'
  have hj : j + 1 ≤ R := Nat.lt_two_pow_self
  have hD' : D ≤ R := le_trans (by unfold factor; omega : D ≤ factor D) hf
  have ht : i ≤ R ^ 4 := calc
    _ ≤ factor D * (j + 1) ^ 3 := time_bound (J := J) hD fun k hk ↦ phase_mono hk.le
    _ ≤ R * R ^ 3 := Nat.mul_le_mul hf (Nat.pow_le_pow_left hj _)
    _ = _ := by ring
  have hd : divisor D j ≤ R ^ 3 := calc
    _ ≤ R * R ^ 2 := Nat.mul_le_mul hD' (Nat.pow_le_pow_left hj _)
    _ = _ := by ring
  have hr' : 0 < R := by omega
  have hr₆ : R ≤ R ^ 6 := Nat.le_self_pow (by decide) _
  have ht₆ := ht.trans (Nat.pow_le_pow_right hr' (by decide : 4 ≤ 6))
  have h₆ : 64 ^ j = R ^ 6 := by unfold R; rw [← pow_mul, Nat.mul_comm j 6, pow_mul]; rfl
  have h₇ : 32 * R ^ 6 ≤ R ^ 7 := by
    rw [pow_succ, Nat.mul_comm 32]
    exact Nat.mul_le_mul_left _ hr
  have hu : 64 ^ j + (g + 1) + (2 * (h + i + 1) + 1) + 1 ≤ R ^ 7 := by omega
  calc
    _ ≤ R ^ 7 * R ^ 3 := Nat.mul_le_mul hu hd
    _ = R ^ 10 := (pow_add R 7 3).symm
    _ ≤ R ^ 12 := Nat.pow_le_pow_right hr' (by decide)
    _ = 4096 ^ j := by unfold R; rw [← pow_mul, Nat.mul_comm j 12, pow_mul]; rfl

theorem ample (hexp : Expander G Z D) (hD : 0 < D) (hs : startBound D h ≤ 2 ^ J)
    (hg : g ≤ 16 * h) (hsmall : ∀ i < N, 2 * target D J i ≤ Z.ncard) :
    (plan D J N).Ample G Z g h := by
  intro i hi U hu hn
  change U.ncard = target D J i at hn
  have hf := band_floor (D := D) (J := J) i
  have hpos : 0 < U.ncard := hn.symm ▸ lt_of_lt_of_le (by positivity) hf
  have he := hexp U hu hpos (by rw [hn]; exact hsmall _ hi)
  rw [hn] at he
  let j := phase D J i
  let d := divisor D j
  have hd : 0 < d := by unfold d divisor; positivity
  change 4 * target D J i ≤ ((step G Z U).ncard - target D J i) * d at he
  have hover := overhead hD hs hg i
  let c := 64 ^ j + (g + 1) + (2 * (h + i + 1) + 1) + 1
  have hpay : (4096 ^ j / d + c) * d ≤ ((step G Z U).ncard - target D J i) * d := by
    rw [Nat.add_mul]
    have h₁ : c * d ≤ 4096 ^ j := hover
    have h₂ := Nat.div_mul_le_self (4096 ^ j) d
    change 4096 ^ j ≤ target D J i at hf
    omega
  have hpay' := Nat.le_of_mul_le_mul_right hpay hd
  have hle : target D J i ≤ (step G Z U).ncard := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le] at hpay'
    exact (Nat.not_lt_of_ge hpay') (by unfold c; positivity)
  have hfull := Nat.add_le_add_right hpay' (target D J i)
  rw [Nat.sub_add_cancel hle] at hfull
  change target D J (i + 1) + 64 ^ j + (g + 1) + (2 * (h + i + 1) + 1) ≤ _
  rw [target_step]
  change target D J i + (4096 ^ j / d + 1) + 64 ^ j + (g + 1) + (2 * (h + i + 1) + 1) ≤ _
  unfold c at hfull
  omega

/-- Explicit numerical bounds in the simultaneous selection. -/
theorem collision (hD : 0 < D) (hs : startBound D h ≤ 2 ^ J) (hm : m ≤ 8 * h) (N : ℕ) :
    ∃ η δ : ℝ, 0 < η ∧ 0 ≤ δ ∧ (2 * (plan D J N).cost N) ^ 2 ≤ η ∧
      η * (2 * ((h : ℝ) + 1)) ≤ δ ^ 2 ∧ (m : ℝ) ^ 2 * (9 * η + 6 * δ) < 1 := by
  let R := (2 : ℝ) ^ J
  let F : ℝ := factor D
  let H := (h : ℝ) + 1
  let q := 6 * F / R
  have hr : 0 < R := by unfold R; positivity
  have hf : 0 < F := by unfold F factor; positivity
  have hh : 1 ≤ H := by unfold H; simp
  have hs' : 16384 * F * H ^ 3 ≤ R := by
    unfold F H R
    exact_mod_cast hs
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 := by
    rw [show q = 6 * F / R by rfl, div_le_iff₀ hr]
    have h₁ : 1 ≤ H ^ 3 := one_le_pow₀ hh
    nlinarith
  have hm' : (m : ℝ) ≤ 8 * H := by
    unfold H
    exact_mod_cast (show m ≤ 8 * (h + 1) by omega)
  refine ⟨q ^ 2, q * (2 * H), by positivity, by positivity, ?_, ?_, ?_⟩
  · have hc : 0 ≤ (plan D J N).cost N :=
      Finset.sum_nonneg fun i hi ↦
        (plan D J N).nonneg i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have hu : 2 * (plan D J N).cost N ≤ q := by
      refine (mul_le_mul_of_nonneg_left (cost_bound hD J N) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      unfold q F R
      exact le_of_eq (by ring)
    exact pow_le_pow_left₀ (by positivity) hu _
  · rw [mul_pow q]
    exact mul_le_mul_of_nonneg_left (by change 2 * H ≤ (2 * H) ^ 2; nlinarith) (sq_nonneg _)
  · have hq₂ : 9 * q ^ 2 + 6 * (q * (2 * H)) ≤ 21 * q * H := by nlinarith
    calc
      _ ≤ (8 * H) ^ 2 * (21 * q * H) := mul_le_mul (pow_le_pow_left₀ (by positivity) hm' _) hq₂
        (by positivity) (sq_nonneg _)
      _ = 8064 * F * H ^ 3 / R := by unfold q; ring
      _ < 1 := by
        rw [div_lt_iff₀ hr]
        nlinarith [show 0 < F * H ^ 3 by positivity]

end Chvatal.MakeSwitch.Schedule
