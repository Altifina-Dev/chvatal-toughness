import Chvatal.Access.Levels
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rapidly growing levels

Writing r for s raised to 10⁻¹², the initial conflict bound is r³
and the number of options is the integer part of r¹⁰⁰⁰⁰. Before processing
level j the conflict bound at any remaining level i is at most
r(i)³ times r(j)²⁰. This invariant absorbs all preceding levels.
-/

noncomputable section

namespace Chvatal.Access.Levels

variable {I A : Type*} {D : I → Set A} {lev : I → ℕ} {R : A → A → Prop}
    {l : ℕ} {r : ℕ → ℝ}

def options (r : ℕ → ℝ) (i : ℕ) := ⌊(r i) ^ 10000⌋₊

def conflicts (r : ℕ → ℝ) (i : ℕ) := ⌊(r i) ^ 3⌋₊

lemma factor_bound {a b : ℝ} (ha : 2 ≤ a) (hb : a ^ 1000 ≤ b) :
    a ^ 20 * (1 + a ^ 3 * a ^ 20 * a ^ 10000) ≤ b ^ 20 := by
  have h : 1 ≤ a := by linarith
  have hp := one_le_pow₀ (n := 10023) h
  rw [← pow_add, ← pow_add]
  calc
    _ ≤ a ^ 20 * (a * a ^ 10023) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
      exact (show 1 + a ^ 10023 ≤ 2 * a ^ 10023 by linarith).trans
        (mul_le_mul_of_nonneg_right ha (by linarith))
    _ = a ^ 10044 := by rw [← pow_succ', ← pow_add]
    _ ≤ (a ^ 1000) ^ 20 := by rw [← pow_mul]; exact pow_le_pow_right₀ h (by decide)
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg (by linarith) _) hb _

lemma widths (large : ∀ i < l, 2 ≤ r i)
    (growth : ∀ i, i+1 < l → (r i)^1000 ≤ r (i+1)) (j i : ℕ)
    (hj : j ≤ i) (hi : i < l) :
    (width (options r) (conflicts r) j i : ℝ) ≤ (r i)^3 * (r j)^20 := by
  have hi' : 0 ≤ r i := by linarith [large i hi]
  induction j generalizing i with
  | zero =>
    rw [width]
    exact (Nat.floor_le (pow_nonneg hi' 3)).trans (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ (by linarith [large 0 (by omega)])))
  | succ j ih =>
    have hj' : j < l := by omega
    have hp : 0 ≤ r j := by linarith [large j hj']
    rw [width, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    have hn : (options r j : ℝ) ≤ (r j)^10000 := Nat.floor_le (by positivity)
    have h₁ := ih i (by omega) hi hi'
    have h₂ := ih j le_rfl hj' hp
    refine (mul_le_mul h₁ (add_le_add_right
      (mul_le_mul h₂ hn (by positivity) (by positivity)) _) (by positivity) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (factor_bound (large j hj') (growth j (by omega))) (by positivity)

lemma numerical_limit (large : ∀ i < l, 2 ≤ r i)
    (growth : ∀ i, i+1 < l → (r i)^1000 ≤ r (i+1)) (j : ℕ) (hj : j < l) :
    128 * width (options r) (conflicts r) j j ≤ options r j := by
  have h : 1 ≤ r j := by linarith [large j hj]
  have h₁ : (128 : ℝ) ≤ (r j)^7 := by
    exact (show (128 : ℝ) = 2^7 by norm_num).trans_le
      (pow_le_pow_left₀ (by norm_num) (large j hj) _)
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_ofNat]
  refine (mul_le_mul h₁ (widths large growth j j le_rfl hj) (by positivity)
    (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ h (by decide)

theorem choose_scaled [Fintype I] [Fintype A] (symm : ∀ u v, R u v → R v u)
    (disj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (levels : ∀ b, lev b < l) (large : ∀ i < l, 2 ≤ r i)
    (growth : ∀ i, i+1 < l → (r i)^1000 ≤ r (i+1))
    (size : ∀ b, options r (lev b) ≤ (D b).ncard)
    (cap : ∀ i < l, ∀ x, (related D lev R i x).ncard ≤ conflicts r i) :
    ∃ f : I → A, (∀ b, f b ∈ D b) ∧ Pairwise fun b c ↦ ¬ R (f b) (f c) := by
  choose T hT hn using fun b ↦ Set.exists_subset_card_eq (size b)
  have he : Pairwise fun b c ↦ Disjoint (T b) (T c) :=
    fun b c h ↦ (disj h).mono (hT b) (hT c)
  have hp (i) (hi : i < l) : 0 < options r i := by
    have hi' : 1 ≤ r i := by linarith [large i hi]
    exact Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ hi')
  have hc (i) (hi : i < l) (x) : (related T lev R i x).ncard ≤ conflicts r i := by
    refine le_trans (Set.ncard_le_ncard ?_) (cap i hi x)
    rintro y ⟨⟨b, hb, hy⟩, e⟩
    exact ⟨⟨b, hb, hT b hy⟩, e⟩
  obtain ⟨f, hf, h⟩ := choose symm he levels hn hp (numerical_limit large growth) hc
  exact ⟨f, fun b ↦ hT b (hf b), h⟩

def scale (s : ℝ) := s ^ (1 / 1000000000000 : ℝ)

lemma scale_growth {s : ℕ → ℝ} (pos : ∀ i < l, 0 ≤ s i)
    (growth : ∀ i, i+1 < l → (s i)^1000 ≤ s (i+1)) (i) (hi : i+1 < l) :
    scale (s i) ^ 1000 ≤ scale (s (i+1)) := by
  have h := pos i (by omega)
  unfold scale
  rw [← Real.rpow_mul_natCast h, mul_comm, Real.rpow_natCast_mul h]
  exact Real.rpow_le_rpow (pow_nonneg h _) (growth i hi) (by norm_num)

lemma scale_large {s : ℕ → ℝ} (pos : ∀ i < l, 0 ≤ s i)
    (growth : ∀ i, i+1 < l → (s i)^1000 ≤ s (i+1))
    (hs : 2 ≤ scale (s 0)) (i) (hi : i < l) : 2 ≤ scale (s i) := by
  induction i with
  | zero => exact hs
  | succ i ih =>
    have h := ih (by omega)
    exact (h.trans (le_self_pow₀ (by linarith) (by decide))).trans (scale_growth pos growth i hi)

/-- Lemma 9.3 with levels numbered from zero. The first-level size
condition is explicit and excess options may be discarded. -/
theorem choose_levels [Fintype I] [Fintype A] {s : ℕ → ℝ}
    (symm : ∀ u v, R u v → R v u) (disj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (levels : ∀ b, lev b < l) (pos : ∀ i < l, 0 ≤ s i)
    (growth : ∀ i, i+1 < l → (s i)^1000 ≤ s (i+1)) (hs : 2 ≤ scale (s 0))
    (size : ∀ b, ⌊s (lev b) ^ (1 / 100000000 : ℝ)⌋₊ ≤ (D b).ncard)
    (cap : ∀ i < l, ∀ x, ((related D lev R i x).ncard : ℝ) ≤
      s i ^ (3 / 1000000000000 : ℝ)) :
    ∃ f : I → A, (∀ b, f b ∈ D b) ∧ Pairwise fun b c ↦ ¬ R (f b) (f c) := by
  refine choose_scaled (r := fun i ↦ scale (s i)) symm disj levels (scale_large pos growth hs)
    (scale_growth pos growth) ?_ ?_
  · intro b
    rw [options, scale, ← Real.rpow_mul_natCast (pos _ (levels b))]
    rw [show (1 / 1000000000000 : ℝ) * (↑(10000 : ℕ) : ℝ) = 1 / 100000000 by norm_num]
    exact size b
  · intro i hi x
    rw [conflicts, scale, ← Real.rpow_mul_natCast (pos i hi)]
    rw [show (1 / 1000000000000 : ℝ) * (↑(3 : ℕ) : ℝ) = 3 / 1000000000000 by norm_num]
    exact Nat.le_floor (cap i hi x)

end Chvatal.Access.Levels
