import Chvatal.Cells.Radii
import Chvatal.Covers.Short
import Chvatal.LocalHall
import Chvatal.LocalHall.AssembleBranches
import Chvatal.LocalHall.Network
import Chvatal.LocalHall.OpeningDraw
import Chvatal.LocalHall.OpeningScale
import Chvatal.LocalHall.Pivots
import Chvatal.LocalHall.Restriction
import Chvatal.LocalHall.Spaced
import Chvatal.LocalHall.SpacedCover
import Chvatal.Rotations.Escape
import Chvatal.Rotations.Quota
import V49Trees

/- Chvatal.V49.Fast.ScaleDepth -/
section

/-!
# The number of rounds for the numerical rotation argument

Six powers of 1400 exceed six times the base of the logarithm.
This pays for the quadratic bound on a blocked set. For the upper
bound on the size of the arena, the factor 1 + 2t costs at most
1.05 powers of t per round.
-/

namespace Chvatal.V49.Fast

open Quant Chvatal.Cells

noncomputable section

def depth (m : ℕ) := ⌈12 * ell t m⌉₊

variable {m : ℕ}

lemma scale_min (hm : t^1000 ≤ m) : t ≤ m := by
  have h (a n : ℕ) (hn : n ≠ 0) : a ≤ a^n := Nat.le_self_pow hn a
  exact le_trans (h t 1000 (by decide)) hm

lemma scale_pos (hm : t^1000 ≤ m) : 1 ≤ m := (by decide : 1 ≤ t).trans (scale_min hm)

lemma scale_log (hm : t^1000 ≤ m) : 1000 ≤ ell t m := by
  apply ell_large (by decide) (scale_pos hm)
  rw [show (1000:ℝ) = ↑(1000:ℕ) by norm_num,Real.rpow_natCast]
  exact_mod_cast hm

lemma depth_lower (m : ℕ) : 12 * ell t m ≤ depth m := Nat.le_ceil _

lemma depth_upper (hm : t^1000 ≤ m) : (depth m : ℝ) < 12 * ell t m + 1 :=
  Nat.ceil_lt_add_one (by linarith only [scale_log hm])

lemma scale_capacity (hm : t^1000 ≤ m) : 6*m^2 < 1400^depth m := by
  have hn : 6 ≤ depth m := by
    have hh : (6:ℝ) ≤ depth m := by linarith only [depth_lower m,scale_log hm]
    exact_mod_cast hh
  have ht : 1 ≤ (t:ℝ) := by norm_num [t]
  have h : m^12 ≤ t^depth m := by
    have hh : (t:ℝ) ^ (ell t m * ↑(12:ℕ)) ≤ (t:ℝ) ^ (↑(depth m):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht (by push_cast; linarith only [depth_lower m])
    rw [Real.rpow_mul_natCast (Nat.cast_nonneg t),ell_power (by decide) (scale_pos hm),
      Real.rpow_natCast] at hh
    exact_mod_cast hh
  have hh : (6*m^2)^6 < (1400^depth m)^6 := by
    rw [mul_pow,← pow_mul,← pow_mul 1400,mul_comm (depth m),pow_mul 1400]
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 6) hn) h) ?_
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  exact lt_of_not_ge fun h' ↦ (not_le_of_gt hh) (Nat.pow_le_pow_left h' 6)

private lemma base_cost : 1 + 2*(t:ℝ) ≤ (t:ℝ) ^ (1.05:ℝ) := by
  have h : (3:ℝ) ≤ (t:ℝ) ^ (0.05:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg t),
      show (0.05:ℝ)*↑(20:ℕ) = 1 by norm_num,Real.rpow_one]
    norm_num [t]
  rw [show (1.05:ℝ) = 1 + 0.05 by norm_num,Real.rpow_add (by norm_num [t]),Real.rpow_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  norm_num [t]

private lemma width_cost (hm : t^1000 ≤ m) :
    (((2*(⌈Real.sqrt m⌉₊ - 1 + 2))*2 : ℕ) : ℝ) ≤ (t:ℝ) * Real.sqrt m := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast scale_pos hm
  clear hm
  have hs : 1 ≤ Real.sqrt m :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using h)
  have he : ⌈Real.sqrt m⌉₊ - 1 + 2 ≤ ⌈Real.sqrt m⌉₊ + 2 := by omega
  refine le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left 2 he))) ?_
  push_cast
  norm_num [t]
  linarith only [hs,Nat.ceil_lt_add_one (Real.sqrt_nonneg (m:ℝ))]

lemma sparse_cost (hm : t^1000 ≤ m) :
    (1+t)*((1+2*t)^depth m * ((2*(⌈Real.sqrt m⌉₊ - 1+2))*2)) ≤ m^14 := by
  have ht : 1 ≤ (t:ℝ) := by norm_num [t]
  have hp := zero_lt_one.trans_le ht
  have h₁ : 1 + (t:ℝ) ≤ (t:ℝ)^(2:ℝ) := by norm_num [t]
  have h₂ := pow_le_pow_left₀ (by positivity) base_cost (depth m)
  have h₃ : (((2*(⌈Real.sqrt m⌉₊ - 1+2))*2 : ℕ) : ℝ) ≤
      (t:ℝ)^(1 + ell t m * (1/2:ℝ)) := by
    rw [Real.rpow_add hp,Real.rpow_one,Real.rpow_mul hp.le,
      ell_power (by decide) (scale_pos hm),← Real.sqrt_eq_rpow]
    exact width_cost hm
  have hh := mul_le_mul h₁ (mul_le_mul h₂ h₃ (by positivity) (by positivity))
    (by positivity) (by positivity)
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,← Real.rpow_add hp] at hh
  have hu := hh.trans (Real.rpow_le_rpow_of_exponent_le ht
    (show (2:ℝ) + (1.05 * depth m + (1 + ell t m * (1/2))) ≤ ell t m * ↑(14:ℕ) by
      push_cast; linarith only [scale_log hm,depth_upper hm]))
  rw [Real.rpow_mul_natCast hp.le,ell_power (by decide) (scale_pos hm)] at hu
  exact_mod_cast hu

end

end Chvatal.V49.Fast

end

/- Chvatal.V49.Fast.PivotScale -/
section

/-!
# Ball sizes and growth for the spare pivots

All the exponents are relative to the same logarithm. The integer
radius and rotation depth each lose less than one step. The volume
estimate uses the upper bounds before rounding. For the lower bounds
on branching we retain the loss of one step explicitly.
-/

namespace Chvatal.V49.Fast

open Quant Chvatal.Cells

noncomputable section

def pivotRadius (m : ℕ) := ⌊0.83 * ell t m⌋₊
def rotationDepth (m : ℕ) := ⌊0.045 * ell t m⌋₊

variable {m : ℕ}

lemma pivot_radius (hm : t^1000 ≤ m) : 2 ≤ pivotRadius m :=
  Nat.le_floor (by push_cast; linarith only [scale_log hm])

lemma rotation_depth (hm : t^1000 ≤ m) : 1 ≤ rotationDepth m :=
  Nat.le_floor (by push_cast; linarith only [scale_log hm])

private lemma step_bound : 28*(t:ℝ) + 3 ≤ (t:ℝ)^(1.085:ℝ) := by
  have ht : 1 ≤ (t:ℝ) := by norm_num [t]
  have h : (29:ℝ) ≤ (t:ℝ)^(1/12:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg t),
      show (1/12:ℝ)*↑(12:ℕ) = 1 by norm_num,Real.rpow_one]
    norm_num [t]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le ht (by norm_num :
    (1:ℝ) + 1/12 ≤ 1.085))
  rw [Real.rpow_add (zero_lt_one.trans_le ht),Real.rpow_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  norm_num [t]

private lemma branch_bound : (t:ℝ)^(11/15:ℝ) ≤ 26000000000000 := by
  apply le_of_pow_le_pow_left₀ (by decide : (15:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg t),
    show (11/15:ℝ)*↑(15:ℕ) = ↑(11:ℕ) by norm_num,Real.rpow_natCast]
  norm_num [t]

private lemma fan_bound : (t:ℝ)^(0.3:ℝ) ≤ (600000:ℝ)/2 := by
  apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg t),
    show (0.3:ℝ)*↑(10:ℕ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  norm_num [t]

lemma pivot_volume (hm : t^1000 ≤ m) :
    (28*(t:ℝ)+3)^(pivotRadius m + 2*rotationDepth m) ≤ m := by
  have ht : 1 ≤ (t:ℝ) := by norm_num [t]
  have hr : (pivotRadius m:ℝ) ≤ 0.83 * ell t m :=
    Nat.floor_le (by linarith only [scale_log hm])
  have ha : (rotationDepth m:ℝ) ≤ 0.045 * ell t m :=
    Nat.floor_le (by linarith only [scale_log hm])
  refine (pow_le_pow_left₀ (by positivity) step_bound _).trans ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg t),← ell_power (by decide : 1 < t) (scale_pos hm)]
  apply Real.rpow_le_rpow_of_exponent_le ht
  push_cast
  linarith only [hr,ha,scale_log hm]

lemma pivot_room (hm : t^1000 ≤ m) :
    (m:ℝ)^(0.505:ℝ)*(28*(t:ℝ)+3)^(2*rotationDepth m) <
      (26000000000000:ℝ)^(pivotRadius m-1) := by
  have ht : 1 < (t:ℝ) := by norm_num [t]
  have hp := zero_lt_one.trans ht
  have hr : 1 ≤ pivotRadius m := (by decide : 1 ≤ 2).trans (pivot_radius hm)
  have hr' : 0.83 * ell t m < (pivotRadius m:ℝ) + 1 := Nat.lt_floor_add_one _
  have ha : (rotationDepth m:ℝ) ≤ 0.045 * ell t m :=
    Nat.floor_le (by linarith only [scale_log hm])
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) step_bound _) (by positivity)) ?_
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) branch_bound _)
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
    ← ell_power (by decide : 1 < t) (scale_pos hm),← Real.rpow_mul hp.le,
    ← Real.rpow_add hp]
  apply Real.rpow_lt_rpow_of_exponent_lt ht
  rw [Nat.cast_sub hr]
  push_cast
  linarith only [ha,hr',scale_log hm]

lemma pivot_growth (hm : t^1000 ≤ m) :
    32*(m:ℝ)^(0.013:ℝ) ≤ ((600000:ℝ)/2)^rotationDepth m := by
  have ht : 1 ≤ (t:ℝ) := by norm_num [t]
  have hp := zero_lt_one.trans_le ht
  have ha : 0.045 * ell t m < (rotationDepth m:ℝ) + 1 := Nat.lt_floor_add_one _
  have h : (32:ℝ) ≤ (t:ℝ)^(0.1:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast hp.le,show (0.1:ℝ)*↑(10:ℕ) = 1 by norm_num,Real.rpow_one]
    norm_num [t]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) fan_bound _)
  rw [← Real.rpow_mul_natCast hp.le,← ell_power (by decide : 1 < t) (scale_pos hm),
    ← Real.rpow_mul hp.le,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le ht (by linarith only [ha,scale_log hm])

theorem pivot_scale (hm : t^1000 ≤ m) :
    2 ≤ pivotRadius m ∧ 1 ≤ rotationDepth m ∧
    (28*(t:ℝ)+3)^(pivotRadius m + 2*rotationDepth m) ≤ m ∧
    (m:ℝ)^(0.505:ℝ)*(28*(t:ℝ)+3)^(2*rotationDepth m) <
      (26000000000000:ℝ)^(pivotRadius m-1) ∧
    32*(m:ℝ)^(0.013:ℝ) ≤ ((600000:ℝ)/2)^rotationDepth m :=
  ⟨pivot_radius hm,rotation_depth hm,pivot_volume hm,pivot_room hm,pivot_growth hm⟩

end

end Chvatal.V49.Fast

end

/- Chvatal.V49.Fast.HallDensity -/
section

/-!
# An edge set with different degree bounds on its two sides

A Hall violation gives a positive score when the left endpoint cost
is p times the right endpoint cost. Maximizing over the edge subsets
then forces high total degree on every subset of either side. The
factor of 2p in the edge reward avoids divisions in both estimates.
-/

namespace Chvatal.V49.Fast.Hall

open Finset
open scoped Classical

noncomputable section

variable {V E : Type*} {tail head : E → V} {A : Finset E}
    {Y : Set V} {p : ℕ} {D c d : ℝ}

def score (tail head : E → V) (p : ℕ) (c d : ℝ) (A : Finset E) :=
  2 * p * (A.card : ℝ) - c * (A.image tail).card - d * (A.image head).card

def Dense (tail head : E → V) (p : ℕ) (c d : ℝ) (A : Finset E) : Prop :=
  ∀ C ⊆ A, score tail head p c d C ≤ score tail head p c d A

lemma Dense.swap (h : Dense tail head p c d A) : Dense head tail p d c A := by
  intro C hC
  have hh := h C hC
  unfold score at *
  linarith only [hh]

lemma Dense.total (h : Dense tail head p c d A) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {T : Finset V} (ht : T ⊆ A.image tail) :
    c * T.card ≤ 2 * p * ((A.filter fun e ↦ tail e ∈ T).card : ℝ) := by
  let C := A.filter fun e ↦ tail e ∉ T
  have hC : C ⊆ A := filter_subset _ _
  have hx : (C.image tail).card + T.card ≤ (A.image tail).card := by
    have hh : Disjoint (C.image tail) T := by
      refine disjoint_left.mpr ?_
      intro v hv hv'
      obtain ⟨e,he,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp he).2 hv'
    rw [← card_union_of_disjoint hh]
    exact card_le_card (union_subset (image_mono tail hC) ht)
  have he : (A.filter fun e ↦ tail e ∈ T).card + C.card = A.card :=
    card_filter_add_card_filter_not _
  have hx' : ((C.image tail).card : ℝ) + T.card ≤ (A.image tail).card := by exact_mod_cast hx
  have hy : ((C.image head).card : ℝ) ≤ (A.image head).card :=
    Nat.cast_le.mpr (card_le_card (image_mono head hC))
  have he' : ((A.filter fun e ↦ tail e ∈ T).card : ℝ) + C.card = A.card := by exact_mod_cast he
  have hs := h C hC
  unfold score at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hx' hc,mul_le_mul_of_nonneg_left hy hd,
    congrArg (fun z : ℝ ↦ 2 * p * z) he']

theorem witness [Fintype E] {X : Finset V} (hX : (↑X : Set V) ⊆ Y)
    (hdeg : ∀ y ∈ Y, D ≤ ({e | tail e = y}.ncard : ℝ)) (hD : 0 < D)
    (hsmall : ((univ.filter fun e ↦ tail e ∈ X).image head).card < X.card * p) :
    ∃ I : Finset E, I.Nonempty ∧ (↑(I.image tail) : Set V) ⊆ Y ∧
      Dense tail head p (D*p) D I := by
  let J := univ.filter fun e ↦ tail e ∈ X
  have hsub : J.image tail ⊆ X := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp he).2
  have hsum : D * X.card ≤ (J.card : ℝ) := by
    have hh (y) (hy : y ∈ X) : D ≤ ((univ.filter fun e ↦ tail e = y).card : ℝ) := by
      rw [← Set.ncard_coe_finset,show (↑(univ.filter fun e ↦ tail e = y) : Set E) =
        {e | tail e = y} by ext; simp]
      exact hdeg y (hX hy)
    have hs := sum_le_sum hh
    rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter univ X tail,
      mul_comm] at hs
    exact hs
  have hn : (J.image head).card < X.card * p := hsmall
  have hh : ((J.image head).card : ℝ) < (X.card : ℝ)*p := by exact_mod_cast hn
  have ht : ((J.image tail).card : ℝ) ≤ X.card := Nat.cast_le.mpr (card_le_card hsub)
  have hp : 0 < score tail head p (D*p) D J := by
    unfold score
    linarith only [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) p),
      mul_lt_mul_of_pos_left hh hD,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ D*p)]
  obtain ⟨I,hi,hmax⟩ := exists_max_image J.powerset (score tail head p (D*p) D)
    ⟨J,mem_powerset.mpr (Subset.refl _)⟩
  have hi' := mem_powerset.mp hi
  refine ⟨I,?_,?_,fun C hC ↦ hmax C (mem_powerset.mpr (hC.trans hi'))⟩
  · have hh' := hp.trans_le (hmax _ (mem_powerset.mpr (Subset.refl _)))
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn,score] at hh'
  · exact fun _ hy ↦ hX (hsub (image_mono tail hi' hy))

end

end Chvatal.V49.Fast.Hall

end

/- Chvatal.V49.Fast.HallGrowth -/
section

/-!
# Growth over two steps

For each direction, edges incident with the inner layer lie inside
the union of the two consecutive layers. Local sparsity bounds their
number. The two resulting inequalities lose a factor of p only once.
-/

namespace Chvatal.V49.Fast.Hall

open Finset
open scoped Classical

noncomputable section

variable {V E : Type*} [Fintype E] {tail head : E → V} {A : Finset E}
    {B : V → ℕ → Finset V} {r p : ℕ} {D L b c d : ℝ}

lemma advance (h : Dense tail head p c d A) (hd : 0 ≤ d)
    (hL : 0 < L) (hc : 10000*L*p ≤ c) (hsp : LocalHall.Sparse tail head B r L)
    (hm : ∀ x, Monotone (B x)) (hs : ∀ x n e, tail e ∈ B x n → head e ∈ B x (n+1))
    (x : V) {n : ℕ} (hn : n < r) :
    c * ((A.image tail ∩ B x n).card : ℝ) ≤
      2.001*L*p*((A.image head ∩ B x (n+1)).card : ℝ) := by
  let T := A.image tail ∩ B x n
  let U := A.image head ∩ B x (n+1)
  have hT : T ⊆ B x r := inter_subset_right.trans (hm x hn.le)
  have hU : U ⊆ B x r := inter_subset_right.trans (hm x hn)
  have hsub : (↑(A.filter fun e ↦ tail e ∈ T) : Set E) ⊆
      {e | tail e ∈ T ∪ U ∧ head e ∈ T ∪ U} := by
    intro e he
    obtain ⟨he,ht⟩ := mem_filter.mp he
    exact ⟨mem_union_left _ ht,mem_union_right _ (mem_inter.mpr
      ⟨mem_image_of_mem _ he,hs _ _ _ (mem_inter.mp ht).2⟩)⟩
  have he := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at he
  have hu : ((T ∪ U).card : ℝ) ≤ (T.card : ℝ) + U.card := by exact_mod_cast card_union_le T U
  have hc' : 0 ≤ c := le_trans (by positivity) hc
  have hl := h.total hc' hd (show T ⊆ A.image tail from inter_subset_left)
  have h₀ := (Nat.cast_le.mpr he).trans
    ((hsp x _ (union_subset hT hU)).trans (mul_le_mul_of_nonneg_left hu hL.le))
  have h₁ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) T.card)
  change c * T.card ≤ 2.001*L*p*(U.card : ℝ)
  linarith only [hl,h₁,mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (2:ℝ)*p),
    show (0:ℝ) ≤ c*T.card by positivity]

lemma two_steps {x y z : ℝ} (hx : 0 ≤ x) (hL : 0 < L) (hp : 0 < p) (hd : 0 < D)
    (hD : b^2 * (2.001*L)^2 * p ≤ D^2)
    (h₁ : D*p*x ≤ 2.001*L*p*y) (h₂ : D*y ≤ 2.001*L*p*z) : b^2*x ≤ z := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have he : D*x ≤ 2.001*L*y := by
    apply le_of_mul_le_mul_right _ hp'
    linarith only [h₁]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2.001*L)^2*p)
  linarith only [mul_le_mul_of_nonneg_right hD hx,mul_le_mul_of_nonneg_left he hd.le,
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2.001*L)]

theorem grow (h : Dense tail head p (D*p) D A)
    (hL : 0 < L) (hp : 0 < p) (hbig : 10000*L*p ≤ D) (hD : b^2 * (2.001*L)^2 * p ≤ D^2)
    (hsp : LocalHall.Sparse tail head B r L)
    (hm : ∀ x, Monotone (B x)) (hs : ∀ x n e, tail e ∈ B x n → head e ∈ B x (n+1))
    (hs' : ∀ x n e, head e ∈ B x n → tail e ∈ B x (n+1))
    (x : V) (hx : x ∈ A.image tail) (hc : x ∈ B x 0)
    (i : ℕ) (hi : 2*i ≤ r) : b^(2*i) ≤ ((A.image tail ∩ B x (2*i)).card : ℝ) := by
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hbig
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hc' := hbig.trans (le_mul_of_one_le_right hd.le hp')
  induction i with
  | zero =>
    rw [Nat.mul_zero,pow_zero]
    exact_mod_cast (show 1 ≤ (A.image tail ∩ B x 0).card from
      card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hc⟩⟩)
  | succ i ih =>
    rw [Nat.mul_succ] at hi ⊢
    rw [pow_add,mul_comm]
    have h₁ := advance h hd.le hL hc' hsp hm hs x (show 2*i < r by omega)
    have h₂ := advance h.swap (by positivity) hL hbig hsp.swap hm hs' x (show 2*i+1 < r by omega)
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg b)).trans
      (two_steps (Nat.cast_nonneg _) hL hp hd hD h₁ h₂)

end

end Chvatal.V49.Fast.Hall

end

/- Chvatal.V49.Fast.Hall -/
section

/-!
# Local Hall assignments after deleting a forbidden target

Apply Hall to p copies of every parent. A violation forces two-step
growth to radius twice the integer part of r/2, at least r-1. Thus the
entire local bound can be used without a further factor of two.
-/

namespace Chvatal.V49.Fast

open Finset Cells
open scoped Classical

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] {L b D : ℝ} {M p r : ℕ}

theorem hall_assign (tail head : E → V) (Y : Set V) (B : V → ℕ → Finset V)
    (hc : ∀ x, x ∈ B x 0) (hm : ∀ x, Monotone (B x))
    (hs : ∀ x n e, tail e ∈ B x n → head e ∈ B x (n+1))
    (hs' : ∀ x n e, head e ∈ B x n → tail e ∈ B x (n+1))
    (hdeg : ∀ y ∈ Y, D ≤ ({e | tail e = y}.ncard : ℝ))
    (hsp : LocalHall.Sparse tail head B r L) (hL : 0 < L) (hb : 2 ≤ b) (hp : 0 < p)
    (hbig : 10000 * L * (p : ℝ) ≤ D) (hD : b^2 * (2.001*L)^2 * p ≤ D^2)
    (hsmall : ∀ x, ((Y ∩ ↑(B x r)).ncard : ℝ) < b ^ (r - 1)) :
    ∃ a : ↥Y × Fin p ↪ V, ∀ u, ∃ e, tail e = u.1.val ∧ head e = a u := by
  let N (u : ↥Y × Fin p) := (univ.filter fun e ↦ tail e = u.1.val).image head
  have hall (T : Finset (↥Y × Fin p)) : T.card ≤ (T.biUnion N).card := by
    by_contra! hbad
    let X := T.image fun u ↦ u.1.val
    have hx : (↑X : Set V) ⊆ Y := by
      intro y hy
      obtain ⟨u,_,rfl⟩ := mem_image.mp hy
      exact u.1.property
    have ht : T.card ≤ X.card * p := by
      let f (u : ↥Y × Fin p) := (u.1.val,u.2)
      have hi : Function.Injective f :=
        fun _ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
      have hh : T.image f ⊆ X ×ˢ (univ : Finset (Fin p)) := by
        intro z hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨mem_image_of_mem _ hu,mem_univ _⟩
      have hh' := card_le_card hh
      rwa [card_image_of_injective _ hi,card_product,card_univ,Fintype.card_fin] at hh'
    have hN : (univ.filter fun e ↦ tail e ∈ X).image head ⊆ T.biUnion N := by
      intro y hy
      obtain ⟨e,he,rfl⟩ := mem_image.mp hy
      obtain ⟨u,hu,heq⟩ := mem_image.mp (mem_filter.mp he).2
      exact mem_biUnion.mpr ⟨u,hu,mem_image.mpr
        ⟨e,mem_filter.mpr ⟨mem_univ _,heq.symm⟩,rfl⟩⟩
    have hd : 0 < D := lt_of_lt_of_le (by positivity) hbig
    obtain ⟨I,hi,hI,hg⟩ := Hall.witness hx hdeg hd
      ((card_le_card hN).trans_lt (hbad.trans_le ht))
    obtain ⟨e,he⟩ := hi
    let x := tail e
    have hl := Hall.grow hg hL hp hbig hD hsp hm hs hs' x (mem_image_of_mem _ he) (hc x)
      (r / 2) (by omega)
    have hsub : (↑(I.image tail ∩ B x (2 * (r / 2))) : Set V) ⊆ Y ∩ ↑(B x r) := by
      intro v hv
      exact ⟨hI (mem_inter.mp hv).1,hm x (by omega) (mem_inter.mp hv).2⟩
    have hh := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset] at hh
    have hu := (hl.trans (Nat.cast_le.mpr hh)).trans_lt (hsmall x)
    exact hu.not_ge (pow_le_pow_right₀ (by linarith) (by omega))
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  refine ⟨⟨f,hi⟩,fun u ↦ ?_⟩
  obtain ⟨e,he,he'⟩ := mem_image.mp (hf u)
  exact ⟨e,(mem_filter.mp he).2,he'⟩

theorem avoiding (tail head : E → V) (K : Access V) (Y : Set V) (ban : V → V)
    (hM : 2 ≤ M) (hK : ∀ x, (K.ball x r).card ≤ M)
    (harc : ∀ e, head e ∈ K.step (tail e)) (hsp : LocalHall.Density tail head M L)
    (hdeg : ∀ y ∈ Y, D ≤ ({e | tail e = y}.ncard : ℝ))
    (hL : 0 < L) (hb : 2 ≤ b) (hp : 0 < p)
    (hbig : 10000 * L * (p : ℝ) ≤ D - 2*L) (hD : b^2 * (2.001*L)^2 * p ≤ (D - 2*L)^2)
    (hsmall : ∀ x, ((Y ∩ ↑(K.ball x r)).ncard : ℝ) < b ^ (r - 1)) :
    ∃ a : ↥Y × Fin p ↪ V, ∀ u, a u ≠ ban u.1.val ∧ ∃ e, tail e = u.1.val ∧ head e = a u := by
  let F := {e : E | head e ≠ ban (tail e)}
  let f (e : F) := tail e.val
  let g (e : F) := head e.val
  have hlist (y) (hy : y ∈ Y) : D - 2 * L ≤ ({e | f e = y}.ncard : ℝ) := by
    let A := {e : F | f e = y}
    let B := {e | tail e = y ∧ head e = ban y}
    have hs : {e | tail e = y} ⊆ Subtype.val '' A ∪ B := by
      intro e he
      change tail e = y at he
      by_cases h : head e = ban y
      · exact Or.inr ⟨he,h⟩
      · exact Or.inl ⟨⟨e,by simpa [F,he] using h⟩,he,rfl⟩
    have hc := (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hc
    have he := (hdeg y hy).trans (Nat.cast_le.mpr hc)
    rw [Nat.cast_add] at he
    exact sub_le_iff_le_add.mpr (he.trans (add_le_add le_rfl
      (hsp.multiplicity hM hL.le y (ban y))))
  have hs : LocalHall.Sparse f g K.ball r L := by
    intro x S hx
    refine le_trans ?_ (hsp S ((card_le_card hx).trans (hK x)))
    exact Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ he ↦ he)
      Subtype.val_injective.injOn)
  obtain ⟨a,ha⟩ := hall_assign f g Y K.ball (fun x ↦ K.center x 0) K.ball_mono
    (fun _ _ e he ↦ K.step_ball.mpr ⟨_,he,harc e.val⟩)
    (fun _ _ e he ↦ K.step_ball.mpr ⟨_,he,K.symm _ _ (harc e.val)⟩)
    hlist hs hL hb hp hbig hD hsmall
  refine ⟨a,fun u ↦ ?_⟩
  obtain ⟨e,he,he'⟩ := ha u
  refine ⟨?_,e.val,he,he'⟩
  rw [← he,← he']
  exact e.property

end

end Chvatal.V49.Fast

end

/- Chvatal.V49.Fast.Pivots -/
section

/-!
# Distinct pivots near the names

We use 600000 indices at each position. This round number allows
room both in the two-step Hall estimate and in the choice of the
index sequences. Three copies of the indices suffice for a position
that has two names and is also a child.
-/

namespace Chvatal.V49.Fast

open Finset SimpleGraph Quant Chvatal.Cells
open LocalHall (Triples Branches Density near_count tag_names)
open scoped Classical

variable {V E N : Type*} [Fintype V] [Fintype E] {u M : ℕ}

theorem pivots (tail head : E → V) (K : Access V) (N Y : Set V) (ban : V → V)
    (hm : t^1000 ≤ u) (hM : u ≤ M)
    (hdeg : ∀ x, ((K.step x).card : ℝ) ≤ 28*(t : ℝ)+3)
    (harc : ∀ e, head e ∈ K.step (tail e)) (hsp : Density tail head M 12)
    (hlist : ∀ y ∈ Y, (t : ℝ) ≤ ({e | tail e = y}.ncard : ℝ))
    (hy : Y ⊆ K.near N (2 * rotationDepth u))
    (hn : ∀ x, ((N ∩ ↑(K.ball x (pivotRadius u + 2 * rotationDepth u))).ncard : ℝ) ≤
      (u : ℝ) ^ (0.505 : ℝ)) :
    ∃ a : ↥Y × Fin (3 * 600000) ↪ V,
      ∀ i, a i ≠ ban i.1.val ∧ ∃ e, tail e = i.1.val ∧ head e = a i := by
  have huge : 2 ≤ M := (by decide : 2 ≤ t).trans ((scale_min hm).trans hM)
  have hv := K.volume (by positivity) hdeg
  have hb (x) : (K.ball x (pivotRadius u)).card ≤ M := by
    have hh := (hv x _).trans (pivot_volume hm)
    have hsub := K.ball_mono x (Nat.le_add_right (pivotRadius u) (2 * rotationDepth u))
    exact (card_le_card hsub).trans ((Nat.cast_le.mp hh).trans hM)
  refine Fast.avoiding (b := 26000000000000) tail head K Y ban huge hb harc hsp hlist
    (by norm_num) (by norm_num) (by decide) (by norm_num [t]) (by norm_num [t]) ?_
  intro x
  exact (near_count K N Y (fun v ↦ hv v _) (by positivity) hy hn x).trans_lt (pivot_room hm)

variable [Finite N] {F : SimpleGraph V} {B C : Set V} {β' : ℝ} {f' : ℕ}

theorem branches (T : Triples F B C β' f') (tail head : E → V) (K : Access V) (x : N → V)
    (hm : t^1000 ≤ u) (hM : u ≤ M)
    (hdeg : ∀ v, ((K.step v).card : ℝ) ≤ 28*(t : ℝ)+3)
    (harc : ∀ e, head e ∈ K.step (tail e)) (hsp : Density tail head M 12)
    (hlist : ∀ v, (t : ℝ) ≤ ({e | tail e = v}.ncard : ℝ))
    (htarget : ∀ e, head e ∈ T.centers) (hadj : ∀ e, F.Adj (tail e) (head e))
    (htriple : ∀ i, (T.side i).val ∈ K.step i.1.val)
    (hout : ∀ n, x n ∉ T.centers) (hx : ∀ v, {n | x n = v}.ncard ≤ 2)
    (hn : ∀ v, ({n | x n ∈ K.ball v (pivotRadius u + 2 * rotationDepth u)}.ncard : ℝ) ≤
      (u : ℝ) ^ (0.505 : ℝ)) :
    Nonempty (Branches T K (T.parents K x (rotationDepth u)) x
      600000 (rotationDepth u)) := by
  let Y := T.parents K x (rotationDepth u)
  have hc (v) :
      ((Set.range x ∩ ↑(K.ball v (pivotRadius u + 2 * rotationDepth u))).ncard : ℝ) ≤
        (u : ℝ) ^ (0.505 : ℝ) := by
    refine le_trans ?_ (hn v)
    refine Nat.cast_le.mpr ((Set.ncard_le_ncard ?_).trans (Set.ncard_image_le (f := x)))
    rintro y ⟨⟨n,rfl⟩, hy⟩
    exact ⟨n, hy, rfl⟩
  obtain ⟨a, ha⟩ := pivots tail head K (Set.range x) Y T.ban hm hM
    hdeg harc hsp (fun v _ => hlist v) Set.sdiff_subset hc
  have htarget' (i) : a i ∈ T.centers := by
    obtain ⟨e, _, he⟩ := (ha i).2
    exact he ▸ htarget e
  let pivot : ↥Y × Fin (3 * 600000) ↪ T.centers :=
    ⟨fun i => ⟨a i, htarget' i⟩, fun _ _ he => a.injective (congrArg Subtype.val he)⟩
  obtain ⟨tag, htag⟩ := tag_names x hx
  refine ⟨tag, htag, pivot, ?_, ?_, ?_, htriple, hout,
    fun n v hv h => ⟨⟨x n, ⟨n, rfl⟩, hv⟩, h⟩⟩
  · intro i
    obtain ⟨e, he, he'⟩ := (ha i).2
    change a i ∈ K.step i.1.val
    rw [← he, ← he']
    exact harc e
  · intro i
    obtain ⟨e, he, he'⟩ := (ha i).2
    change F.Adj i.1.val (a i)
    rw [← he, ← he']
    exact hadj e
  · intro i j hh
    exact (ha i).1 (((T.ban_side (pivot i,j)).symm).trans (congrArg T.ban hh))

end Chvatal.V49.Fast

end

/- Chvatal.V49.Fast.Network -/
section

/-!
# Access to all prescribed centers

The count into the connector set is at least twice the upper bound
on the count into the center set. Thus all centers can receive two
distinct connectors. These edges enlarge each closed neighborhood by
at most two vertices. The density estimate concerns the listed arcs.
-/

noncomputable section

namespace Chvatal.V49.Fast

open Finset SimpleGraph Quant Thinning Cells
open LocalHall (Triples Density)
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {B C : Set V} {M : ℕ}

structure Network (T : Triples F B C (5/2) f) (M : ℕ) where
  step : Access V
  target : Trial V Unit t → V
  centered : ∀ i, target i ∈ T.centers
  adjacent : ∀ i, F.Adj i.1 (target i)
  degree : ∀ v, ((step.step v).card : ℝ) ≤ 28 * (t : ℝ) + 3
  arcs : ∀ i, target i ∈ step.step i.1
  triple : ∀ i, (T.side i).val ∈ step.step i.1.val
  sparse : Density Prod.fst target M 12

private theorem network_of_arcs (T : Triples F B C (5/2) f)
    {u : Trial V Unit t → V}
    (hu : Selected F (fun _ : Unit ↦ T.centers) t M u (28 * t) 11) :
    Nonempty (Network T M) := by
  let K := Access.ofArcs Prod.fst u
  refine ⟨T.add K,u,fun i ↦ (hu.1 i).1,fun i ↦ (hu.1 i).2,?_,
    fun i ↦ mem_union_left _ (Access.arc_step Prod.fst u i),T.add_triple K,?_⟩
  · intro v
    have hdeg := Access.ofArcs_degree Prod.fst u (b := 28 * (t : ℝ) + 1)
      (by rw [add_sub_cancel_right]; exact hu.2.1) v
    change ((K.step v ∪ T.extra v).card : ℝ) ≤ _
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    refine (add_le_add hdeg (Nat.cast_le.mpr (T.extra_card v))).trans ?_
    push_cast
    linarith
  · intro X hX
    have he := hu.2.2 X hX
    rw [← Set.ncard_coe_finset] at he
    simp only [coe_filter,mem_univ,true_and] at he
    exact he.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

/-- The parameter 5/2 in the triple structure asks for counts between
one thirty-second and one twentieth of the factor degree. -/
theorem network (hdis : Disjoint B C)
    (hB : ∀ v, β * f ≤ ((B ∩ F.neighborSet v).ncard : ℝ))
    (hB' : ∀ v, ((B ∩ F.neighborSet v).ncard : ℝ) ≤ (1/20 : ℝ) * f)
    (hC : ∀ v, (1/10 : ℝ) * f ≤ ((C ∩ F.neighborSet v).ncard : ℝ))
    (hd : ∀ v, (F.neighborSet v).ncard ≤ f)
    (hs : ∀ X : Finset V, X.card ≤ M →
      ((F.induce (↑X : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * X.card) :
    ∃ T : Triples F B C (5/2) f, T.centers = B ∧ Nonempty (Network T M) := by
  obtain ⟨side,ha⟩ := Cells.assign_connectors (G := F) (R := B) (Z := C) (d := 2)
    (by norm_num [f] : 0 < (1/20 : ℝ) * f)
    (fun v _ ↦ le_trans (by push_cast; linarith) (hC v)) (fun v _ ↦ hB' v)
  have hc (v) : (5/2 : ℝ) * ((5/2)/100) * f / 2 ≤ ((B ∩ F.neighborSet v).ncard : ℝ) ∧
      ((B ∩ F.neighborSet v).ncard : ℝ) ≤ 2 * ((5/2)/100) * f :=
    ⟨le_trans (by norm_num [β,f]) (hB v),(hB' v).trans (by norm_num [f])⟩
  let T : Triples F B C (5/2) f := ⟨B,Set.Subset.rfl,hc,side,ha,hdis⟩
  obtain ⟨u,hu⟩ := Arcs.rotation (R := fun _ : Unit ↦ B) (by simp)
    (fun i j h ↦ False.elim (h (Subsingleton.elim i j))) (fun v _ ↦ hB v) hd hs
  exact ⟨T,rfl,network_of_arcs T hu⟩

end Chvatal.V49.Fast

end
end

/- Chvatal.V49.Fast.Plan -/
section

/-!
# Choosing every sequence before rotating any name

The quota on balls controls the number of nearby parents. The separate
choice of indices then allows either outcome at each rotation. Finally
the rotations are carried out on the same prescribed forest.
-/

namespace Chvatal.V49.Fast.Network

open Finset SimpleGraph Quant Chvatal.Cells
open LocalHall (Triples Branches Cover Spaced)
open scoped Classical

noncomputable section

variable {V N : Type*} [Fintype V] {F J P : SimpleGraph V} {B C : Set V}
    {T : Triples F B C (5/2) f} {M u : ℕ}

theorem enough (hm : t^1000 ≤ u) :
    32 * (2 ^ rotationDepth u * ⌊(u : ℝ) ^ (0.013 : ℝ)⌋₊) ≤ 600000 ^ rotationDepth u := by
  have hh := pivot_growth hm
  rw [div_pow,le_div_iff₀ (by positivity)] at hh
  have hc : (32 : ℝ) * ((2 : ℝ) ^ rotationDepth u * ⌊(u : ℝ) ^ (0.013 : ℝ)⌋₊) ≤
      (600000 : ℝ) ^ rotationDepth u := by
    rw [mul_comm ((2:ℝ)^_),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num : (0:ℝ) ≤ 32))
      (by positivity)).trans hh
  exact_mod_cast hc

variable (H : Fast.Network T M)

def tests (u : ℕ) (v : V) := H.step.ball v (pivotRadius u + 2 * rotationDepth u)

omit [Fintype V] in
theorem volume (hm : t^1000 ≤ u) (v : V) :
    (H.tests u v).card ≤ u :=
  Nat.cast_le.mp ((H.step.volume (by positivity) H.degree
    v _).trans (Fast.pivot_volume hm))

theorem incidence (hm : t^1000 ≤ u) (v : V) :
    {x | v ∈ H.tests u x}.ncard ≤ u := by
  have hsub : {x | v ∈ H.tests u x} ⊆ (↑(H.tests u v) : Set V) :=
    fun _ hx => H.step.symmetric hx
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_coe_finset _).le.trans (H.volume hm v))

variable [Fintype N]

theorem plan (hm : t^1000 ≤ u) (hM : u ≤ M)
    (x : N → V) (hout : ∀ n, x n ∉ T.centers) (hx : ∀ v, {n | x n = v}.ncard ≤ 2)
    (hn : ∀ v, ({n | x n ∈ H.tests u v}.ncard : ℝ) ≤ (u : ℝ) ^ (0.505 : ℝ))
    (rel : C → C → Prop) (hs : ∀ v w, rel v w → rel w v)
    (hrel : ∀ v, ({w | rel v w}.ncard : ℝ) ≤ (u : ℝ) ^ (0.013 : ℝ)) :
    ∃ (A : Branches T H.step (T.parents H.step x (rotationDepth u)) x
        (600000) (rotationDepth u)) (hR : 0 < rotationDepth u)
      (j : N → Branches.Seq (600000) (rotationDepth u)),
      ∀ n m, n ≠ m → ∀ b c, ¬ rel (A.site hR ((n,j n),b)) (A.site hR ((m,j m),c)) := by
  have hlist (v : V) : (t : ℝ) ≤ ({e : Thinning.Trial V Unit t | e.1 = v}.ncard : ℝ) := by
    let j (i : Fin t) : Thinning.Trial V Unit t := (v, (), i)
    have hi : Function.Injective j :=
      fun _ _ he => (Prod.mk.inj (Prod.mk.inj he).2).2
    have hh : Set.range j ⊆ {e : Thinning.Trial V Unit t | e.1 = v} := by
      rintro _ ⟨i, rfl⟩
      rfl
    have hc := Set.ncard_le_ncard hh
    rw [Set.ncard_range_of_injective hi, Nat.card_fin] at hc
    exact Nat.cast_le.mpr hc
  obtain ⟨A⟩ := Fast.branches T Prod.fst H.target H.step x hm hM H.degree H.arcs
    H.sparse hlist H.centered H.adjacent H.triple hout hx hn
  have hp : 0 < (600000 : ℕ) := by decide
  have hR : 0 < rotationDepth u := rotation_depth hm
  refine ⟨A, hR, ?_⟩
  exact A.choose hp hR rel hs (fun v => Nat.le_floor (hrel v))
    (enough hm)

variable {d : V → ℕ} {x : N → V} {G₀ : SimpleGraph V} (W : Fast.Network T M)

theorem finish (hm : t^1000 ≤ u) (hM : u ≤ M)
    (hle : F ≤ J) (hpre : ∀ c : T.centers, P.neighborSet c.val = ∅)
    (hd : ∀ v, 1 ≤ d v) (hd' : ∀ v ∈ C, d v = 2) (hd₂ : ∀ v, d v ≤ 2)
    (hc : Cover J P d x G₀) (hr : ∀ c, T.Fresh G₀ c)
    (hn : ∀ v, ({n | x n ∈ W.tests u v}.ncard : ℝ) ≤ (u : ℝ) ^ (0.505 : ℝ))
    (rel : C → C → Prop) (hrefl : ∀ v, rel v v) (hs : ∀ v w, rel v w → rel w v)
    (hrel : ∀ v, ({w | rel v w}.ncard : ℝ) ≤ (u : ℝ) ^ (0.013 : ℝ)) :
    ∃ H' : SimpleGraph V, Spaced J P d C rel H' := by
  obtain ⟨A, hR, j, hj⟩ := W.plan hm hM x (hc.outside T hr hd₂)
    (hc.few hd₂) hn rel hs hrel
  obtain ⟨G, b, hg⟩ := A.run hle hpre hc hr j
  let y (n) := A.site hR ((n,j n),b n)
  exact ⟨G, Cover.spaced (y := y) hg hd hd' hrefl (fun n m h => hj n m h _ _)⟩

end

end Chvatal.V49.Fast.Network

end

/- Chvatal.V49.Fast.History -/
section

/-!
# Faster growth for the rotation argument

Multiplication by 1400 at each step permits a smaller coefficient in
the bound on the history of the intervals. We can keep the earlier
independence criterion, which requires a history norm at most one
hundredth of the mass at the position. For a position of mass at least
τ, the square of its mass is at least τ times that mass. Thus omitting
such a position costs only one power of τ in the denominator.
-/

namespace Chvatal.V49.Fast

open Finset Rotations Rotations.Level
open scoped Classical

structure Bounds (t b d : ℕ) (α ρ σ τ : ℝ) : Prop where
  scale : 0 ≤ α
  offers : α*t = 2000
  pos : 0 ≤ ρ
  small : ρ ≤ 1/12
  light : 0 < τ
  history : ρ^2 ≤ 1400*σ^2
  narrow : 4*σ^2 ≤ 1
  omit_cost : 160000*σ^2 ≤ τ
  receive : α*(1+d*τ) ≤ 1/2
  spread : 16*b*d*α^2 ≤ ρ^2
  degree : t ≤ d

theorem parameters :
    Bounds Quant.t (11+1) (28*Quant.t+1) (2/10^15) (15/10^5) (1/240000) (8/10^6) := by
  constructor <;> norm_num [Quant.t]

variable {V W W' P : Type*} [Fintype V] [Fintype P]
    {L : Level V W} {L' : Level V W'} {block : V → P}
    {t b d : ℕ} {α ρ σ τ : ℝ} (hr : Bounds t b d α ρ σ τ)

include hr in
theorem kept (h : L.Invariant block σ) :
    3*L.total ≤ 4 * ∑ v with L.Keep block τ v, L.mass v := by
  let cost := fun v ↦ energy (L.history block v)
  have he : ∑ v, cost v ≤ 4*σ^2*L.total := by
    unfold cost history energy
    rw [sum_comm]
    exact h.blocks
  have ha (v : V) : τ * L.mass v ≤
      τ*(if L.Keep block τ v then L.mass v else 0) + 10000*cost v := by
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (energy_nonneg _))
    · rename_i hn
      have hh : τ ≤ L.mass v := le_of_not_gt (fun hl ↦ hn (.inl hl))
      have ht : (L.mass v/100)^2 < cost v :=
        lt_of_not_ge (fun hc ↦ hn (.inr ⟨hh,hc⟩))
      linarith only [ht,mul_le_mul_of_nonneg_right hh (L.mass_nonneg v)]
  have hk := sum_le_sum (s := univ) (fun v _ ↦ ha v)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,← mul_sum] at hk
  change τ * L.total ≤ _ at hk
  have hh := mul_le_mul_of_nonneg_right hr.omit_cost L.total_nonneg
  apply le_of_mul_le_mul_left _ hr.light
  linarith only [hk,hh,mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 40000)]

include hr in
theorem step (h : L.Invariant block σ)
    (hc : ∀ v, L'.mass v ≤ 1) (hg : 1400*L.total ≤ L'.total)
    (hs : ∀ v, Contracts L L' ρ {v})
    (hb : ∀ p, Contracts L L' ρ (block ⁻¹' {p})) :
    L'.Invariant block σ := by
  refine ⟨hc,?_,?_⟩
  · calc
      _ ≤ ∑ v, ρ * size (L.including {v}) := by
        apply sum_le_sum
        intro v _
        apply size_le (mul_nonneg hr.pos (size_nonneg _))
        rw [mul_pow,size_sq]
        exact hs v
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [hg,mul_le_mul_of_nonneg_left h.including_points hr.pos,
          mul_le_mul_of_nonneg_right hr.small L.total_nonneg,L.total_nonneg]
  · calc
      _ ≤ ∑ p, ρ^2 * energy (L.including (block ⁻¹' {p})) := sum_le_sum fun p _ ↦ hb p
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [mul_le_mul_of_nonneg_left (h.including_blocks hr.narrow) (sq_nonneg ρ),
          mul_le_mul_of_nonneg_right hr.history L.total_nonneg,
          mul_le_mul_of_nonneg_left hg (sq_nonneg σ)]

end Chvatal.V49.Fast

end

/- Chvatal.V49.Fast.Mass -/
section

/-!
# The cost of the forbidden pivots at the new rates

The local sparsity estimate applies to the tails with positive weight
and their heads. A unit of mass offers 2000 units before exclusions.
Keeping three quarters of the original mass leaves enough for growth
by a factor of 1400 after the forbidden pivots have been removed.
-/

namespace Chvatal.V49.Fast

open Finset Rotations Rotations.Level
open scoped Classical

section

variable {V E W P : Type*} [DecidableEq V] [Fintype P]
  {J : Finset E} {f g : E → V} {t b d : ℕ} {α ρ σ τ : ℝ}
  {L : Level V W} {block : V → P}

omit [Fintype P] in
lemma price_cap (hin : Bound J g d) (hr : Bounds t b d α ρ σ τ)
    (hc : ∀ v, L.mass v ≤ 1) (v : V)
    (hu : #{e ∈ J | g e = v ∧ τ ≤ L.mass (f e)} ≤ 1) :
    α * send J f g L.mass v ≤ 1/2 := by
  let S := {e ∈ J | g e = v}
  have hh : #{e ∈ S | τ ≤ L.mass (f e)} ≤ 1 := by
    simpa only [S,filter_filter] using hu
  have he : send J f g L.mass v ≤ 1 + d*τ := by
    calc
      _ ≤ ∑ e ∈ S, ((if τ ≤ L.mass (f e) then (1:ℝ) else 0) + τ) := by
        apply sum_le_sum
        intro e _
        split
        · exact (hc _).trans (le_add_of_nonneg_right hr.light.le)
        · rename_i hn
          simpa only [zero_add] using le_of_not_ge hn
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,sum_const,nsmul_eq_mul]
        exact add_le_add (by exact_mod_cast hh)
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hin v)) hr.light.le)
  exact (mul_le_mul_of_nonneg_left he hr.scale).trans hr.receive

variable [Fintype V]

lemma many_offers (h : Distribution L block τ t d J f g)
    (hi : L.Invariant block σ) (hr : Bounds t b d α ρ σ τ) :
    1500 * L.total ≤ ∑ e ∈ J, α * L.mass (f e) := by
  let S : Set V := {v | L.Keep block τ v}
  have hh (v : V) (hv : v ∈ S) :
      ∑ e ∈ J with f e = v, α * L.mass (f e) = 2000 * L.mass v := by
    calc
      _ = ∑ _e ∈ J with f _e = v, α * L.mass v :=
        sum_congr rfl fun e he ↦ by rw [(mem_filter.mp he).2]
      _ = _ := by
        rw [sum_const,h.use v hv,nsmul_eq_mul,← mul_assoc,mul_comm (t:ℝ),hr.offers]
  rw [← group_by J f]
  calc
    _ ≤ 2000 * ∑ v with L.Keep block τ v, L.mass v := by linarith [Fast.kept hr hi]
    _ = ∑ v with L.Keep block τ v, ∑ e ∈ J with f e = v, α * L.mass (f e) := by
      rw [mul_sum]
      exact sum_congr rfl fun v hv ↦ (hh v (mem_filter.mp hv).2).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun v _ _ ↦ sum_nonneg fun e _ ↦ mul_nonneg hr.scale (L.mass_nonneg _)

end

section

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    {J : Finset E} {f g : E → V} {t b d M : ℕ} {α ρ σ τ : ℝ} {x : V → ℝ}

lemma contract (h : Local J f g b M) (hf : Bound J f t) (hg : Bound J g d)
    (hr : Bounds t b d α ρ σ τ) (hx : (1+t)*(active x).card ≤ M) :
    4 * energy (give J f g α x) ≤ ρ^2 * energy x := by
  have hd : Bound J f d := fun v ↦ (hf v).trans hr.degree
  have hi : fromSet J f (active x) ⊆ J := filter_subset _ _
  have hs := sparse_energy (h.restrict hf hx) (hd.subset hi) (hg.subset hi) x
  rw [send_eq] at hs
  unfold give
  rw [energy_scale]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg α),
    mul_le_mul_of_nonneg_right hr.spread (energy_nonneg x)]

end

section

variable {V E W P : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq W]
    [Fintype V] [Fintype P] {block : V → P}
    {L : Level V W} {J : Finset E} {f g : E → V} {R : Finset (V × V)}
    {t b d M : ℕ} {α ρ σ τ : ℝ} {S : Finset (E × W)} {z : E × W → V} {Z : Finset V}

lemma next_cap (h : Distribution L block τ t d J f g) (hi : L.Invariant block σ)
    (hr : Bounds t b d α ρ σ τ) (hh : Bound R Prod.snd 2)
    (hs : S ⊆ L.tickets J f) (hz : ∀ i ∈ S, (g i.1,z i) ∈ R) (v : V) :
    (L.advance f hr.scale S z).mass v ≤ 1 := by
  have he := route (p := fun i ↦ g i.1) (w := L.price α) hs
    (fun i ↦ mul_nonneg hr.scale (L.nonneg _)) hz (L.pivot_mass J f g α) v
  apply he.trans
  rw [← sum_row]
  calc
    _ ≤ ∑ _x ∈ row R v, (1:ℝ)/2 := sum_le_sum fun x _ ↦
      price_cap h.incoming hr hi.cap x (h.unique x)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hh' : ((row R v).card : ℝ) ≤ 2 := by exact_mod_cast row_card hh v
      linarith

lemma next_contract (h : Distribution L block τ t d J f g) (ho : Local J f g b M)
    (hr : Bounds t b d α ρ σ τ) (hl : Bound R Prod.fst 2) (hh : Bound R Prod.snd 2)
    (hs : S ⊆ L.tickets J f) (hz : ∀ i ∈ S, (g i.1,z i) ∈ R)
    (U : Set V) (hu : (1+t)*(active (L.including U)).card ≤ M) :
    L.Contracts (L.advance f hr.scale S z) ρ U := by
  apply (energy_mono ((L.advance f hr.scale S z).trail_nonneg U)
    (advance_trail hr.scale hs hz U)).trans
  apply (energy_send hl hh _).trans
  norm_num
  exact contract ho h.out h.incoming hr hu

lemma lost_mass (h : Distribution L block τ t d J f g) (hs : Local J f g b M)
    (hr : Bounds t b d α ρ σ τ) (hh : Bound R Prod.snd 2)
    (v : V) (hx : (1+t)*(active (L.including {v})).card ≤ M) :
    ∑ i ∈ L.tickets J f with g i.1 ∈ insert v (row R v), L.marked f α {v} i ≤
      3 * (ρ * size (L.including {v})) := by
  refine charged_near (p := fun i : E × W ↦ g i.1) hh ?_ (mul_nonneg hr.pos (size_nonneg _)) v
  intro x
  rw [L.pivot_marked]
  apply (entry_le_size _ x).trans
  apply size_le (mul_nonneg hr.pos (size_nonneg _))
  rw [mul_pow,size_sq]
  have hc := contract hs h.out h.incoming hr hx
  linarith only [hc,energy_nonneg (give J f g α (L.including {v}))]

theorem growth (h : Distribution L block τ t d J f g) (hs : Local J f g b M)
    (hi : L.Invariant block σ) (hr : Bounds t b d α ρ σ τ) (hh : Bound R Prod.snd 2)
    (hz : Z.card ≤ 2*L.total)
    (hx : ∀ v, (1+t)*(active (L.including {v})).card ≤ M) :
    1400 * L.total ≤ ∑ i ∈ good (L.tickets J f) (fun i ↦ g i.1) (L.record f) R Z, L.price α i := by
  let T := L.tickets J f
  let p := fun i : E × W ↦ g i.1
  have hc (v : V) : ∑ i ∈ T with p i = v, L.price α i ≤ 1/2 :=
    (L.pivot_mass J f g α v).trans_le (price_cap h.incoming hr hi.cap v (h.unique v))
  have hz' := charge hc Z
  have hm := sum_le_sum (s := univ) (fun v _ ↦ lost_mass h hs hr hh v (hx v))
  rw [← mul_sum,← mul_sum] at hm
  have hl := loss R Z p (L.record f) (L.price α) (fun i ↦ mul_nonneg hr.scale (L.nonneg _))
    (L.tickets J f) (fun v ↦ L.marked f α {v}) (fun v ↦ L.marked_nonneg f hr.scale {v})
    (fun v i hv ↦ ite_eq_left ⟨v,hv,rfl⟩)
  rw [L.total_price] at hl
  have h₁ := mul_le_mul_of_nonneg_left hi.including_points hr.pos
  have h₂ := mul_le_mul_of_nonneg_right hr.small L.total_nonneg
  dsimp only [T,p] at hz' hl
  linarith only [many_offers h hi hr,hl,hm,hz',hz,h₁,h₂,L.total_nonneg]

end

end Chvatal.V49.Fast

end

/- Chvatal.V49.Fast.Iteration -/
section

/-!
# An upper bound on the number of blocked starts

The size of the witness type can grow at every step. Only the
positions carrying history from a given small set enter the
application of sparsity.
-/

namespace Chvatal.V49.Fast

open Finset Rotations
open scoped Classical

section

variable {V P W : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
  {H : SimpleGraph V} {A : Set V} {T Z F : Finset V}
  {block : V → P} {N K t b d M i B : ℕ} {α ρ σ τ : ℝ}
  {g : Copy V t → V} {L : Level V W} (D : Arena H A T Z F block K N)

theorem advance (hi : i < N) (hk : 1 ≤ K) (hk' : K ≤ B)
    (hm : (1+t)*B ≤ M) (hr : Bounds t (b+1) (d+1) α ρ σ τ)
    (hl : Lists H A b d M g) (he : Expands H A t)
    (h : D.Realizes i L) (hx : L.Invariant block σ)
    (hz : Z.card ≤ 2*L.total) (hs : L.Small K B) :
    ∃ L' : Level V (Copy V t × W), D.Realizes (i+1) L' ∧ L'.Invariant block σ ∧
      1400*L.total ≤ L'.total ∧ L'.Small K ((1+2*t)*B) := by
  have hind : H.IsIndepSet {v | L.Frequent block τ v} :=
    L.independent hr.light D.near fun x y hxy a ha c hc ↦
      D.common i hi x y hxy _ _ (h x a ha) (h y c hc)
  obtain ⟨J,g',hd,ho,ha⟩ := hl.offers he hind
  let S := good (L.tickets J Prod.fst) (fun a ↦ g' a.1) (L.record Prod.fst) D.cuts Z
  have hsub : S ⊆ L.tickets J Prod.fst := filter_subset _ _
  obtain ⟨z,hz',hreal⟩ := D.choose hi h ha (S := S) (Subset.refl _) hr.scale
  let L' := L.advance Prod.fst hr.scale S z
  have bound (U : Set V) (hu : U.ncard ≤ K) :
      (1+t)*(active (L.including U)).card ≤ M :=
    (Nat.mul_le_mul_left _ (hs U hu)).trans hm
  have point (v : V) : ({v} : Set V).ncard ≤ K := by simpa using hk
  have hg : 1400*L.total ≤ L'.total := by
    unfold L'
    rw [Level.advance_total]
    exact Fast.growth hd ho hx hr D.into hz (fun v ↦ bound _ (point v))
  refine ⟨L',hreal,?_,hg,hs.step hk' hd.out D.out hr.scale hsub hz'⟩
  apply Fast.step hr hx
    (Fast.next_cap hd hx hr D.into hsub hz') hg
  · exact fun v ↦ Fast.next_contract hd ho hr D.out D.into hsub hz' _ (bound _ (point v))
  · exact fun p ↦ Fast.next_contract hd ho hr D.out D.into hsub hz' _ (bound _ (D.size p))

end

section

universe u

variable {V : Type u} {P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
  {H : SimpleGraph V} {A : Set V} {T Z F : Finset V}
  {block : V → P} {N K t b d M : ℕ} {α ρ σ τ : ℝ}
  {g : Copy V t → V} (D : Arena H A T Z F block K N)

include D in
theorem capacity (hk : 1 ≤ K) (hm : (1+t)*((1+2*t)^N*K) ≤ M)
    (hr : Bounds t (b+1) (d+1) α ρ σ τ)
    (hl : Lists H A b d M g) (he : Expands H A t)
    (hz : Z.card ≤ 2*T.card) :
    1400^N * T.card ≤ F.card := by
  have grow (i : ℕ) (hi : i ≤ N) : ∃ (W : Type u) (L : Level V W),
      D.Realizes i L ∧ L.Invariant block σ ∧ (1400:ℝ)^i * T.card ≤ L.total ∧
        L.Small K ((1+2*t)^i*K) := by
    induction i with
    | zero =>
      rw [pow_zero,pow_zero,one_mul,one_mul]
      refine ⟨V,Level.seed T,?_,Level.seed_invariant T block σ,(Level.seed_total T).ge,
        Level.seed_small T K⟩
      intro v a ha
      apply D.start v
      by_contra hv
      simp [Level.seed,hv] at ha
    | succ i ih =>
      have h' := Nat.le_of_succ_le hi
      obtain ⟨W,L,h,hx,hg,hs⟩ := ih h'
      have hi' : 1 ≤ (1+2*t)^i := Nat.one_le_pow _ _ (by omega)
      have hk' : K ≤ (1+2*t)^i*K := Nat.le_mul_of_pos_left K hi'
      have hm' := (Nat.mul_le_mul_left (1+t)
        (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (show 0 < 1+2*t by omega) h'))).trans hm
      have hz' : Z.card ≤ 2*L.total := by
        have h₂ : (1:ℝ) ≤ 1400^i := one_le_pow₀ (by norm_num)
        have h₃ : (Z.card : ℝ) ≤ 2*T.card := by exact_mod_cast hz
        linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) T.card)]
      obtain ⟨L',h',hx',hg',hs'⟩ := Fast.advance D hi hk hk' hm' hr hl he h hx hz' hs
      refine ⟨_,L',h',hx',?_,?_⟩
      · rw [pow_succ]
        linarith
      · rwa [pow_succ',mul_assoc]
  obtain ⟨W,L,h,hx,hg,_⟩ := grow N le_rfl
  have hc := Level.total_le F hx (fun v i hi ↦ D.confined N le_rfl _ _ (h v i hi))
  exact_mod_cast hg.trans hc

end

end Chvatal.V49.Fast

end

/- Chvatal.V49.Fast.Escape -/
section

/-!
# Escape with bounded incidence

A watched vertex lies in at most u tests, each of size at most u.
Thus its zone has size at most u squared. Retaining the ordinary
obstruction as well lets the rotation geometry use its original
hypotheses while the final contradiction uses the sharper bound.
-/

namespace Chvatal.V49.Fast

open Finset Rotations
open scoped Classical

variable {S B V M : Type*} {X : System S B V M} {F : Finset (Finset V)} {k u N : ℕ}
    {I Q : Finset B} {s : S} {L : Finset M} {root : B} {W T : Finset V}

lemma zone_bound (h₁ : ∀ U ∈ F, U.card ≤ u)
    (h₂ : ∀ v, #{U ∈ F | v ∈ U} ≤ u) (v : V) :
    (zone F v).card ≤ u^2 := by
  let D := {U ∈ F | v ∈ U}
  calc
    _ ≤ ∑ U ∈ D, U.card := card_biUnion_le
    _ ≤ ∑ _U ∈ D, u := sum_le_sum fun U hU ↦ h₁ U (mem_filter.mp hU).1
    _ = D.card*u := by rw [sum_const,smul_eq_mul]
    _ ≤ u*u := Nat.mul_le_mul_right _ (h₂ v)
    _ = _ := (sq u).symm

theorem obstruction (hf : X.Feasible F k I s) (hk : 0 < k)
    (hm : ∀ t, ¬ X.Feasible F k (insert root I) t)
    (h₁ : ∀ U ∈ F, U.card ≤ u) (h₂ : ∀ v, #{U ∈ F | v ∈ U} ≤ u) :
    ∃ t L Q W, X.Obstruction F k u t L Q W ∧ W.card ≤ u^2*(Q.card + L.card) := by
  obtain ⟨t,L,h,hmax⟩ := System.maximal hf hk hm
  let Q := X.sources F k I t L root
  let Y := X.watched t L Q
  have hy : Y.card ≤ Q.card + L.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hs : (Y.biUnion (zone F)).card ≤ u^2*(Q.card + L.card) := by
    calc
      _ ≤ ∑ v ∈ Y, (zone F v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ Y, u^2 := sum_le_sum fun v _ ↦ zone_bound h₁ h₂ v
      _ = u^2*Y.card := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hy
  refine ⟨t,L,Q,Y.biUnion (zone F),⟨h.usable,?_,?_,?_⟩,hs⟩
  · have hn : root ∉ I := fun hi ↦ hm s (by rwa [insert_eq_of_mem hi])
    have hn' : root ∉ X.occupied F k I t L := fun hi ↦ hn (X.occupied_sub _ _ _ _ _ hi)
    unfold Q System.sources
    rw [card_insert_of_notMem hn']
    have := h.size
    omega
  · apply hs.trans
    apply Nat.mul_le_mul_right
    by_cases hu : u = 0
    · simp [hu]
    rw [pow_succ u 2]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hu)
  · intro m hn hu hi
    by_contra he
    exact hmax ⟨t,m,System.candidate_of_escape h hn hu hi he⟩

theorem assign [Fintype B] [Nonempty S] (X : System S B V M) (hk : 0 < k)
    (h₁ : ∀ U ∈ F, U.card ≤ u) (h₂ : ∀ v, #{U ∈ F | v ∈ U} ≤ u)
    (hescape : ∀ s L Q W, X.Obstruction F k u s L Q W →
      W.card ≤ u^2*(Q.card + L.card) → False) :
    ∃ s, X.Feasible F k univ s := by
  have grow (I : Finset B) : ∃ s, X.Feasible F k I s := by
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨s⟩ := ‹Nonempty S›
      exact ⟨s,fun _ _ ↦ by simp [System.occupants]⟩
    | @insert root I _ ih =>
      obtain ⟨s,hs⟩ := ih
      by_contra! h
      obtain ⟨t,L,Q,W,ht,hw⟩ := obstruction hs hk h h₁ h₂
      exact hescape _ _ _ _ ht hw
  exact grow _

lemma impossible (h : X.Obstruction F k u s L Q W) (hsmall : W.card ≤ u^2*(Q.card + L.card))
    (hk : 0 < k) (hn : 6*u^2 < 1400^N)
    (ht : Q.card ≤ 3*T.card) (hc : 1400^N*T.card ≤ W.card) : False := by
  have hh := h.many
  have hl : L.card ≤ Q.card := by
    have := Nat.le_mul_of_pos_left L.card hk
    omega
  have hp : 0 < T.card := by omega
  have h₁ := Nat.mul_le_mul_left (u^2) (show Q.card + L.card ≤ 6*T.card by omega)
  have h₂ := Nat.mul_lt_mul_of_pos_right hn hp
  have h₃ := hc.trans (hsmall.trans h₁)
  rw [← Nat.mul_assoc,Nat.mul_comm (u^2) 6] at h₃
  exact h₂.not_ge h₃

end Chvatal.V49.Fast

end

/- Chvatal.V49.Fast.Assignment -/
section

/-!
# Assigning the positions of all names

The direct thinning argument chooses t offers at each position.
Its bounds on degree and local density are precisely the inputs to
the faster iteration. An obstruction would then force strictly more
positions in its watched set than can belong to all the tests there.
-/

namespace Chvatal.V49.Fast

open Finset Rotations Quant
open scoped Classical

variable {V P S M B : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    {u k K N m : ℕ} {G H : SimpleGraph V} {A : Set V}
    {X : System S B V M} {F : Finset (Finset V)}

theorem lists (hGH : G ≤ H)
    (hd : ∀ v, (G.neighborSet v).ncard ≤ f)
    (hl : ∀ v, β * (f : ℝ) ≤ (A ∩ G.neighborSet v).ncard)
    (hs : ∀ U : Finset V, U.card ≤ m →
      ((G.induce (↑U : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * U.card) :
    ∃ g : Copy V t → V, Lists H A 11 (28*t) m g := by
  obtain ⟨g,ha,hb,hc⟩ := Arcs.rotation (R := fun _ : Unit ↦ A) (by simp)
    (by intro i j hn; exact (hn (Subsingleton.elim _ _)).elim) (fun v _ ↦ hl v) hd hs
  refine ⟨g,fun i ↦ ⟨(ha i).1,hGH (ha i).2⟩,?_,?_⟩
  · intro v
    have hh : #{i ∈ (univ : Finset (Copy V t)) | i.1 = v ∨ g i = v} ≤ 28*t := by exact_mod_cast hb v
    refine le_trans (card_le_card ?_) hh
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,.inr (mem_filter.mp hi).2⟩
  · intro U hU
    exact_mod_cast hc U hU

theorem quota [Fintype B] [Nonempty S]
    (hGH : G ≤ H) (he : Expands H A t)
    (hd : ∀ v, (G.neighborSet v).ncard ≤ f)
    (hl : ∀ v, β * (f : ℝ) ≤ (A ∩ G.neighborSet v).ncard)
    (hs : ∀ U : Finset V, U.card ≤ (1+t)*((1+2*t)^N*K) →
      ((G.induce (↑U : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * U.card)
    (hk : 0 < k) (hK : 1 ≤ K) (hn : 6*u^2 < 1400^N)
    (h₁ : ∀ U ∈ F, U.card ≤ u) (h₂ : ∀ v, #{U ∈ F | v ∈ U} ≤ u)
    (geometry : ∀ s L Q W, X.Obstruction F k u s L Q W →
      ∃ (T Z : Finset V) (block : V → P), Q.card ≤ 3*T.card ∧ Z.card ≤ 2*T.card ∧
        Nonempty (Arena H A T Z W block K N)) :
    ∃ s, X.Feasible F k univ s := by
  obtain ⟨g,hg⟩ := lists hGH hd hl hs
  apply Fast.assign X hk h₁
  · intro v
    convert h₂ v using 2
    congr!
  intro s L Q W h hw
  obtain ⟨T,Z,block,ht,hz,⟨D⟩⟩ := geometry s L Q W h
  exact Fast.impossible h hw hk hn ht (capacity D hK le_rfl parameters hg he hz)

end Chvatal.V49.Fast

end

/- Chvatal.V49.Fast.Scale -/
section

/-!
# Numerical scales for the short-cover quota

The number of rounds costs at most a constant times m to the
power 0.001. After paying for the square-root radius this leaves
a factor of m to the power 0.004 for rounding and the other constants.
-/

namespace Chvatal.V49.Fast

open Quant Chvatal.Cells

noncomputable section

variable {m : ℕ}

lemma depth_bound (hm : t^1000 ≤ m) :
    (depth m : ℝ) + 1 ≤ 30000 * (m:ℝ)^(0.001:ℝ) := by
  have hh : 1 ≤ (m:ℝ) := by exact_mod_cast scale_pos hm
  have ht : 2 ≤ (t:ℝ) := by norm_num [t]
  have hb : (1:ℝ)/2 ≤ Real.log t := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) ht)
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith only [h]
  have he : ell t m * Real.log t = Real.log m :=
    div_mul_cancel₀ _ (show Real.log t ≠ 0 by linarith only [hb])
  have hl := Real.log_le_rpow_div (Nat.cast_nonneg (α := ℝ) m)
    (by norm_num : (0:ℝ) < 0.001)
  rw [le_div_iff₀ (by norm_num)] at hl
  have hh' := mul_le_mul_of_nonneg_left hb (show 0 ≤ ell t m by linarith only [scale_log hm])
  rw [he] at hh'
  linarith only [hl,hh',depth_upper hm,Real.one_le_rpow hh (by norm_num : (0:ℝ) ≤ 0.001)]

lemma scale_gap (hm : t^1000 ≤ m) : 100000000 ≤ (m:ℝ)^(0.004:ℝ) := by
  have ht : 1 ≤ (t:ℝ) := by norm_num [t]
  rw [← ell_power (by decide : 1 < t) (scale_pos hm),← Real.rpow_mul (Nat.cast_nonneg t)]
  refine le_trans (b := (t:ℝ) ^ (1:ℝ)) (by norm_num [t]) ?_
  exact Real.rpow_le_rpow_of_exponent_le ht (by linarith only [scale_log hm])

lemma radius_pos (hm : t^1000 ≤ m) : 1 ≤ ⌈Real.sqrt m⌉₊ - 1 := by
  have h : 4 ≤ (m:ℝ) := by exact_mod_cast (by decide : 4 ≤ t).trans (scale_min hm)
  clear hm
  have hs : 2 ≤ Real.sqrt m :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [h])
  have ha : 2 ≤ ⌈Real.sqrt m⌉₊ := by exact_mod_cast hs.trans (Nat.le_ceil _)
  omega

lemma quota_loss (hm : t^1000 ≤ m) :
    6*((depth m+1)*4)*((⌈Real.sqrt m⌉₊ - 1+2+1)*2) ≤ ⌊(m:ℝ)^(0.505:ℝ)/2⌋₊ := by
  have hr : 1 ≤ (m:ℝ) := by exact_mod_cast scale_pos hm
  have hp := zero_lt_one.trans_le hr
  have hn := depth_bound hm
  have hbig := scale_gap hm
  clear hm
  have hs : 1 ≤ Real.sqrt m :=
    (Real.le_sqrt (by norm_num) hp.le).mpr (by simpa using hr)
  have hh : (((⌈Real.sqrt m⌉₊ - 1+2+1)*2 : ℕ) : ℝ) ≤ 10 * (m:ℝ)^(0.5:ℝ) := by
    rw [show (0.5:ℝ) = 1/2 by norm_num,← Real.sqrt_eq_rpow]
    have hb : ⌈Real.sqrt m⌉₊ - 1+2+1 ≤ ⌈Real.sqrt m⌉₊ + 3 := by omega
    refine (Nat.cast_le.mpr (Nat.mul_le_mul_right 2 hb)).trans ?_
    push_cast
    linarith only [hs,Nat.ceil_lt_add_one (Real.sqrt_nonneg (m:ℝ))]
  have hh' := mul_le_mul hn hh (by positivity) (by positivity)
  have hg := mul_le_mul_of_nonneg_right hbig
    (mul_nonneg (Real.rpow_nonneg hp.le (0.001:ℝ)) (Real.rpow_nonneg hp.le (0.5:ℝ)))
  rw [← Real.rpow_add hp,← Real.rpow_add hp,
    show (0.004:ℝ) + (0.001 + 0.5) = 0.505 by norm_num] at hg
  rw [Real.rpow_add hp (0.001:ℝ) (0.5:ℝ)] at hg
  apply Nat.le_floor
  push_cast
  push_cast at hh'
  linarith only [hh',hg,mul_nonneg (Real.rpow_nonneg hp.le (0.001:ℝ))
    (Real.rpow_nonneg hp.le (0.5:ℝ))]

theorem quota_scale_at (hm : t^1000 ≤ m) :
    1 ≤ ⌈Real.sqrt m⌉₊ - 1 ∧ 0 < ⌊(m:ℝ)^(0.505:ℝ)/2⌋₊ ∧
    6*m^2 < 1400^depth m ∧
    6*((depth m+1)*4)*((⌈Real.sqrt m⌉₊ - 1+2+1)*2) ≤ ⌊(m:ℝ)^(0.505:ℝ)/2⌋₊ ∧
    (1+t)*((1+2*t)^depth m * ((2*(⌈Real.sqrt m⌉₊ - 1+2))*2)) ≤ m^14 :=
  ⟨radius_pos hm,lt_of_lt_of_le (by positivity) (quota_loss hm),scale_capacity hm,
    quota_loss hm,sparse_cost hm⟩

theorem quota_scale (hm : t^1000 ≤ m) :
    ∃ n : ℕ, 1 ≤ ⌈Real.sqrt m⌉₊ - 1 ∧ 0 < ⌊(m:ℝ)^(0.505:ℝ)/2⌋₊ ∧
      6*m^2 < 1400^n ∧
      6*((n+1)*4)*((⌈Real.sqrt m⌉₊ - 1+2+1)*2) ≤ ⌊(m:ℝ)^(0.505:ℝ)/2⌋₊ ∧
      (1+t)*((1+2*t)^n * ((2*(⌈Real.sqrt m⌉₊ - 1+2))*2)) ≤ m^14 :=
  ⟨depth m,quota_scale_at hm⟩

end

end Chvatal.V49.Fast

end

/- Chvatal.V49.Fast.OpenScale -/
section

/-!
# Sampling bounds at the finite opening threshold

At density m to the power −0.496 an enlarged test has expected size
at most four times m to the power 0.504. The remaining factor of
m to the power 0.001 is at least the expansion parameter. It pays
both the cost of the new names and the constants in the tail bounds.
-/

namespace Chvatal.V49.Fast

open Join.Sample LocalHall

variable {m : ℕ} {s : ℝ}

lemma opening_root (hm : Quant.t ^ 1000 ≤ m) :
    (Quant.t : ℝ) ≤ (m : ℝ) ^ (0.001 : ℝ) := by
  have hh : (Quant.t : ℝ) ^ (1000 : ℕ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr := Real.rpow_le_rpow (by positivity) hh (show (0 : ℝ) ≤ 0.001 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    show (↑(1000 : ℕ) : ℝ) * 0.001 = 1 by norm_num,Real.rpow_one] at hr
  exact hr

private lemma opening_gap (hs : 1 ≤ s) (h : 1000000 ≤ s ^ (0.001 : ℝ)) {u v : ℝ}
    (huv : u + 0.001 ≤ v) : 1000000 * s ^ u ≤ s ^ v := by
  have hp := zero_lt_one.trans_le hs
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp.le u)).trans ?_
  rw [← Real.rpow_add hp,add_comm]
  exact Real.rpow_le_rpow_of_exponent_le hs huv

private lemma opening_tail (hlarge : 256 ≤ s) (h : 1000000 ≤ s ^ (0.001 : ℝ)) :
    Real.exp (-(s ^ (0.003 : ℝ))) ≤ 1 / (Real.exp 1 * (20 * s^3 + 1)) := by
  have hs : 1 ≤ s := by linarith
  have hp := zero_lt_one.trans_le hs
  have he : s ^ (0.001 : ℝ) ≤ Real.exp (s ^ (0.001 : ℝ)) := by
    linarith only [Real.add_one_le_exp (s ^ (0.001 : ℝ))]
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) he
    (show (0 : ℝ) ≤ 4000 by norm_num)
  rw [← Real.rpow_mul hp.le, ← Real.exp_mul,
    show (0.001 : ℝ) * 4000 = (↑(4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hh
  have hpoly : 20 * s^3 + 1 ≤ s^4 := by
    rw [pow_succ]
    linarith only [one_le_pow₀ (n := 3) hs,
      mul_le_mul_of_nonneg_left hlarge (pow_nonneg hp.le 3)]
  rw [Real.exp_neg,one_div]
  refine (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr ?_
  refine (mul_le_mul_of_nonneg_left (hpoly.trans hh) (Real.exp_pos 1).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [h,opening_gap hs h (show (0.001 : ℝ) + 0.001 ≤ 0.003 by norm_num)]

private lemma opening_parameters (hm : 256 ≤ m) (h : 1000000 ≤ (m : ℝ) ^ (0.001 : ℝ)) :
    ∃ r p, OpeningScale m r p ∧
      8 * (2 * p * ((4 * m : ℕ) : ℝ)) ≤ (m : ℝ) ^ (0.505 : ℝ) / 2 := by
  let r := ⌈Real.sqrt m⌉₊ / 8
  let p := (m : ℝ) ^ (-0.496 : ℝ)
  have hm₁ : 1 ≤ m := by omega
  have hs : 1 ≤ (m : ℝ) := by exact_mod_cast hm₁
  have hp := zero_lt_one.trans_le hs
  have hroot : 16 ≤ Real.sqrt m :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact_mod_cast hm)
  have hceil : 16 ≤ ⌈Real.sqrt m⌉₊ := by
    exact_mod_cast hroot.trans (Nat.le_ceil _)
  have hle : ⌈Real.sqrt m⌉₊ ≤ m :=
    Nat.ceil_le.mpr ((Real.sqrt_le_iff).mpr ⟨hp.le, by nlinarith⟩)
  have hr : (m : ℝ) ^ (0.5 : ℝ) ≤ 16 * (r : ℝ) := by
    rw [show (0.5 : ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    refine (Nat.le_ceil _).trans ?_
    have : ⌈Real.sqrt m⌉₊ ≤ 16 * r := by unfold r; omega
    exact_mod_cast this
  have hd : Real.exp (-((m : ℝ) ^ (0.003 : ℝ))) ≤
      1 / (Real.exp 1 * (((20 * m^3 : ℕ) : ℝ) + 1)) := by
    push_cast
    exact opening_tail (by exact_mod_cast hm) h
  have hquota : 8 * (2 * p * ((4 * m : ℕ) : ℝ)) ≤ (m : ℝ) ^ (0.505 : ℝ) / 2 := by
    have hh := opening_gap hs h (show (0.504 : ℝ) + 0.001 ≤ 0.505 by norm_num)
    have hpm : p * m = (m : ℝ) ^ (0.504 : ℝ) := by
      unfold p
      rw [← Real.rpow_add_one hp.ne', show (-0.496 : ℝ) + 1 = 0.504 by norm_num]
    push_cast
    linarith only [hh,hpm,Real.rpow_nonneg hp.le (0.504 : ℝ)]
  refine ⟨r,p,⟨by unfold p; positivity,
    Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num),hm₁,
    by unfold r; omega,by unfold r; omega,?_,?_,?_⟩,hquota⟩
  · exact hquota.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hs (by norm_num)) (by norm_num))
  · refine (Real.exp_le_exp.mpr ?_).trans hd
    have hh := opening_gap hs h (show (0.003 : ℝ) + 0.001 ≤ 0.004 by norm_num)
    have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ p by unfold p; positivity)
    unfold p at hr' ⊢
    rw [← Real.rpow_add hp,show (-0.496 : ℝ) + 0.5 = 0.004 by norm_num] at hr'
    linarith only [hh,hr',Real.rpow_nonneg hp.le (0.003 : ℝ)]
  · refine (Real.exp_le_exp.mpr ?_).trans hd
    have hh := opening_gap hs h (show (0.003 : ℝ) + 0.001 ≤ 0.008 by norm_num)
    have hpm : p^2 * m = (m : ℝ) ^ (0.008 : ℝ) := by
      unfold p
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add_one hp.ne',
        show (-0.496 : ℝ) * (↑(2 : ℕ) : ℝ) + 1 = 0.008 by norm_num]
    unfold rate
    push_cast
    linarith only [hh,hpm,Real.rpow_nonneg hp.le (0.003 : ℝ)]

private lemma opening_min {q n : ℕ} (hm : q ^ n ≤ m) (hn : n ≠ 0) : q ≤ m :=
  (Nat.le_self_pow hn q).trans hm

theorem opening_scale (hm : Quant.t ^ 1000 ≤ m) :
    ∃ r p, OpeningScale m r p ∧
      8 * (2 * p * ((4 * m : ℕ) : ℝ)) ≤ (m : ℝ) ^ (0.505 : ℝ) / 2 := by
  have ht := opening_min hm (by decide)
  exact opening_parameters ((by norm_num [Quant.t] : 256 ≤ Quant.t).trans ht)
    ((by norm_num [Quant.t] : 1000000 ≤ (Quant.t : ℝ)).trans (opening_root hm))

end Chvatal.V49.Fast

end

/- Chvatal.V49.Fast.Open -/
section

/-!
# Opening a cover at the numerical threshold

A sample cuts every long path and every cycle while preserving the
matching. Each test spends at most half its end allowance on the
names already assigned and at most half on the cuts.
-/

noncomputable section

namespace Chvatal.V49.Fast

open SimpleGraph Strands Covers Finset Rotations
open LocalHall (Cover OpeningScale opening_draw count_broken NewNames position positioned
  broken broken_sub broken_size safe_small broken_prescribed)
open scoped Classical

universe v

def ShortForest {V : Type v} [DecidableEq V] (H P : SimpleGraph V) (d : V → ℕ)
    (tests : Finset (Finset V)) (m : ℕ) : Prop :=
  ∃ (N : Type v) (_ : Fintype N) (_ : DecidableEq N) (x : N → V) (W : SimpleGraph V),
    Cover H P d x W ∧
    (∀ X ∈ tests, ({i | x i ∈ X}.ncard : ℝ) ≤ (m : ℝ) ^ (0.505 : ℝ)) ∧
    ∀ x, {y | W.Reachable x y}.ncard ≤ 4 * ⌈Real.sqrt m⌉₊ + 1

def ShortQuota (β γ : ℝ) (t f m M : ℕ) : Prop :=
  ∀ {V : Type v} [Fintype V] [DecidableEq V] {F H P : SimpleGraph V} {A : Set V} {d : V → ℕ}
    (tests : Finset (Finset V)), F ≤ H → P ≤ H →
    (∀ x, (P.neighborSet x).ncard ≤ 1) → (∀ x ∈ A, P.neighborSet x = ∅) →
    (∀ x, 1 ≤ d x ∧ d x ≤ 2) → (∀ x ∈ A, d x = 2) →
    (∀ x, (P.neighborSet x).Nonempty → d x = 2) →
    Expands H A t → (∀ x, (F.neighborSet x).ncard ≤ f) →
    (∀ x, β * (f : ℝ) ≤ (A ∩ F.neighborSet x).ncard) →
    (∀ S : Finset V, S.card ≤ M → ((F.induce (↑S : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * S.card) →
    (∀ X ∈ tests, X.card ≤ m) → (∀ x, #{X ∈ tests | x ∈ X} ≤ m) →
    ShortForest H P d tests m

def Opening (m : ℕ) : Prop :=
  ∀ {V N : Type v} [Fintype V] [DecidableEq V] [Fintype N] [DecidableEq N]
    {H W P : SimpleGraph V} {d : V → ℕ} (tests : Finset (Finset V)) (n : N → V),
    P ≤ W → W ≤ H → (∀ x, (P.neighborSet x).ncard ≤ 1) →
    (∀ x, 1 ≤ d x ∧ d x ≤ 2) → Safe W (⌈Real.sqrt m⌉₊ - 1) →
    (∀ x, (W.neighborSet x).ncard + {i | n i = x}.ncard = d x) →
    (∀ U ∈ tests, #{i | n i ∈ U} ≤ ⌊(m : ℝ) ^ (0.505 : ℝ) / 2⌋₊) →
    (∀ X ∈ tests, X.card ≤ m) → (∀ x, #{X ∈ tests | x ∈ X} ≤ m) →
    ShortForest H P d tests m

private theorem open_with_scale {m r : ℕ} {p : ℝ} (sc : OpeningScale m r p)
    (he : 8 * (2 * p * ((4 * m : ℕ) : ℝ)) ≤ (m : ℝ) ^ (0.505 : ℝ) / 2) :
    Opening.{v} m := by
  intro V N _ _ _ _ H G P d tests n hp hg hm hd hs hc hf ht ht'
  have hl : Linear G := by
    intro x
    have := (hd x).2
    have := hc x
    omega
  obtain ⟨S,hit,hquota⟩ := opening_draw sc hl ht
    (fun x ↦ (ht' x).trans (Nat.le_self_pow (by decide : 2 ≠ 0) m))
  let W := broken G P S
  have hw : W ≤ G := broken_sub _ _ _
  have small (x) : {y | W.Reachable x y}.ncard ≤ ⌈Real.sqrt m⌉₊ - 1 :=
    (broken_size hl hm S hit x).trans sc.small
  have ha := safe_small (hs.anti hw) small
  have hdeg (x) : (W.neighborSet x).ncard ≤ d x := by
    exact (Set.ncard_le_ncard (fun _ h ↦ hw h)).trans
      ((Nat.le_add_right _ _).trans_eq (hc x))
  refine ⟨NewNames W d, inferInstance, inferInstance, position W d, W,
    positioned (hw.trans hg) (broken_prescribed hp S) ha hdeg, ?_, fun x ↦ ?_⟩
  · intro X hX
    have hh := count_broken (S := S) n hl (fun x ↦ (hd x).2) hc X P
    refine (Nat.cast_le.mpr hh).trans ?_
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have h₁ := (Nat.cast_le.mpr (hf X hX)).trans (Nat.floor_le (by positivity))
    have h₂ := (mul_le_mul_of_nonneg_left (hquota X hX) (by norm_num : (0 : ℝ) ≤ 8)).trans he
    linarith only [h₁,h₂]
  · have := small x
    omega

theorem opening {m : ℕ} (hm : Quant.t ^ 1000 ≤ m) : Opening.{v} m := by
  obtain ⟨r,p,sc,he⟩ := opening_scale hm
  exact open_with_scale sc he

end Chvatal.V49.Fast

end
end

/- Chvatal.V49.Fast.Quota -/
section

/-!
# Short paths with the numerical bound on end incidences

The graph may already contain prescribed edges. Demand one allows a
vertex to have a personal leaf outside the graph. Every test receives
at most half its allowance from the initial positions. Opening the
cycles and shortening long paths consumes the other half.
-/

namespace Chvatal.V49.Fast

open Finset SimpleGraph Quant Covers
open scoped Classical

universe v

variable {m M : ℕ}

private lemma min_width (a : ℕ) : 1 ≤ 2*(a+2)*2 := by omega

set_option maxHeartbeats 800000 in
theorem short_quota (hm : t^1000 ≤ m) (hM : m^14 ≤ M) :
    Fast.ShortQuota.{v} β γ t f m M := by
  obtain ⟨n,ha,hk,hn,hs,hsize⟩ := Fast.quota_scale hm
  intro V _ _ F H P A d tests hF hP hmatch hmiss hd hd' _ he hdeg hl hdens h₁ h₂
  let T : Setup V := ⟨H,P,d,⌈Real.sqrt m⌉₊ - 1,fun v ↦ (hd v).2⟩
  obtain ⟨G,hG⟩ := best_exists T hP hmatch (fun v ↦ (hd v).1)
  obtain ⟨N,inst,hs'⟩ := hG.named
  let : Fintype N := inst
  let : Nonempty (State T N) := hs'
  have hK : 1 ≤ width T * 2 := min_width T.radius
  obtain ⟨s,hq⟩ := Fast.quota (X := system T N ((n+1)*4)) (P := V)
    (K := width T * 2) (N := n) (u := m) (k := ⌊(m:ℝ)^(0.505:ℝ)/2⌋₊)
    (G := F) (H := H) (A := A) (F := tests)
    hF he hdeg hl (fun X hX ↦ hdens X (hX.trans (hsize.trans hM))) hk hK hn h₁ h₂
    (fun _ _ _ _ h ↦ geometry (T := T) (n := n) ha hd' hmiss hs h)
  apply Fast.opening hm tests s.pos s.best.keep s.best.sub hmatch hd s.best.safe s.count _ h₁ h₂
  intro X hx
  apply le_trans _ (hq X hx)
  apply card_le_card
  intro i hi
  exact in_occupants _ _ _ _ (mem_filter.mp hi).2

end Chvatal.V49.Fast

end

/- Chvatal.V49.Fast.Restriction -/
section

/-! # Preserving the numerical quota when the centers are set aside -/

noncomputable section

namespace Chvatal.V49.Fast

open LocalHall SimpleGraph Finset Rotations Strands
open scoped Classical

universe v

variable {V : Type v} [Fintype V] {D A : Set V} {H F P : SimpleGraph V} {d : V → ℕ}
    {f t M u : ℕ} {β γ : ℝ}

theorem restrict_quota (q : Fast.ShortQuota.{v} β γ t f u M)
    (tests : V → Finset V) (hf : F ≤ H) (hp : P ≤ H)
    (hmatch : ∀ x, (P.neighborSet x).ncard ≤ 1) (hmiss : ∀ x ∈ A, P.neighborSet x = ∅)
    (hd : ∀ x, 1 ≤ d x ∧ d x ≤ 2) (ha : ∀ x ∈ A, d x = 2)
    (hdp : ∀ x, (P.neighborSet x).Nonempty → d x = 2)
    (he : Expands H A t) (hdeg : ∀ x, (F.neighborSet x).ncard ≤ f)
    (hl : ∀ x, β * (f : ℝ) ≤ (A ∩ F.neighborSet x).ncard)
    (hs : ∀ S : Finset V, S.card ≤ M → ((F.induce (↑S : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * S.card)
    (h₁ : ∀ i, (tests i).card ≤ u) (h₂ : ∀ x, {i | x ∈ tests i}.ncard ≤ u)
    (hD : A ⊆ D) (hsup : ∀ x y, P.Adj x y → x ∈ D) :
    ∃ (N : Type v) (_ : Fintype N) (x : N → V) (W : SimpleGraph V),
      W ≤ H ∧ P ≤ W ∧ W.IsAcyclic ∧
      (∀ a ∈ D, (W.neighborSet a).ncard + ∑ n, hit a (x n) = d a) ∧
      (∀ a ∉ D, W.neighborSet a = ∅) ∧ (∀ n, x n ∈ D) ∧
      ∀ i, ({n | x n ∈ tests i}.ncard : ℝ) ≤ (u : ℝ) ^ (0.505 : ℝ) := by
  let S := univ.image (fun i => test D (tests i))
  have hm (x : D) (hx : x ∈ target D A) : ((P.induce D).neighborSet x) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hh : y.val ∈ P.neighborSet x.val := hy
    rw [hmiss _ hx] at hh
    exact hh
  have hc : Fast.ShortForest (H.induce D) (P.induce D) (fun v => d v.val) S u := by
    refine q (F := F.induce D) (A := target D A) S (fun _ _ h => hf h)
      (fun _ _ h => hp h) (fun x => (restrict_degree _).trans (hmatch _)) hm
      (fun x => hd _) (fun x hx => ha _ hx) ?_ (restrict_expansion he hD)
      (fun x => (restrict_degree _).trans (hdeg _))
      (fun x => (hl _).trans (Nat.cast_le.mpr (restrict_lower hD x)))
      (restrict_sparse hs) ?_ ?_
    · rintro x ⟨y,hy⟩
      exact hdp _ ⟨y.val,hy⟩
    · intro X hX
      obtain ⟨i,_,rfl⟩ := mem_image.mp hX
      exact (test_size _ _).trans (h₁ i)
    · intro x
      exact test_count tests h₂ x
  obtain ⟨N,_,_,x,W,hw,hn,_⟩ := hc
  let e := Function.Embedding.subtype D
  refine ⟨N, inferInstance, fun n => (x n).val, W.map e, map_induced_le hw.sub,
    le_map_induced hw.prescribed hsup, map_acyclic e hw.acyclic, ?_,
    fun _ h => map_empty h, fun n => (x n).property, ?_⟩
  · intro a ha
    let v : D := ⟨a,ha⟩
    change ((W.map e).neighborSet (e v)).ncard + ∑ n, hit (e v) (e (x n)) = d (e v)
    rw [neighborSet_map, Set.ncard_image_of_injective _ e.injective]
    have hh (n) : hit (e v) (e (x n)) = hit v (x n) := by
      by_cases h : v = x n
      · rw [h, hit_self, hit_self]
      · rw [hit_zero h, hit_zero (e.injective.ne h)]
    simp_rw [hh]
    exact hw.degree v
  · intro i
    have hh := hn (test D (tests i)) (mem_image_of_mem _ (mem_univ i))
    simpa only [test_mem] using hh

end Chvatal.V49.Fast

end
end

/- Chvatal.V49.Fast.Spaced -/
section

/-!
# A spaced cover at the numerical parameters

Take every vertex of B as a center, and assign two different neighbors
in C to each center. A prescribed edge joining these neighbors stands
for the triple until the centers are restored. The short cover respects
all these edges as well as the original matching.
-/

namespace Chvatal.V49.Fast

open Finset SimpleGraph Quant Strands Rotations
open LocalHall (Prescription Spaced Cover)
open scoped Classical

noncomputable section

universe v

variable {V : Type v} [Fintype V] {A B C : Set V} {J F P : SimpleGraph V} {d : V → ℕ}
    {M u : ℕ}

set_option maxHeartbeats 800000 in
theorem spaced (hm : t^1000 ≤ u) (hM : u^14 ≤ M)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) (hle : F ≤ J)
    (he : Expands J A t) (hdeg : ∀ x, (F.neighborSet x).ncard ≤ f)
    (hl : ∀ x, β * (f : ℝ) ≤ (A ∩ F.neighborSet x).ncard)
    (hB : ∀ x, β * (f : ℝ) ≤ (B ∩ F.neighborSet x).ncard)
    (hB' : ∀ x, ((B ∩ F.neighborSet x).ncard : ℝ) ≤ (1/20 : ℝ) * f)
    (hC : ∀ x, (1/10 : ℝ) * f ≤ ((C ∩ F.neighborSet x).ncard : ℝ))
    (hs : ∀ S : Finset V, S.card ≤ M → ((F.induce (↑S : Set V)).edgeSet.ncard : ℝ) ≤ γ * f * S.card)
    (hp : Prescription P d A B C)
    (rel : C → C → Prop) (hrefl : ∀ v, rel v v) (hsym : ∀ v w, rel v w → rel w v)
    (hrel : ∀ v, ({w | rel v w}.ncard : ℝ) ≤ (u : ℝ) ^ (0.013 : ℝ)) :
    ∃ H, Spaced (J ⊔ P) P d C rel H := by
  obtain ⟨T,_,⟨W⟩⟩ := Fast.network hbc hB hB' hC hdeg hs
  have q : Fast.ShortQuota.{v} β γ t f u M := Fast.short_quota hm hM
  have hM' : u ≤ M := (Nat.le_self_pow (by decide : 14 ≠ 0) u).trans hM
  have exp : Expands (J ⊔ P ⊔ T.duos) A t := by
    intro I hi
    have hh : J.IsIndepSet I := J.isIndepSet_iff.mpr fun x hx y hy hxy hadj =>
      (J ⊔ P ⊔ T.duos).isIndepSet_iff.mp hi hx hy hxy (.inl (.inl hadj))
    refine (he _ hh).trans (Set.ncard_le_ncard ?_)
    rintro x ⟨hx,y,hy,hyx⟩
    exact ⟨hx,y,hy,.inl (.inl hyx)⟩
  have hmiss (x) (hx : x ∈ C) := hp.missing _ (Or.inr hx)
  have hfull (x) (hx : (P ⊔ T.duos).neighborSet x |>.Nonempty) : d x = 2 := by
    obtain ⟨y,h | h⟩ := hx
    · exact hp.prescribed _ ⟨_,h⟩
    · exact hp.full _ (Or.inr (T.duo_mem h))
  have hsup (x y) (h : (P ⊔ T.duos).Adj x y) : x ∈ T.centersᶜ := by
    rcases h with h | h
    · exact fun hc => hp.outside _ _ h (Or.inl (Or.inr (T.subset hc)))
    · exact T.out (T.duo_mem h)
  obtain ⟨N,_,x,H,hsub,hpres,hacy,hcount,hiso,hout,hn⟩ :=
    Fast.restrict_quota (P := P ⊔ T.duos) (H := J ⊔ P ⊔ T.duos) q (W.tests u)
      (hle.trans (le_sup_left.trans le_sup_left)) (sup_le_sup_right le_sup_right _)
      (T.prescribed_matching hp.matching hmiss)
      (T.prescribed_missing hac (fun _ hx => hp.missing _ (.inl (.inl hx))))
      hp.degree (fun _ hx => hp.full _ (.inl (.inl hx))) hfull exp hdeg hl hs
      (W.volume hm) (W.incidence hm)
      (fun _ ha hc => Set.disjoint_left.mp hab ha (T.subset hc)) hsup
  obtain ⟨G,hG,hpG,haG,hdG,hfG⟩ := T.restore (hle.trans le_sup_left) hmiss hsub hpres hacy
    (fun c => hiso _ (fun h => h c.property))
  have hc : Cover (J ⊔ P) P d x G := by
    refine ⟨hG,hpG,haG,?_⟩
    intro v
    by_cases hv : v ∈ T.centers
    · let c : T.centers := ⟨v,hv⟩
      have hh : G.neighborSet v = {T.left c,T.right c} := (T.fresh_iff _ _).mp (hfG c)
      rw [hh, Set.ncard_pair (T.lr _ _), hp.full _ (.inl (.inr (T.subset hv))),
        sum_eq_zero (fun n _ => hit_zero (fun h : v = x n => hout n (h ▸ hv))), add_zero]
    · rw [hdG _ hv]
      exact hcount _ hv
  exact W.finish hm hM' (hle.trans le_sup_left)
    (fun c => hp.missing _ (.inl (.inr (T.subset c.property)))) (fun v => (hp.degree v).1)
    (fun v hv => hp.full _ (.inr hv)) (fun v => (hp.degree v).2)
    hc hfG hn rel hrefl hsym hrel

end

end Chvatal.V49.Fast

end
