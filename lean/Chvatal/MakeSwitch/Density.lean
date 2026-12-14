import Chvatal.MakeSwitch.Volume
import Chvatal.MakeSwitch.Budget
import Mathlib.Tactic.FieldSimp

/-!
# Extracting the expanding patch by a weighted density maximum

Use the weight p(n) = 2 - 1/(1 + floor(log₂ n)). It lies between 1 and 2.
Whenever the order doubles, the increase is at least the reciprocal of
a quadratic in the logarithm of the smaller order. This discrete weight
gives the small-set estimate directly at the scales used by the search.
-/

namespace Chvatal.MakeSwitch

open SimpleGraph Schedule

noncomputable def penalty (n : ℕ) : ℝ := 2 - 1 / ((Nat.log 2 n : ℝ) + 1)

lemma penalty_ge (n : ℕ) : 1 ≤ penalty n := by
  have hn : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  unfold penalty
  have h : 1 / ((Nat.log 2 n : ℝ) + 1) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

lemma penalty_le (n : ℕ) : penalty n ≤ 2 :=
  sub_le_self _ (by positivity)

lemma penalty_mono : Monotone penalty := by
  intro u n h
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add_left (by exact_mod_cast Nat.log_mono_right (b := 2) h) _

lemma penalty_gap {u n : ℕ} (hu : 0 < u) (hn : 2 * u ≤ n) :
    1 ≤ (penalty n - penalty u) * (196 * ((band u : ℝ) + 1) ^ 2) := by
  let L : ℝ := Nat.log 2 u
  have hl : 0 ≤ L := by unfold L; positivity
  have hl' : L + 2 ≤ 14 * ((band u : ℝ) + 1) := by
    have h : Nat.log 2 u + 2 ≤ 14 * (band u + 1) := by
      unfold band
      rw [show 4096 = 2 ^ 12 by rfl, Nat.log_pow_left]
      omega
    unfold L
    exact_mod_cast h
  have hd : (L + 1) * (L + 2) ≤ 196 * ((band u : ℝ) + 1) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ L + 2) hl' 2]
  have he : penalty (2 * u) - penalty u = 1 / ((L + 1) * (L + 2)) := by
    unfold penalty
    rw [Nat.mul_comm 2, Nat.log_mul_base (by decide : 1 < 2) hu.ne', Nat.cast_add, Nat.cast_one]
    change (2 - 1 / (L + 1 + 1)) - (2 - 1 / (L + 1)) = _
    field_simp
    ring
  calc
    _ = (penalty (2 * u) - penalty u) * ((L + 1) * (L + 2)) := by
      rw [he, one_div, inv_mul_cancel₀ (by positivity)]
    _ ≤ _ := mul_le_mul (sub_le_sub_right (penalty_mono hn) _) hd (by positivity)
      (sub_nonneg.mpr (penalty_mono (by omega)))

variable {V : Type*} [Fintype V] {H G : SimpleGraph V} {W Z U : Set V} {d t : ℕ}

noncomputable def score (H : SimpleGraph V) (X : Set V) : ℝ :=
  volume H X / ((X.ncard : ℝ) * penalty X.ncard)

lemma score_nonneg (H : SimpleGraph V) (X : Set V) : 0 ≤ score H X :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (zero_le_one.trans (penalty_ge _)))

lemma score_eq (H : SimpleGraph V) (X : Set V) :
    (volume H X : ℝ) = score H X * X.ncard * penalty X.ncard := by
  rcases X.eq_empty_or_nonempty with he | hn
  · simp [he, volume, arcs]
  have hn' : 0 < (X.ncard : ℝ) := by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hn
  have hp := lt_of_lt_of_le zero_lt_one (penalty_ge X.ncard)
  rw [score, mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- Absolute maximality on the selected set is all that is needed for the
degree and cut estimates. -/
def Densest (H : SimpleGraph V) (Z : Set V) : Prop :=
  ∀ U ⊆ Z, (volume H U : ℝ) ≤ score H Z * U.ncard * penalty U.ncard

lemma exists_densest (hw : W.Nonempty) (dense : t * W.ncard ≤ 4 * d * volume H W) :
    ∃ Z ⊆ W, Z.Nonempty ∧ Densest H Z ∧ (t : ℝ) ≤ 8 * d * score H Z := by
  classical
  let S := {Z : Set V | Z ⊆ W ∧ Z.Nonempty}
  obtain ⟨Z, ⟨hZ, hn⟩, hmax⟩ := Set.Finite.exists_maximalFor
    (score H) S (Set.toFinite _) ⟨W, Set.Subset.rfl, hw⟩
  have maxbound (X) (hx : X ⊆ W) :
      (volume H X : ℝ) ≤ score H Z * X.ncard * penalty X.ncard := by
    rcases X.eq_empty_or_nonempty with he | hn'
    · simp [he, volume, arcs]
    have hle : score H X ≤ score H Z := le_of_not_gt fun h ↦
      h.not_ge (hmax (show X ∈ S from ⟨hx, hn'⟩) h.le)
    rw [score_eq H X]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
      (zero_le_one.trans (penalty_ge _))
  refine ⟨Z, hZ, hn, fun U hu ↦ maxbound U (hu.trans hZ), ?_⟩
  have hp : (0 : ℝ) < W.ncard := by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hw
  have hρ := score_nonneg H Z
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ 4 * (d : ℝ) * volume H W := by exact_mod_cast dense
    _ ≤ 4 * (d : ℝ) * (score H Z * W.ncard * 2) := by
      exact mul_le_mul_of_nonneg_left ((maxbound W Set.Subset.rfl).trans
        (mul_le_mul_of_nonneg_left (penalty_le _) (by positivity))) (by positivity)
    _ = _ := by ring

lemma Densest.upper (hm : Densest H Z) (hu : U ⊆ Z) :
    (volume H U : ℝ) ≤ score H Z * U.ncard * penalty Z.ncard :=
  (hm U hu).trans (mul_le_mul_of_nonneg_left (penalty_mono (Set.ncard_le_ncard hu))
    (mul_nonneg (score_nonneg _ _) (Nat.cast_nonneg _)))

lemma Densest.degree (hm : Densest H Z) (ht : (t : ℝ) ≤ 8 * d * score H Z)
    (x : V) (hx : x ∈ Z) : t ≤ 16 * d * (H.neighborSet x ∩ Z).ncard := by
  have hs : ((Z \ {x}).ncard : ℝ) + 1 = Z.ncard := by
    exact_mod_cast Set.ncard_sdiff_singleton_add_one hx
  have hv : (volume H Z : ℝ) = volume H (Z \ {x}) + 2 * (H.neighborSet x ∩ Z).ncard := by
    exact_mod_cast volume_delete H hx
  have hu := hm.upper (show Z \ {x} ⊆ Z from Set.sdiff_subset)
  have hc : score H Z * penalty Z.ncard ≤ 2 * (H.neighborSet x ∩ Z).ncard := by
    have he := score_eq H Z
    rw [← hs] at he
    linarith
  have hρ := (le_mul_of_one_le_right (score_nonneg H Z) (penalty_ge Z.ncard)).trans hc
  have h : (t : ℝ) ≤ 16 * d * (H.neighborSet x ∩ Z).ncard := by
    linarith [mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg (α := ℝ) d)]
  exact_mod_cast h

lemma Densest.cut (hm : Densest H Z) (ht : (t : ℝ) ≤ 8 * d * score H Z)
    (hu : U ⊆ Z) (hn : 0 < U.ncard) (hhalf : 2 * U.ncard ≤ Z.ncard) :
    t * U.ncard ≤ 3136 * d * (band U.ncard + 1) ^ 2 * arcs H U (Z \ U) := by
  let ρ := score H Z
  let L := 196 * ((band U.ncard : ℝ) + 1) ^ 2
  have hρ : 0 ≤ ρ := score_nonneg _ _
  have hL : 0 ≤ L := by unfold L; positivity
  have hv : (volume H Z : ℝ) = volume H U + volume H (Z \ U) + 2 * arcs H U (Z \ U) := by
    exact_mod_cast volume_split H hu
  have hs : ((Z \ U).ncard : ℝ) + U.ncard = Z.ncard := by
    exact_mod_cast Set.ncard_sdiff_add_ncard_of_subset hu
  have hc : ρ * U.ncard * (penalty Z.ncard - penalty U.ncard) ≤
      2 * arcs H U (Z \ U) := by
    have he := score_eq H Z
    have h₂ := hm.upper (show Z \ U ⊆ Z from Set.sdiff_subset)
    have h₁ := hm U hu
    rw [← hs] at he
    unfold ρ
    linarith
  have h : (t : ℝ) * U.ncard ≤ 3136 * d * ((band U.ncard : ℝ) + 1) ^ 2 * arcs H U (Z \ U) :=
    calc
      _ ≤ 8 * d * ρ * U.ncard := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
      _ ≤ 8 * d * ρ * U.ncard * ((penalty Z.ncard - penalty U.ncard) * L) :=
        le_mul_of_one_le_right (by positivity) (penalty_gap hn hhalf)
      _ = 8 * d * (ρ * U.ncard * (penalty Z.ncard - penalty U.ncard)) * L := by ring
      _ ≤ 8 * d * (2 * arcs H U (Z \ U)) * L := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by positivity)) hL
      _ = _ := by unfold L; ring
  exact_mod_cast h

end Chvatal.MakeSwitch
