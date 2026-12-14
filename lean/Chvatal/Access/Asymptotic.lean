import Chvatal.Access.Patch

/-!
# Real degree fractions and logarithmic bounds for a patch
-/

namespace Chvatal

open SimpleGraph MakeSwitch Access

universe u

private lemma convert_log {a b k n : ℕ} (hn : 0 < n)
    (h : a ≤ b * (Nat.log 2 n + 1) ^ k) :
    (a : ℝ) ≤ b / Real.log 2 ^ k * Real.log (8 * n) ^ k := by
  calc
    _ ≤ (b : ℝ) * ((Nat.log 2 n : ℝ) + 1) ^ k := by exact_mod_cast h
    _ ≤ (b : ℝ) * (Real.log (8 * n) / Real.log 2) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (binary_bound hn) _) (by positivity)
    _ = _ := by rw [div_pow]; ring

/-- Lemma 9.2. The same three constants suffice for every finite nonempty
graph in the chosen universe, and for every subset meeting the degree bound. -/
theorem patch_access {a : ℝ} (ha : 0 < a) :
    ∃ B M f₀ : ℝ, 0 < B ∧ 0 < M ∧ 0 < f₀ ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) (S : Set V)
        (f : ℝ), f₀ ≤ f →
        (∀ x, a * f ≤ ((G.neighborSet x ∩ S).ncard : ℝ)) →
        (∀ x, ((G.neighborSet x).ncard : ℝ) ≤ f) →
        ∃ T : ∀ x : ↥(Sᶜ), AccessedSwitch G x.val,
          (∀ x, (T x).switch.vertices ⊆ S ∧ (T x).vertices \ {x.val} ⊆ S ∧
            (((T x).vertices \ {x.val}).ncard : ℝ) ≤ B * Real.log (8 * Fintype.card V) ^ 4) ∧
          ∀ z ∈ S, ({x | z ∈ (T x).vertices}.ncard : ℝ) ≤
            M * Real.log (8 * Fintype.card V) ^ 5 := by
  obtain ⟨d, hd, he⟩ := reciprocal a ha
  let L := coefficient (denominator (4 * d))
  let K := 2 * (d * (2 * d + 1)) * L
  have hL : 0 < L := by unfold L coefficient; omega
  have hK : 0 < K := by unfold K; positivity
  have ht := threshold_pos (show 0 < 4 * d by positivity)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨L / Real.log 2 ^ 4, K / Real.log 2 ^ 5, threshold (4 * d),
    by positivity, by positivity, by positivity, ?_⟩
  intro V _ _ G S f hf lo hi
  have hp : 0 < f := lt_of_lt_of_le (by exact_mod_cast ht) hf
  have hlo (x) : ⌊f⌋₊ ≤ d * (G.neighborSet x ∩ S).ncard := by
    have h : f ≤ d * ((G.neighborSet x ∩ S).ncard : ℝ) := calc
      _ ≤ (d * a) * f := le_mul_of_one_le_left hp.le he
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (lo x) (by positivity)
    exact_mod_cast (Nat.floor_le hp.le).trans h
  obtain ⟨T, cap⟩ := patch hd (Nat.le_floor hf) hlo (fun x ↦ Nat.le_floor (hi x))
  have hn : 0 < Fintype.card V := Fintype.card_pos
  refine ⟨fun x ↦ (T x).item, fun x ↦ ⟨(T x).inside, (T x).subset,
    convert_log hn (T x).small⟩, fun z hz ↦ convert_log hn ?_⟩
  have hs : {x | z ∈ (T x).item.vertices} ⊆ {x | z ∈ (T x).support} :=
    fun x h ↦ ⟨h, fun he ↦ x.property ((show z = x.val from he) ▸ hz)⟩
  refine (Set.ncard_le_ncard hs).trans ((cap z).trans_eq ?_)
  unfold loadBound sizeBound K L
  ring

end Chvatal
