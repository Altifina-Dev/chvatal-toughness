import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Covering a finite set of targets with short trials

A deterministic form of the trial argument in Section 3.4. At each
iteration we choose a trial which covers the required fraction of the
remaining targets. The proof uses no independence between trials.
-/

namespace Chvatal.Cuts

open Finset
open scoped Classical

variable {P E : Type*} {ρ : ℝ} {a : ℕ}

noncomputable def hits (H : E → P → Prop) (Q : Finset P) (F : Finset E) :=
  {p ∈ Q | ∃ e ∈ F, H e p}

noncomputable def misses (H : E → P → Prop) (Q : Finset P) (F : Finset E) :=
  {p ∈ Q | ¬ ∃ e ∈ F, H e p}

/-- Each step removes a fraction ρ. -/
theorem amplify (H : E → P → Prop) (U : Finset P)
    (h : ∀ Q ⊆ U, ∃ F : Finset E, F.card ≤ a ∧ ρ * Q.card ≤ ((hits H Q F).card : ℝ))
    (k : ℕ) : ∃ T : Finset E, T.card ≤ k * a ∧
      ((misses H U T).card : ℝ) ≤ Real.exp (-(k : ℝ) * ρ) * U.card := by
  induction k with
  | zero => exact ⟨∅,by simp, by simp [misses]⟩
  | succ k ih =>
    obtain ⟨T,ht,he⟩ := ih
    let Q := misses H U T
    obtain ⟨F,hF,hc⟩ := h Q (filter_subset _ _)
    refine ⟨T ∪ F,(card_union_le _ _).trans (by rw [Nat.succ_mul]; omega),?_⟩
    have eq : misses H U (T ∪ F) = misses H Q F := by
      ext p
      simp only [misses, Q, mem_filter, mem_union]
      grind
    have hn : (hits H Q F).card + (misses H Q F).card = Q.card :=
      card_filter_add_card_filter_not _
    have hr : ((hits H Q F).card : ℝ) + (misses H Q F).card = Q.card := by
      exact_mod_cast hn
    rw [eq, Nat.cast_succ, show -((k : ℝ) + 1) * ρ = -ρ + -(k : ℝ) * ρ by ring,
      Real.exp_add, mul_assoc]
    have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-ρ))
      (Nat.cast_nonneg (α := ℝ) Q.card)
    exact le_trans (show ((misses H Q F).card : ℝ) ≤ Real.exp (-ρ) * Q.card by
      linarith only [hr,hc,hl]) (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)

theorem full_cover (H : E → P → Prop) (U : Finset P)
    (h : ∀ Q ⊆ U, ∃ F : Finset E, F.card ≤ a ∧ ρ * Q.card ≤ ((hits H Q F).card : ℝ))
    {k : ℕ} (hk : (U.card : ℝ) < Real.exp ((k : ℝ) * ρ)) :
    ∃ T : Finset E, T.card ≤ k * a ∧ ∀ p ∈ U, ∃ e ∈ T, H e p := by
  obtain ⟨T,ht,he⟩ := amplify H U h k
  have hn : ((misses H U T).card : ℝ) < 1 := by
    refine he.trans_lt ?_
    rw [neg_mul, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
    exact hk
  have hh : (misses H U T).card < 1 := by exact_mod_cast hn
  refine ⟨T,ht,?_⟩
  intro p hp
  by_contra hb
  have he' : (misses H U T).Nonempty := ⟨p,mem_filter.mpr ⟨hp,hb⟩⟩
  have := card_pos.mpr he'
  omega

/-- Some column inherits the common lower bound on row density. -/
theorem popular {j : ℕ} (hj : 0 < j) (Q : Finset P) (r : P → Fin j → Prop)
    (h : ∀ p ∈ Q, ρ * j ≤ (#{i | r p i} : ℝ)) :
    ∃ i, ρ * Q.card ≤ (#{p ∈ Q | r p i} : ℝ) := by
  by_contra! hn
  have hi : (univ : Finset (Fin j)).Nonempty := ⟨⟨0,hj⟩,mem_univ _⟩
  have ha := sum_lt_sum_of_nonempty hi (fun i _ ↦ hn i)
  have hb := sum_le_sum h
  have hc : ∑ p ∈ Q, (#{i | r p i} : ℝ) = ∑ i, (#{p ∈ Q | r p i} : ℝ) := by
    simp only [← sum_boole]
    exact sum_comm
  rw [hc, sum_const, nsmul_eq_mul] at hb
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at ha
  linarith

end Chvatal.Cuts
