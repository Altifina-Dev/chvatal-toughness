import Chvatal.Join.Network

/-!
# Summing the deletion bound

An affected endpoint belongs to only one graph's scope. Interior marks
are enlarged along the lists before restricting to scopes. Linearity
of the cost in these two counts lets us sum over all graphs, including
when a list crosses between their scopes.
-/

namespace Chvatal.Join

open Finset ShortTrees Conflict
open scoped Classical

variable {V I : Type*} [DecidableEq V] {r : Parameters}

lemma Parameters.fee_mono (r : Parameters) {u v u' v' : ℝ} (hu : u ≤ u') (hv : v ≤ v') :
    r.fee u v ≤ r.fee u' v' := by
  have hm : (0 : ℝ) ≤ r.m := by positivity
  exact add_le_add (div_le_div_of_nonneg_right
    (add_le_add (add_le_add hu hv) (div_le_div_of_nonneg_right hu r.hμ.le)) r.ht.le)
    (div_le_div_of_nonneg_right (add_le_add hu
      (div_le_div_of_nonneg_right hv r.hlam.le)) hm)

lemma Parameters.total [Fintype I] (r : Parameters) (u v : I → ℝ) {h : ℝ}
    (hh : 0 ≤ h) (hu : (∑ i, u i) ≤ 4 * h)
    (hv : (∑ i, v i) ≤ 4 * h * (1 + r.D)) :
    (∑ k : I × Fin r.j, r.fee (u k.1) (v k.1)) ≤ h := by
  calc
    _ = r.j * (∑ i, r.fee (u i) (v i)) := by
      rw [Fintype.sum_prod_type, mul_sum]
      simp [nsmul_eq_mul]
    _ = r.j * r.fee (∑ i, u i) (∑ i, v i) := by
      simp only [fee, sum_add_distrib, div_eq_mul_inv, ← sum_mul]
    _ ≤ r.j * r.fee (4 * h) (4 * h * (1 + r.D)) :=
      mul_le_mul_of_nonneg_left (r.fee_mono hu hv) (by positivity)
    _ = (4 * (r.j : ℝ) * ((2 + r.D + 1 / r.μ) / r.t +
        (1 + (1 + r.D) / r.lam) / r.m)) * h := by unfold fee; ring
    _ ≤ h := (mul_le_mul_of_nonneg_right r.cost hh).trans (one_mul h).le

namespace Family

variable [Fintype I] (D : Family r V I)

lemma scope_count (X : Finset V) :
    (∑ i, ((X ∩ D.scope i).card : ℝ)) ≤ (X.card : ℝ) := by
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i ↦ X ∩ D.scope i) :=
    fun i _ j _ h ↦ (D.separate i j h).mono inter_subset_right inter_subset_right
  have hs : univ.biUnion (fun i ↦ X ∩ D.scope i) ⊆ X :=
    biUnion_subset.mpr fun _ _ ↦ inter_subset_left
  rw [← Nat.cast_sum, ← card_biUnion hd]
  exact Nat.cast_le.mpr (card_le_card hs)

variable [Fintype V]

lemma total_fee (H : Finset (D.Edge × D.Edge)) :
    (∑ k : D.Key, r.fee (D.lostEnds H ∩ D.scope k.1).card
      (D.lostInside H ∩ D.scope k.1).card) ≤ (H.card : ℝ) := by
  apply r.total (fun i ↦ (D.lostEnds H ∩ D.scope i).card)
    (fun i ↦ (D.lostInside H ∩ D.scope i).card) (by positivity)
  · exact (D.scope_count _).trans (by exact_mod_cast D.lostEnds_size H)
  · exact (D.scope_count _).trans (by exact_mod_cast D.lostInside_size H)

lemma deletion_bound : D.conflicts.DeletionBound D.network.componentCount := by
  intro H _
  let A := D.conflicts.remaining H
  have h₁ : (D.network.count A : ℝ) ≤ ∑ k, ((D.palette A k).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (D.count_le_palettes A)
  have h₂ := sum_le_sum (s := (univ : Finset D.Key)) (fun k _ ↦ D.palette_bound H k)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at h₂
  have h₃ : (Fintype.card D.Key : ℝ) ≤ (D.network.count univ : ℝ) :=
    Nat.cast_le.mpr D.count_ge_keys
  have hh := h₁.trans (h₂.trans (add_le_add h₃ (D.total_fee H)))
  change D.network.count A ≤ D.network.count univ + H.card
  exact_mod_cast hh

/-- Simultaneous application of Lemma 2.5. -/
theorem select : ∃ T : Finset D.Edge, D.network.IsSpanningForest T ∧ D.conflicts.Free T :=
  D.network.exists_conflict_free_spanning_forest D.conflicts D.deletion_bound

end Family

end Chvatal.Join
