import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card

/-! # The number of contacts in a block is even -/

namespace Chvatal.Sequence

open SimpleGraph Finset
open scoped Classical

variable {V W : Type*} [Fintype W]

lemma sum_flag (S : Set W) :
    (∑ x : W, if x ∈ S then 1 else 0 : ℕ) = S.ncard := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← Set.ncard_coe_finset]
  simp

omit [Fintype W] in
lemma count_image (e : W ↪ V) (E : Set V) :
    (e ⁻¹' E).ncard = (E ∩ Set.range e).ncard := by
  rw [← Set.ncard_image_of_injective _ e.injective,Set.image_preimage_eq_inter_range]

lemma parity {e : W ↪ V} {E : Set V} {C : Set W} {S : Set C}
    {H K : SimpleGraph V} {L : SimpleGraph W}
    (he : Even (E ∩ Set.range e).ncard)
    (hi : ∀ x, (H.neighborSet (e x)).ncard = if e x ∈ E then 1 else 0)
    (hj : ∀ x, (K.neighborSet (e x)).ncard =
      (H.neighborSet (e x)).ncard + (L.neighborSet x).ncard)
    (hk : ∀ x, (K.neighborSet (e x)).ncard +
      (if x ∈ Subtype.val '' S then 1 else 0) = 2) :
    Even S.ncard := by
  have h₁ : ∑ x, (H.neighborSet (e x)).ncard = (E ∩ Set.range e).ncard := by
    rw [← count_image,← sum_flag]
    exact sum_congr rfl fun x _ ↦ hi x
  have h₂ : ∑ x, (L.neighborSet x).ncard = 2 * L.edgeFinset.card := by
    simpa only [ncard_neighborSet] using L.sum_degrees_eq_twice_card_edges
  have hh := sum_congr (show (univ : Finset W) = univ by rfl) (fun x _ ↦ hk x)
  simp only [hj,sum_add_distrib,h₁,h₂,sum_flag,Set.ncard_image_of_injective _ Subtype.val_injective,
    sum_const,smul_eq_mul] at hh
  rw [Nat.even_iff] at he ⊢
  omega

end Chvatal.Sequence
