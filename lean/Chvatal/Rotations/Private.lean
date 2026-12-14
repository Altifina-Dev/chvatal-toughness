import Chvatal.Rotations.Distribution
import Chvatal.Rotations.Front
import Mathlib.Data.Set.Card.Arithmetic

/-! # Giving private pivot choices to the frequent positions -/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {A I : Set V} {t : ℕ}

abbrev Copy (V : Type*) (t : ℕ) := V × Unit × Fin t

def Expands (H : SimpleGraph V) (A : Set V) (t : ℕ) :=
  ∀ X : Set V, H.IsIndepSet X → t*X.ncard ≤ (A ∩ neighbors H X).ncard

omit [Fintype V] in
lemma projection (S : Finset (Copy V t)) :
    S.card ≤ t * (S.image Prod.fst).card := by
  let T := S.image Prod.fst
  have hh : S ⊆ T ×ˢ (univ : Finset (Unit × Fin t)) :=
    fun e he ↦ mem_product.mpr ⟨mem_image_of_mem _ he,mem_univ _⟩
  simpa [T,card_product,mul_comm] using card_le_card hh

lemma private_heads (hex : Expands H A t) (hi : H.IsIndepSet I)
    (g : Copy V t → V) :
    ∃ h : Copy V t → V, (∀ e, e.1 ∉ I → h e = g e) ∧
      (∀ e, e.1 ∈ I → h e ∈ A ∧ H.Adj e.1 (h e)) ∧
      Set.InjOn h {e | e.1 ∈ I} := by
  let S := {e ∈ (univ : Finset (Copy V t)) | e.1 ∈ I}
  let O (e : S) := (A ∩ H.neighborSet e.val.1).toFinset
  have ha (T : Finset S) : T.card ≤ (T.biUnion O).card := by
    let B := T.image Subtype.val
    let X := B.image Prod.fst
    have hs : (X : Set V) ⊆ I := by
      intro v hv
      obtain ⟨e,he,rfl⟩ := mem_image.mp hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp i.property).2
    have hh : A ∩ neighbors H X ⊆ ↑(T.biUnion O) := by
      rintro y ⟨hy,v,hv,hvy⟩
      obtain ⟨e,he,rfl⟩ := mem_image.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact mem_biUnion.mpr ⟨i,hi,Set.mem_toFinset.mpr ⟨hy,hvy⟩⟩
    have hh' := (hex X (H.isIndepSet_iff.mpr (fun _ hx _ hy ↦ H.isIndepSet_iff.mp hi (hs hx) (hs hy)))).trans (Set.ncard_le_ncard hh)
    rw [Set.ncard_coe_finset,Set.ncard_coe_finset] at hh'
    have hc := (projection B).trans hh'
    simpa only [B,card_image_of_injective _ Subtype.val_injective] using hc
  obtain ⟨k,hk,hk'⟩ := (all_card_le_biUnion_card_iff_existsInjective' O).mp ha
  let h (e : Copy V t) := if he : e ∈ S then k ⟨e,he⟩ else g e
  have he (e : Copy V t) (hx : e.1 ∈ I) : e ∈ S := mem_filter.mpr ⟨mem_univ _,hx⟩
  refine ⟨h,fun e hn ↦ ?_,fun e hx ↦ ?_,?_⟩
  · unfold h
    rw [dite_eq_right (show e ∉ S from fun hi ↦ hn (mem_filter.mp hi).2)]
  · unfold h
    rw [dite_eq_left (he e hx)]
    have hh := hk' ⟨e,he e hx⟩
    unfold O at hh
    rw [Set.mem_toFinset] at hh
    exact hh
  · intro e hx i hy heq
    unfold h at heq
    rw [dite_eq_left (he e hx),dite_eq_left (he i hy)] at heq
    exact congrArg Subtype.val (hk heq)

end Chvatal.Rotations
