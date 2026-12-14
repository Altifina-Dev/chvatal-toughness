import Chvatal.Cuts.Matching
import Chvatal.Outside

/-! # The external matching for a weak group -/

namespace Chvatal.Cuts

open SimpleGraph Finset Join.Sample Outside
open scoped Classical

variable {V I : Type*} [DecidableEq V] {G : SimpleGraph V} {U : I → Set V}
    {l : I → ℕ} {K : ℕ}

namespace External

variable (S : Selection G U l 1 K) (i : I)

def extra := Set.range (fun j : Fin (l i) ↦ S.outside ⟨i,j⟩)

def test : Test G (l i) where
  ends j b := if b then S.outside ⟨i,j⟩ else S.inside ⟨i,j⟩
  adj j := S.adj ⟨i,j⟩
  inj := by
    rintro ⟨j,b⟩ ⟨k,c⟩ h
    cases b <;> cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    · have hsub := Set.ncard_le_one_iff_subsingleton.mp (S.capacity i (S.inside ⟨i,k⟩))
      exact Prod.ext (hsub (show j ∈ _ from h) (show k ∈ _ from rfl)) rfl
    · exact (S.out ⟨i,k⟩ (h ▸ S.mem ⟨i,j⟩)).elim
    · exact (S.out ⟨i,j⟩ (h.symm ▸ S.mem ⟨i,k⟩)).elim
    · exact Prod.ext (S.distinct i h) rfl

def bundle := (test S i).matching id

theorem good : LeafTest G (U i ∪ extra S i) (l i) (bundle S i) := by
  refine ⟨(test S i).matching_good Function.injective_id,?_,
    (test S i).matching_card Function.injective_id,?_⟩
  · intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact S.adj ⟨i,j⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact Or.inl (S.mem ⟨i,j⟩)
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact Or.inr ⟨j,rfl⟩

theorem reached [Finite V] {H : SimpleGraph V} {A : Finset V}
    {r : ℕ} {Z Y : Set V} (hp : Preserves G H A) (hs : Slice H r Z Y)
    (hu : U i ⊆ Y) :
    (retain (bundle S i) A).card ≤ (((U i ∪ extra S i) \ U i) ∩ (Z ∪ Y)).ncard := by
  let L := (test S i).retained (id ⁻¹' (A : Set V))
  let y (j : Fin (l i)) := S.outside ⟨i,j⟩
  have hh : y '' (↑L : Set (Fin (l i))) ⊆ ((U i ∪ extra S i) \ U i) ∩ (Z ∪ Y) := by
    rintro _ ⟨j,hj,rfl⟩
    refine ⟨⟨Or.inr ⟨j,rfl⟩,S.out ⟨i,j⟩⟩,?_⟩
    by_cases h : y j ∈ Y
    · exact Or.inr h
    have hm : S.inside ⟨i,j⟩ ∈ A ∧ S.outside ⟨i,j⟩ ∈ A := (mem_filter.mp hj).2
    exact Or.inl (hs.closed _ (hu (S.mem ⟨i,j⟩)) _ h (hp _ hm.1 _ hm.2 (S.adj ⟨i,j⟩)))
  rw [bundle,Test.matching_retained _ Function.injective_id]
  have hb := Set.ncard_le_ncard hh
  rw [Set.ncard_image_of_injective _ (show Function.Injective y from S.distinct i),
    Set.ncard_coe_finset] at hb
  exact hb

end External

end Chvatal.Cuts
