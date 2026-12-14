import Chvatal.Covers.Tips
import Chvatal.Covers.Moves
import Chvatal.Covers.Zone

/-! # Choosing one available position per component -/

namespace Chvatal.Covers

open Finset SimpleGraph Strands
open scoped Classical

variable {V N : Type*} [Fintype V] [DecidableEq V] [Fintype N]
    {T : Setup V} {s : State T N} {L : Finset (Move N V)} {Q : Finset N} {B k : ℕ}

theorem State.select (s : State T N) (Q : Finset N) (F : Finset V)
    (hf : 6*F.card ≤ Q.card) :
    ∃ R : Finset V, Q.card ≤ 3*R.card ∧ F.card ≤ 2*R.card ∧
      (∀ r ∈ R, ∃ i ∈ Q, s.pos i = r) ∧ (∀ r ∈ R, r ∉ F) ∧
      ∀ r ∈ R, ∀ t ∈ R, s.graph.Reachable r t → r = t := by
  let S := Q.image s.pos \ F
  let f := s.graph.connectedComponentMk
  have hh : Set.SurjOn f (↑S) (↑(S.image f)) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact ⟨v,hv,rfl⟩
  obtain ⟨R,hs,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hh
  have hc : Q.card ≤ 2*(R.card+F.card) := by
    apply le_trans _ (Nat.mul_le_mul_left 2 (card_union_le R F))
    apply s.count_union
    intro i hi
    by_cases h : s.pos i ∈ F
    · exact ⟨_,mem_union_right _ h,.rfl⟩
    have hu : s.pos i ∈ S := mem_sdiff.mpr ⟨mem_image_of_mem _ hi,h⟩
    have hh : f (s.pos i) ∈ R.image f := he.symm ▸ mem_image_of_mem _ hu
    obtain ⟨v,hv,he'⟩ := mem_image.mp hh
    exact ⟨_,mem_union_left _ hv,ConnectedComponent.exact he'.symm⟩
  refine ⟨R,by omega,by omega,?_,?_,?_⟩
  · intro r hr
    exact mem_image.mp (mem_sdiff.mp (hs hr)).1
  · intro r hr
    exact (mem_sdiff.mp (hs hr)).2
  · intro r hr t ht h
    exact hi hr ht (ConnectedComponent.sound h)

def region (L : Finset (Move N V)) : Set V := {v | ∃ m ∈ L, v ∈ m.area}

omit [Fintype V] [DecidableEq V] [Fintype N] in
lemma area_in {m : Move N V} (hm : m ∈ L) : m.area ⊆ region L :=
  fun _ hx ↦ ⟨m,hm,hx⟩

omit [DecidableEq V] in
lemma region_bound (h : Move.Usable s B L) : (region L).ncard ≤ L.card*B := by
  have he : region L = ↑(L.biUnion fun m ↦ m.area.toFinset) := by
    ext x
    simp [region]
  rw [he,Set.ncard_coe_finset]
  apply card_biUnion_le.trans
  have hh (m : Move N V) (hm : m ∈ L) : m.area.toFinset.card ≤ B := by
    rw [← Set.ncard_coe_finset,Set.coe_toFinset]
    exact (h.each _ hm).2.2.1
  simpa only [sum_const,smul_eq_mul] using sum_le_sum hh

end Chvatal.Covers
