import Chvatal.Cuts.Guard

/-! # Simultaneous tests at a fixed boundary size for cells -/

namespace Chvatal.Cuts

open Finset
open scoped Classical

variable {V X : Type*} [Finite V] [Finite X] [DecidableEq V]
    {cell : V → X} {G : SimpleGraph V} {T : SimpleGraph X}
    {P B b a k r M : ℕ} {θ t : ℝ}

theorem cell_stage (ht : T.Connected) (s : Sizes cell b B) (hs : CellSupply G cell r P t)
    (hθ : 0 < θ) (hr : θ ≤ 1) (hk : (2/θ)^a * (2 + a * Real.log a) ≤ k)
    (F : Finset (Set X)) (hf : ∀ U ∈ F, Eligible T r a U)
    (hm : ∀ v, #{U ∈ F | v ∈ U} ≤ M) :
    ∃ (R : Set X → Set X) (D : Set X → Tests V),
      (∀ U ∈ F, U ⊆ R U ∧ (R U).ncard ≤ 2*spread P B b*r*a ∧
        Guard G T cell b B P r (demand t (cell ⁻¹' U)) (k*a) θ U (R U) (D U)) ∧
      ∀ v, #{U ∈ F | v ∈ R U} ≤ spread P B b*M := by
  let W := {U ∈ F | Weak G cell r (slots P (demand t (cell ⁻¹' U))) U}
  have hw : ∀ v, {i : W | v ∈ i.val}.ncard ≤ M := by
    intro v
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    have hi : Subtype.val '' {i : W | v ∈ i.val} ⊆ (↑{U ∈ F | v ∈ U} : Set (Set X)) := by
      rintro _ ⟨i,hi,rfl⟩
      exact mem_filter.mpr ⟨(mem_filter.mp i.property).1,hi⟩
    exact (Set.ncard_le_ncard hi).trans (by rw [Set.ncard_coe_finset]; exact hm v)
  obtain ⟨S⟩ := cell_allocation (U := fun i : W ↦ i.val) hs
    (fun i ↦ (mem_filter.mp i.property).2) hw
  let E (U : Set X) := if h : U ∈ W then External.labels S ⟨U,h⟩ else ∅
  let R (U : Set X) := U ∪ E U
  have hd : ∀ U, ∃ D, U ∈ F → Guard G T cell b B P r (demand t (cell ⁻¹' U)) (k*a) θ U (R U) D := by
    intro U
    by_cases h : U ∈ W
    · simp only [R,E,dite_eq_left h]
      obtain ⟨D,hd⟩ := guard_weak (T := T) s hs.one hθ S ⟨U,h⟩ r (k*a)
      exact ⟨D,fun _ ↦ hd⟩
    by_cases hu : U ∈ F
    · have hnot : ¬ Weak G cell r (slots P (demand t (cell ⁻¹' U))) U := fun e ↦ h (mem_filter.mpr ⟨hu,e⟩)
      obtain ⟨B,hb⟩ := guard_strong (b := b) (B := B) ht (hf U hu) hnot hθ hr hk
      exact ⟨B,fun _ ↦ by simpa only [R,E,dite_eq_right h,Set.union_empty] using hb⟩
    exact ⟨∅,fun e ↦ (hu e).elim⟩
  choose D hb using hd
  refine ⟨R,D,fun U hu ↦ ⟨Set.subset_union_left,?_,hb U hu⟩,?_⟩
  · have he : (E U).ncard ≤ P*(B*b)*U.ncard := by
      by_cases h : U ∈ W
      · simp only [E,dite_eq_left h]
        rw [mul_assoc]
        exact ((External.labels_bounds S ⟨U,h⟩ s).1.trans (hs.demand_le _)).trans
          (Nat.mul_le_mul_left _ (s.bounds U).2)
      · simp [E,h]
    have hu' := hf U hu
    have hsize := size_le_cost ht (hu'.1.proper ht) (fun C ↦ (hu'.1 C).1)
    rw [hu'.2.2] at hsize
    apply (Set.ncard_union_le _ _).trans
    apply (Nat.add_le_add_left he _).trans
    calc
      _ = spread P B b * U.ncard := by unfold spread; ring
      _ ≤ spread P B b * (2*r*a) := Nat.mul_le_mul_left _ hsize
      _ = _ := by ring
  · intro v
    let L := {i | cell (S.outside i) = v}
    have hi : (↑{U ∈ F | v ∈ E U} : Set (Set X)) ⊆ (fun i ↦ i.fst.val) '' L := by
      intro U hu
      have hv := (mem_filter.mp hu).2
      by_cases h : U ∈ W
      · simp only [E,dite_eq_left h,External.labels] at hv
        obtain ⟨j,hj⟩ := hv
        exact ⟨⟨⟨U,h⟩,j⟩,hj,rfl⟩
      · simp [E,h] at hv
    have hcard := (Set.ncard_le_ncard hi).trans ((Set.ncard_image_le).trans (External.total s S v))
    rw [Set.ncard_coe_finset] at hcard
    have hj : {U ∈ F | v ∈ R U} ⊆ {U ∈ F | v ∈ U} ∪ {U ∈ F | v ∈ E U} := by
      intro U hu
      obtain ⟨hu,hh⟩ := mem_filter.mp hu
      rcases hh with hh | hh
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hu,hh⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hu,hh⟩))
    rw [show spread P B b * M = M + P*M*(B*b) by unfold spread; ring]
    refine le_trans (le_of_eq ?_) ((card_le_card hj).trans
      ((card_union_le _ _).trans (Nat.add_le_add (hm v) hcard)))
    congr 1
    ext D'
    simp only [mem_filter]

end Chvatal.Cuts
