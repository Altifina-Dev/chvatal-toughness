import Chvatal.Cuts.Power

/-! # Small components and independent sets in the cells argument -/

namespace Chvatal.Cuts

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Finite V] {G : SimpleGraph V} {f L q : ℕ}

/-- The hypothesis on sets of order at most L. -/
def LocalIndependence (G : SimpleGraph V) (f L : ℕ) :=
  ∀ Z : Set V, Z.ncard ≤ L → ∃ I : Set V,
    I ⊆ Z ∧ G.IsIndepSet I ∧ Z.ncard ≤ 2 * f * I.ncard

theorem independent_union (h : LocalIndependence G f L) (Y : Set V)
    (hy : ∀ C : (G.induce Y).ConnectedComponent, C.supp.ncard ≤ L) :
    ∃ I : Set V, I ⊆ Y ∧ G.IsIndepSet I ∧ Y.ncard ≤ 2 * f * I.ncard := by
  let _ := Fintype.ofFinite (G.induce Y).ConnectedComponent
  let Z (C : (G.induce Y).ConnectedComponent) := Subtype.val '' C.supp
  have he (C : (G.induce Y).ConnectedComponent) : (Z C).ncard = C.supp.ncard :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  choose I hs hi hb using fun C ↦ h (Z C) ((he C).trans_le (hy C))
  have hd : Pairwise (Function.onFun Disjoint I) := by
    intro C D hne
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := hs C hx
    obtain ⟨z,hz,hzy⟩ := hs D hx'
    have hzy' : z = y := Subtype.ext hzy
    exact hne (ConnectedComponent.eq_of_common_vertex hy (hzy' ▸ hz))
  have hsub : (⋃ C, I C) ⊆ Y := by
    intro x hx
    obtain ⟨C,hC⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y,_,rfl⟩ := hs C hC
    exact y.property
  refine ⟨⋃ C, I C,hsub,G.isIndepSet_iff.mpr ?_,?_⟩
  · intro x hx y hy hn e
    obtain ⟨C,hC⟩ := Set.mem_iUnion.mp hx
    obtain ⟨D,hD⟩ := Set.mem_iUnion.mp hy
    obtain ⟨u,hu,rfl⟩ := hs C hC
    obtain ⟨v,hv,rfl⟩ := hs D hD
    have e' : (G.induce Y).Adj u v := e
    have eq := ConnectedComponent.eq_of_common_vertex ((C.mem_supp_congr_adj e').mp hu) hv
    rw [← eq] at hD
    exact G.isIndepSet_iff.mp (hi C) hC hD hn e
  · have hh : ∑ C, (Z C).ncard = Y.ncard := by
      have hu : together (Set.univ : Set (G.induce Y).ConnectedComponent) = Set.univ :=
        Set.eq_univ_of_forall (fun _ ↦ mem_together.mpr trivial)
      have := card_together (Set.univ : Set (G.induce Y).ConnectedComponent)
      rw [hu, Set.ncard_univ, Nat.card_coe_set_eq] at this
      simp only [he]
      simpa using this.symm
    rw [Set.ncard_iUnion_of_finite (fun i ↦ (I i).toFinite) hd, finsum_eq_sum_of_fintype,
      mul_sum, ← hh]
    exact sum_le_sum fun i _ ↦ hb i

/-- A direct scale-free form of the small-component estimate. -/
theorem local_expansion (h : LocalIndependence G f L)
    (hex : ∀ I : Set V, G.IsIndepSet I → q * I.ncard ≤ (neighbors G I).ncard)
    (Y : Set V) (hy : ∀ C : (G.induce Y).ConnectedComponent, C.supp.ncard ≤ L) :
    q * Y.ncard ≤ 2 * f * ((neighbors G Y \ Y).ncard + Y.ncard) := by
  obtain ⟨I,hs,hi,hb⟩ := independent_union h Y hy
  have hn : neighbors G I ⊆ neighbors G Y := by
    rintro x ⟨y,hI,e⟩
    exact ⟨y,hs hI,e⟩
  have hh : q * I.ncard ≤ (neighbors G Y \ Y).ncard + Y.ncard := by
    have := (hex _ hi).trans (Set.ncard_le_ncard hn)
    have := Set.le_ncard_sdiff Y (neighbors G Y)
    omega
  apply (Nat.mul_le_mul_left q hb).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ hh

end Chvatal.Cuts
