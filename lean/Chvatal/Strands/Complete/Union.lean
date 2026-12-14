import Chvatal.Strands.Complete.Links

/-!
# Joining the contributions of disjoint modules
-/

namespace Chvatal.Strands

open SimpleGraph
open scoped Classical

variable {V I : Type*} [Finite V] {G : SimpleGraph V} {H : I → SimpleGraph V}
    {U O T : I → Set V}

theorem Links.union (h : ∀ i, Links G (U i) (O i) (T i) (H i))
    (sep : Pairwise fun i j ↦ Disjoint (U i ∪ T i) (U j ∪ T j)) :
    Links G (⋃ i, U i) (⋃ i, O i) (⋃ i, T i) (⨆ i, H i) := by
  have unique {i j : I} {x : V} (hi : x ∈ U i ∪ T i) (hj : x ∈ U j ∪ T j) : i = j :=
    Classical.byContradiction fun hn ↦ Set.disjoint_left.mp (sep hn) hi hj
  have part (i) (x) (hx : x ∈ U i ∪ T i) (A : I → Set V)
      (sub : ∀ k, A k ⊆ U k ∪ T k) : x ∈ ⋃ k, A k ↔ x ∈ A i := by
    refine ⟨fun h ↦ ?_, fun h ↦ Set.mem_iUnion.mpr ⟨i, h⟩⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    exact unique (sub _ hk) hx ▸ hk
  have used (x) : x ∈ (⋃ i, U i) ∪ ⋃ i, T i ↔ ∃ i, x ∈ U i ∪ T i := by
    simp only [Set.mem_union, Set.mem_iUnion, exists_or]
  refine ⟨⟨iSup_le (fun i ↦ (h i).sub), ?_, ?_⟩, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ (⋃ i, U i) ∪ ⋃ i, T i
    · obtain ⟨i, hi⟩ := (used x).mp hx
      have hh : (⨆ i, H i).neighborSet x = (H i).neighborSet x := by
        ext y
        change (⨆ i, H i).Adj x y ↔ (H i).Adj x y
        refine ⟨fun e ↦ ?_, fun e ↦ le_iSup H i e⟩
        obtain ⟨k, hk⟩ := iSup_adj.mp e
        exact unique ((h k).support hk) hi ▸ hk
      have ht := part i x hi T (fun _ ↦ Set.subset_union_right)
      have ho := part i x hi O (fun k ↦ (h k).old.trans Set.subset_union_left)
      simp only [hh, ht, ho, ite_eq_left hx]
      simpa only [ite_eq_left hi] using (h i).degree x
    · have ht : x ∉ ⋃ i, T i := fun ht ↦ hx (.inr ht)
      have ho : x ∉ ⋃ i, O i := fun ho ↦
        hx (.inl (Set.iUnion_mono (fun k ↦ (h k).old) ho))
      have empty : (⨆ i, H i).neighborSet x = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun y hy ↦ ?_
        obtain ⟨i, hi⟩ := iSup_adj.mp hy
        exact hx ((used _).mpr ⟨i, (h i).support hi⟩)
      simp [empty, ht, ho, hx]
  · intro x hx
    obtain ⟨i, hi⟩ := (used x).mp hx
    obtain ⟨y, hy, hr⟩ := (h i).reaches _ hi
    exact ⟨y, Set.mem_iUnion.mpr ⟨i, hy⟩, hr.mono (le_iSup H i)⟩
  · refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    obtain rfl := unique (i := i) (j := j) (x := x) (.inl hi) (.inr hj)
    exact Set.disjoint_left.mp (h i).apart hi hj
  · exact Set.iUnion_mono fun i ↦ (h i).old

end Chvatal.Strands
