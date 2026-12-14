import Chvatal.Cells.Charges
import Chvatal.Cells.Projection

/-!
# Retaining rooted paths in each cell

The starting marks are the sampled marks and all end marks of the
spanning tree on labels. Every cell contains at least one such mark.
The union of the paths up to the root is itself a rooted piece of
the original forest.
-/

noncomputable section

namespace Chvatal.Cells.Links.Division

open SimpleGraph Finset
open scoped Classical

variable {V I : Type*} [Fintype V] {F : SimpleGraph V} {R Z : Set V} {d s : ℕ}
    {L : Links F R Z d} {W : I → Finset V} (A : L.Division s W)

def kept (D X : Finset R) : Finset R :=
  X.filter fun x => ∃ y ∈ D, x ∈ A.path y

theorem kept_subset (D X : Finset R) : A.kept D X ⊆ X := filter_subset _ _

theorem kept_seed {D X : Finset R} {x : R} (hx : x ∈ D) (hx' : x ∈ X) :
    x ∈ A.kept D X :=
  mem_filter.mpr ⟨hx', x, hx, mem_filter.mpr ⟨A.cells.mem_part (mem_univ _), .refl⟩⟩

theorem kept_rooted {D X : Finset R} (hX : X ∈ A.cells.parts)
    (hD : ∃ y ∈ D, y ∈ X) : ∃ r, A.centers.forest.Rooted (A.kept D X) r := by
  obtain ⟨r, hr⟩ := A.rooted X hX
  obtain ⟨y, hy, hy'⟩ := hD
  have hp : r ∈ A.path y := by
    unfold path
    rw [A.cells.part_eq_of_mem hX hy']
    exact mem_filter.mpr ⟨hr.1, A.centers.forest.reaches hr hy'⟩
  refine ⟨r, mem_filter.mpr ⟨hr.1, y, hy, hp⟩, ?_⟩
  intro x hx hne
  obtain ⟨hx', z, hz, hxz⟩ := mem_filter.mp hx
  obtain ⟨hpar, hne'⟩ := hr.2 x hx' hne
  obtain ⟨hx'', hpath⟩ := mem_filter.mp hxz
  have he : A.cells.part z = X :=
    (A.cells.part_eq_of_mem (A.cells.part_mem.mpr (mem_univ z)) hx'').symm.trans
      (A.cells.part_eq_of_mem hX hx')
  refine ⟨mem_filter.mpr ⟨hpar, z, hz, ?_⟩, hne'⟩
  exact mem_filter.mpr ⟨he.symm ▸ hpar, hpath.tail ⟨hx'', rfl, hne'⟩⟩

theorem block_covered {D X : Finset R} {x : R} (hx : x ∈ A.kept D X) :
    L.block x ⊆ A.shallow.biUnion L.block ∪ D.biUnion A.charge := by
  obtain ⟨_, y, hy, hx'⟩ := mem_filter.mp hx
  intro v hv
  by_cases hs : x ∈ A.shallow
  · exact mem_union_left _ (mem_biUnion.mpr ⟨x, hs, hv⟩)
  · exact mem_union_right _
      (mem_biUnion.mpr ⟨y, hy, mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨hx', hs⟩, hv⟩⟩)

theorem covered_by_starts {Q : Set V} {D : Finset R}
    (hdis : Disjoint R Z)
    (hQ : ∀ v ∈ Q, ∃ X, ∃ x ∈ A.kept D X, v ∈ L.block x) (i : I) :
    ((Q ∩ ↑(W i)).ncard : ℝ) ≤ (s : ℝ) ^ (19.97 : ℝ) + ∑ x ∈ D, A.cost i x := by
  let T := A.shallow.biUnion L.block ∩ W i
  let U := (D.biUnion A.charge) ∩ W i
  have hsub : Q ∩ ↑(W i) ⊆ (↑(T ∪ U) : Set V) := by
    rintro v ⟨hv, hv'⟩
    obtain ⟨X, x, hx, hblock⟩ := hQ _ hv
    rcases mem_union.mp (A.block_covered hx hblock) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨h, hv'⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h, hv'⟩)
  have hc := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at hc
  refine (Nat.cast_le.mpr (hc.trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  refine add_le_add ?_ ?_
  · unfold T
    rw [← L.weight_sum hdis]
    exact A.weight i
  · unfold U
    rw [biUnion_inter]
    refine (Nat.cast_le.mpr card_biUnion_le).trans_eq ?_
    rw [Nat.cast_sum]
    rfl

end Chvatal.Cells.Links.Division
