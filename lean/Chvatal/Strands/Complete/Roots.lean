import Chvatal.Strands.Complete.RootGroups

/-!
# All the rooted trees for the switch supply

Index the roots by their module and their position in one of the two
families. The module index determines the lower bound on the number of
leaves. The cardinality is positive and even.
-/

namespace Chvatal.Strands

open SimpleGraph
open scoped Classical

universe u

theorem combine_roots {V I : Type u} [Fintype V] [Fintype I] [Nonempty I]
    {G : SimpleGraph V} {B U O Q A P : I → Set V} {n : I → ℝ}
    (dis : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hu : ∀ i, U i ⊆ A i) (ho : ∀ i, O i ⊆ U i)
    (apart : ∀ i, Disjoint (A i) (Q i ∪ P i))
    (inside : ∀ i, A i ∪ Q i ∪ P i ⊆ B i)
    (pos : ∀ i, (O i).Nonempty)
    (even : ∀ i, Even (O i).ncard) (evenQ : ∀ i, Even (Q i).ncard)
    (old : ∀ i, Cells.PrivateTrees G (O i) (A i \ U i) (n i))
    (new : ∀ i, Cells.PrivateTrees G (Q i) (P i) (n i)) :
    ∃ (R : Type u) (_ : Fintype R), Nonempty R ∧ Even (Nat.card R) ∧
      ∃ (W : R → Access.Rooted G) (owner : R → I),
        (Pairwise fun i j ↦ Disjoint (W i).tree.verts (W j).tree.verts) ∧
        (∀ r, (W r).tree.verts ⊆ A (owner r) ∪ Q (owner r) ∪ P (owner r)) ∧
        (∀ r, n (owner r) ≤ ((W r).leaves.ncard : ℝ)) ∧
        (∀ r, (W r).tree.verts ∩ (⋃ i, U i ∪ Q i) ⊆ {(W r).root.val}) ∧
        Set.range (fun r ↦ (W r).root.val) = ⋃ i, O i ∪ Q i := by
  choose D sep sub size meets roots using fun i ↦
    root_group (hu i) (ho i) (apart i) (old i) (new i)
  let R := Σ i, RootGroup (O i) (Q i)
  let W (r : R) := D r.1 r.2
  have large (r) : (W r).tree.verts ⊆ B r.1 := (sub _ _).trans (inside _)
  have incl (i) : U i ∪ Q i ⊆ B i :=
    (Set.union_subset_union (hu i) Set.Subset.rfl).trans
      (Set.subset_union_left.trans (inside i))
  refine ⟨R, inferInstance, ?_, ?_, W, Sigma.fst, ?_, fun _ ↦ sub _ _, fun _ ↦ size _ _, ?_, ?_⟩
  · let i := Classical.arbitrary I
    obtain ⟨x, hx⟩ := pos i
    exact ⟨i, .inl ⟨x, hx⟩⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_sigma, even_iff_two_dvd]
    exact Finset.dvd_sum fun i _ ↦ even_iff_two_dvd.mp (group_even (even i) (evenQ i))
  · rintro ⟨i, x⟩ ⟨j, y⟩ ne
    by_cases h : i = j
    · subst j
      exact sep i (fun he ↦ ne (congrArg (Sigma.mk i) he))
    exact (dis h).mono (large ⟨i, x⟩) (large ⟨j, y⟩)
  · rintro r v ⟨hv, hv'⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv'
    have h : j = r.1 := Classical.byContradiction fun ne ↦
      Set.disjoint_left.mp (dis ne) (incl j hj) (large r hv)
    exact meets _ _ ⟨hv, h ▸ hj⟩
  · ext v
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨i, (roots i) ▸ Set.mem_range_self j⟩
    · rintro ⟨i, hi⟩
      rw [← roots] at hi
      obtain ⟨j, hj⟩ := hi
      exact ⟨⟨i, j⟩, hj⟩

end Chvatal.Strands
