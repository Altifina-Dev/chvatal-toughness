import Chvatal.Access.Bins
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Deletion bound for the graph on remaining labels

Every component cut has at least fifty crossing units if the graph
splits. Each such unit has lost an edge and is counted at most three
times, once for each of its labels.
-/

namespace Chvatal.Access.Network.Family

open Finset
open scoped Classical

variable {V K : Type*} {M : Family V K} {A : Finset M.Edge}

/-- The original labels in one component. -/
def block (A : Finset M.Edge) (i : M.graph.Components A) :=
  {x | ∃ hx : x ∈ M.labels, M.graph.comp A ⟨x, hx⟩ = i}

lemma across_lost {D : Set K} (survive : ∀ e : M.Edge, e.key ∉ D → e ∈ A)
    (i : M.graph.Components A) : M.across (block A i) ⊆ D := by
  rintro k ⟨⟨x, hx, hx', he⟩, z, hz, hn⟩
  have neq : x ≠ z := fun eq ↦ hn (eq ▸ (show x ∈ block A i from ⟨hx', he⟩))
  let e : M.Edge := ⟨⟨k, ⟨x, hx.1⟩, ⟨z, hz.1⟩⟩, neq, hx.2, hz.2⟩
  by_contra h
  have eq := M.graph.comp_eq.mpr (Conflict.Multigraph.Linked.edge (survive e h))
  exact hn ⟨hz.1, eq.symm.trans he⟩

variable [Fintype V] [Fintype K]

omit [Fintype K] in
lemma Spare.fifty (h : M.Spare) (many : 1 < M.graph.count A)
    (i : M.graph.Components A) : 50 ≤ (M.across (block A i)).ncard := by
  have : Nontrivial (M.graph.Components A) := Fintype.one_lt_card_iff_nontrivial.mp many
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨x, hx⟩ := M.graph.comp_surjective A i
  obtain ⟨z, hz⟩ := M.graph.comp_surjective A j
  exact h.cuts _ ⟨x, x.property, x.property, hx⟩ ⟨z, z.property,
    fun ⟨_, eq⟩ ↦ hj (hz.symm.trans eq)⟩

omit [Fintype K] in
lemma Spare.three (h : M.Spare) (A : Finset M.Edge) (k : K) :
    {i | k ∈ M.across (block A i)}.ncard ≤ 3 := by
  let S := {x : M.labels | k ∈ M.list x.val}
  have sub : {i | k ∈ M.across (block A i)} ⊆ M.graph.comp A '' S := by
    rintro i ⟨⟨x, hx, hx', eq⟩, _⟩
    exact ⟨⟨x, hx'⟩, hx.2, eq⟩
  refine (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le).trans ?_)
  refine le_trans (Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
    (h.size k)
  exact fun x hx ↦ ⟨x.property, hx⟩

lemma Spare.count (h : M.Spare) {D : Set K} (survive : ∀ e : M.Edge, e.key ∉ D → e ∈ A)
    (many : 1 < M.graph.count A) : M.graph.count A * 50 ≤ D.ncard * 3 := by
  change Fintype.card (M.graph.Components A) * 50 ≤ _
  rw [← card_univ, Set.ncard_eq_toFinset_card D]
  apply card_mul_le_card_mul (fun i k ↦ k ∈ M.across (block A i))
  · intro i _
    rw [← Set.ncard_coe_finset]
    refine (h.fifty many i).trans (Set.ncard_le_ncard ?_)
    exact fun _ hk ↦ (mem_bipartiteAbove _).mpr ⟨(Set.Finite.mem_toFinset _).mpr
      (across_lost survive i hk), hk⟩
  · intro k _
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard (fun _ hi ↦ ((mem_bipartiteBelow _).mp hi).2)).trans (h.three A k)

lemma Spare.all_linked (h : M.Spare) (u v : M.labels) : M.graph.Linked univ u v := by
  have le : M.graph.count univ ≤ 1 := by
    by_contra! h'
    have hh := h.count (D := ∅) (fun e _ ↦ mem_univ e) h'
    rw [Set.ncard_empty] at hh
    omega
  have : Subsingleton (M.graph.Components univ) := Fintype.card_le_one_iff_subsingleton.mp le
  exact M.graph.comp_eq.mp (Subsingleton.elim _ _)

lemma Spare.forest (h : M.Spare) (b : M.Bins) (hne : M.labels.Nonempty) :
    ∃ F, M.graph.IsSpanningForest F ∧ b.conflicts.Free F := by
  apply M.graph.exists_conflict_free_spanning_forest
  intro H _
  have pos : 0 < M.graph.count univ :=
    Fintype.card_pos_iff.mpr ⟨M.graph.comp univ ⟨_, hne.choose_spec⟩⟩
  by_cases many : 1 < M.graph.count (b.conflicts.remaining H)
  · have hh := h.count (A := b.conflicts.remaining H) (D := b.lost H) (fun e he ↦
      mem_filter.mpr ⟨mem_univ _, b.safe he⟩) many
    have := b.lost_le H
    omega
  · omega

end Chvatal.Access.Network.Family
