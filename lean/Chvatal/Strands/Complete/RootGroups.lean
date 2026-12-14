import Chvatal.Strands.Branching
import Chvatal.Cells.Private

/-!
# The two families of roots in one module

The private trees at the old ends of strands and the trees at vertices
of Q lie in disjoint regions. Either tree meets the reserved vertices
only at its own root.
-/

namespace Chvatal.Strands

open SimpleGraph
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {O U A Q P : Set V} {n : ℝ} {k : ℕ}

theorem Trees.privateTrees (h : Trees G F O A k) (hn : n ≤ (k : ℝ)) :
    Cells.PrivateTrees G O A n :=
  ⟨h.tree, h.root, h.separate, h.inside, fun i ↦ hn.trans (Nat.cast_le.mpr (h.many i))⟩

abbrev RootGroup (O Q : Set V) := ↥O ⊕ ↥Q

lemma group_even [Fintype V] (ho : Even O.ncard) (hq : Even Q.ncard) :
    Even (Fintype.card (RootGroup O Q)) := by
  change Even (Fintype.card (↥O ⊕ ↥Q))
  rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact ho.add hq

theorem root_group (hu : U ⊆ A) (ho : O ⊆ U) (apart : Disjoint A (Q ∪ P))
    (old : Cells.PrivateTrees G O (A \ U) n) (new : Cells.PrivateTrees G Q P n) :
    ∃ W : RootGroup O Q → Access.Rooted G,
      Pairwise (fun i j ↦ Disjoint (W i).tree.verts (W j).tree.verts) ∧
      (∀ i, (W i).tree.verts ⊆ A ∪ Q ∪ P) ∧
      (∀ i, n ≤ ((W i).leaves.ncard : ℝ)) ∧
      (∀ i, (W i).tree.verts ∩ (U ∪ Q) ⊆ {(W i).root.val}) ∧
      Set.range (fun i ↦ (W i).root.val) = O ∪ Q := by
  obtain ⟨L, hl, dl, sl, ml⟩ := old
  obtain ⟨R, hr, dr, sr, mr⟩ := new
  have left (i) : (L i).tree.verts ⊆ A := by
    intro x hx
    rcases sl i hx with rfl | ha
    · exact hu (ho i.property)
    · exact ha.1
  have right (i) : (R i).tree.verts ⊆ Q ∪ P := by
    intro x hx
    rcases sr i hx with rfl | hp
    · exact .inl i.property
    · exact .inr hp
  refine ⟨Sum.elim L R, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j) ne
    · exact dl (fun h ↦ ne (congrArg Sum.inl h))
    · exact apart.mono (left i) (right j)
    · exact apart.symm.mono (right i) (left j)
    · exact dr (fun h ↦ ne (congrArg Sum.inr h))
  · rintro (i | i) x hx
    · exact .inl (.inl (left i hx))
    · exact (right i hx).imp_left Or.inr
  · rintro (i | i)
    · exact ml i
    · exact mr i
  · rintro (i | i) x ⟨hx, hx'⟩
    · change x = (L i).root.val
      rw [hl]
      rcases hx' with h | h
      · exact (sl i hx).resolve_right (fun hs ↦ hs.2 h)
      · exact (Set.disjoint_left.mp apart (left i hx) (.inl h)).elim
    · change x = (R i).root.val
      rcases hx' with h | h
      · exact (Set.disjoint_left.mp apart (hu h) (right i hx)).elim
      let j : Q := ⟨x, h⟩
      have hj : x ∈ (R j).tree.verts := by
        have hh := (R j).root.property
        rw [hr] at hh
        exact hh
      have eq : j = i := Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (dr ne) hj hx
      exact (congrArg Subtype.val eq).trans (hr _).symm
  · ext x
    constructor
    · rintro ⟨i | i, rfl⟩
      · exact .inl ((hl i).symm ▸ i.property : (L i).root.val ∈ O)
      · exact .inr ((hr i).symm ▸ i.property : (R i).root.val ∈ Q)
    · rintro (h | h)
      · exact ⟨.inl ⟨x, h⟩, hl _⟩
      · exact ⟨.inr ⟨x, h⟩, hr _⟩

end Chvatal.Strands
