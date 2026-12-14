import Chvatal.Thinning.Trials
import Chvatal.Cells.Projection
import Chvatal.Cells.Groups
import Chvatal.Cuts.Represent
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The simple graph on the labels

Pass from the projected spanning tree to a simple graph and add every
intercell edge represented by two sampled marks. Its tree and sampled
edges can be read separately when recording which paths to retain.
-/

noncomputable section

namespace Chvatal.Cells.Projected

open Finset SimpleGraph
open scoped Classical

variable {V K : Type*} {G : SimpleGraph V} {label : V → K} (T : Finset (Projected G label))

def skeleton : SimpleGraph K where
  Adj i j := ∃ e ∈ T, (label e.val.1 = i ∧ label e.val.2 = j) ∨
    (label e.val.1 = j ∧ label e.val.2 = i)
  symm := ⟨by
    rintro i j ⟨e, he, hh⟩
    exact ⟨e, he, hh.symm⟩⟩
  loopless := ⟨by
    rintro i ⟨e, _, he⟩
    have hh := he.elim id id
    exact e.property.2 (hh.1.trans hh.2.symm)⟩

theorem connected [Nonempty K] (h : ∀ i j, (projection G label).Linked T i j) :
    (skeleton T).Connected := by
  refine ⟨fun i j => ?_⟩
  induction h i j with
  | refl => exact Reachable.rfl
  | edge he => exact Adj.reachable ⟨_, he, Or.inl ⟨rfl, rfl⟩⟩
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem degree (k : K) :
    ((skeleton T).neighborSet k).ncard ≤ (incident T k).card := by
  let other (e : Projected G label) :=
    if label e.val.1 = k then label e.val.2 else label e.val.1
  have hh : (skeleton T).neighborSet k ⊆ other '' (↑(incident T k) : Set (Projected G label)) := by
    rintro i ⟨e, he, hi | hi⟩
    · exact ⟨e, mem_filter.mpr ⟨he, Or.inl hi.1⟩, by simp [other, hi.1, hi.2]⟩
    · have hne : label e.val.1 ≠ k := fun he => e.property.2 (he.trans hi.2.symm)
      exact ⟨e, mem_filter.mpr ⟨he, Or.inr hi.2⟩, by unfold other; rw [ite_eq_right hne, hi.1]⟩
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hh).trans Set.ncard_image_le

theorem tree [Fintype K] [Nonempty K]
    (hf : (projection G label).IsForest T) (h : ∀ i j, (projection G label).Linked T i j) :
    (skeleton T).IsTree := by
  let M := projection G label
  have hc := connected T h
  have hn : 0 < M.count T := Fintype.card_pos_iff.mpr ⟨M.comp T (Classical.arbitrary K)⟩
  have hh := M.forest_card hf
  let f (e : Projected G label) := s(label e.val.1, label e.val.2)
  have he : (skeleton T).edgeSet ⊆ f '' (↑T : Set (Projected G label)) := by
    intro a ha
    induction a using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨e, he, hj⟩ := (show (skeleton T).Adj i j from ha)
      exact ⟨e, he, Sym2.eq_iff.mpr hj⟩
  have hb : (skeleton T).edgeSet.ncard ≤ T.card := by
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard he).trans Set.ncard_image_le
  refine isTree_iff_connected_and_card.mpr
    ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  omega

variable (S : Finset V)

def fromSample (G : SimpleGraph V) (label : V → K) (S : Finset V) : SimpleGraph K where
  Adj i j := i ≠ j ∧ ∃ x ∈ S, ∃ y ∈ S, label x = i ∧ label y = j ∧ G.Adj x y
  symm := ⟨by
    rintro i j ⟨h, x, hx, y, hy, hi, hj, he⟩
    exact ⟨h.symm, y, hy, x, hx, hj, hi, he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def augmented := skeleton T ⊔ fromSample G label S

theorem represents : Cuts.Represents G (augmented T S) label S := by
  intro x hx y hy ha
  by_cases he : label x = label y
  · exact Or.inl he
  · exact Or.inr (Or.inr ⟨he, x, hx, y, hy, rfl, rfl, ha⟩)

def starts : Finset V := S ∪ T.biUnion ends

theorem subset_starts : S ⊆ starts T S := subset_union_left

theorem union_bound {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ starts T S, w x ≤ ∑ x ∈ S, w x + ∑ e ∈ T, ∑ x ∈ e.ends, w x := by
  have hn : 0 ≤ ∑ x ∈ S ∩ T.biUnion ends, w x := sum_nonneg fun x _ => hw x
  have hh := sum_union_inter (s₁ := S) (s₂ := T.biUnion ends) (f := w)
  unfold starts
  have h₀ : ∑ x ∈ T.biUnion ends, w x ≤ ∑ e ∈ T, ∑ x ∈ e.ends, w x :=
    Thinning.sum_covered ends (fun x => hw x) (fun _ hx => mem_biUnion.mp hx)
  linarith

theorem link {i j : K} (h : (augmented T S).Adj i j) :
    ∃ x ∈ starts T S, ∃ y ∈ starts T S, label x = i ∧ label y = j ∧ G.Adj x y := by
  rcases h with ⟨e, he, h⟩ | ⟨_, x, hx, y, hy, h⟩
  · have h₁ : e.val.1 ∈ starts T S :=
      mem_union_right _ (mem_biUnion.mpr ⟨e, he, mem_insert_self _ _⟩)
    have h₂ : e.val.2 ∈ starts T S :=
      mem_union_right _ (mem_biUnion.mpr ⟨e, he, mem_insert_of_mem (mem_singleton_self _)⟩)
    rcases h with h | h
    · exact ⟨_, h₁, _, h₂, h.1, h.2, e.property.1⟩
    · exact ⟨_, h₂, _, h₁, h.2, h.1, e.property.1.symm⟩
  · exact ⟨x, mem_union_left _ hx, y, mem_union_left _ hy, h⟩

theorem meets [Nontrivial K] (h : ∀ i j, (projection G label).Linked T i j) (i : K) :
    ∃ x ∈ starts T S, label x = i := by
  obtain ⟨j, hj⟩ := exists_ne i
  by_contra hn
  have he : (i = i) = (j = i) := by
    refine (h i j).map_eq (fun k => k = i) ?_
    intro e he
    have h₁ : label e.val.1 ≠ i := fun hi =>
      hn ⟨_, mem_union_right _ (mem_biUnion.mpr ⟨e, he, mem_insert_self _ _⟩), hi⟩
    have h₂ : label e.val.2 ≠ i := fun hi =>
      hn ⟨_, mem_union_right _ (mem_biUnion.mpr
        ⟨e, he, mem_insert_of_mem (mem_singleton_self _)⟩), hi⟩
    exact propext (iff_of_false h₁ h₂)
  exact hj (he ▸ (rfl : i = i))

end Chvatal.Cells.Projected
