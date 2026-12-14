import Chvatal.Access.Solve
import Chvatal.Access.Selected
import Chvatal.Access.Transfer

/-!
# Connecting labels by disjoint paths in the four hundred trees

The connectivity conclusion permits unused edges to be discarded
when we take a spanning tree. Each path is given in the ambient graph
and uses only edges of its specified tree.
-/

namespace Chvatal.Access.LabelTrees

open SimpleGraph

variable {V A : Type*} {G : SimpleGraph V} {X : Set V} (T : LabelTrees G X A)

structure Connects (Q : Fin 400 → Set (SwitchPath G)) : Prop where
  bundle : ∀ i, Bundle X (T.core i) (Q i)
  ends : ∀ i, pairedEnds (Q i) ⊆ Set.range (T.leaf i)
  inside : ∀ i p, p ∈ Q i → p.graph ≤ (T.tree i).graph
  connected : ∀ (d : Fin 400 → V → Bool) (c : A → Bool),
    (∀ i a, d i (T.leaf i a) = c a) → (∀ i, Agrees (Q i) (d i)) → ∀ a b, c a = c b

theorem connected_paths [Finite V] [Finite A] [Nontrivial A] : ∃ Q, T.Connects Q := by
  obtain ⟨S, hs, even, hc⟩ := T.regular.connect T.nontrivial
  have part (i : Fin 400) : ∃ Q : Set (SwitchPath G), Bundle X (T.core i) Q ∧
      pairedEnds Q ⊆ Set.range (T.leaf i) ∧ Tracks (project S i) Q X := by
    refine (T.tree i).extract (project_sub hs i) ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact T.mem i a
    · intro x hx
      rw [degree hs i _ hx]
      exact even _ (by rintro ⟨a, ha⟩; contradiction)
  choose Q hb he ht using part
  refine ⟨Q, hb, he, fun i p hp ↦ ((ht i).inside p hp).trans (project_sub hs i), ?_⟩
  intro d c hl ha
  choose f hf hf' using fun i ↦ (ht i).extend (ha i)
  exact color hs hc f c (fun i a ↦ (hf i _ (T.mem i a)).trans (hl i a)) hf'

end Chvatal.Access.LabelTrees
