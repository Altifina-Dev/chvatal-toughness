import Chvatal.Strands.Trees

/-!
# Rooted trees at all the ends

The last level consists of leaves. A vertex at that level has no
assigned outgoing edge in the tree and at most one incoming edge.
-/

namespace Chvatal.Strands

open SimpleGraph

variable {V : Type*} {K G : SimpleGraph V} {D W R : Set V} {p w : ℕ}

structure Trees (G K : SimpleGraph V) (R W : Set V) (leaves : ℕ) where
  tree : R → Access.Rooted G
  root : ∀ r, (tree r).root.val = r.val
  separate : Pairwise fun i j ↦ Disjoint (tree i).tree.verts (tree j).tree.verts
  inside : ∀ r, (tree r).tree.verts ⊆ insert r.val W
  factor : ∀ r, (tree r).tree.spanningCoe ≤ K
  many : ∀ r, leaves ≤ (tree r).leaves.ncard

namespace Branching

variable (B : Branching K D W R p w) (sub : K ≤ G)

lemma leaves [Finite V] (r : R) (u) (hu : B.Level r w u) :
    ((B.tree r sub).neighborSet u).ncard ≤ 1 := by
  have no (v) : ¬ B.arc r u v := by
    rintro ⟨i, hi, h, _⟩
    exact hi.ne (h.unique hu).2
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro a ha b hb
  exact arc.unique (ha.resolve_left (no a)) (hb.resolve_left (no b))

include B sub in
theorem trees [Finite V] : Nonempty (Trees G K R W (p^w)) := by
  let t (r : R) : Access.Rooted G :=
    ⟨B.tree r sub, B.isTree r sub, ⟨r.val, B.root r⟩⟩
  refine ⟨t, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro r s hn
    refine Set.disjoint_left.mpr ?_
    rintro u ⟨i, _, hi⟩ ⟨j, _, hj⟩
    exact hn (hi.unique hj).1
  · rintro r u ⟨i, _, h⟩
    cases i with
    | zero => exact .inl h.zero
    | succ => exact .inr h.next
  · rintro r u v (h | h)
    · exact h.sub
    · exact h.sub.symm
  · intro r
    refine (B.size r le_rfl).trans (Set.ncard_le_ncard ?_)
    exact fun u hu ↦ ⟨⟨w, le_rfl, hu⟩, B.leaves sub r u hu⟩

end Branching

end Chvatal.Strands
