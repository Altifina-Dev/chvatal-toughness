import Chvatal.Strands.Grow
import Chvatal.Access.Rooted

/-!
# Trees grown in the factor

Each arc points to a new child, so the count of arcs is at most the
number of vertices other than the root. Connectivity then proves that
the subgraph is a tree.
-/

namespace Chvatal.Strands.Branching

open SimpleGraph

variable {V : Type*} {K G : SimpleGraph V} {D W R : Set V} {p w : ℕ}
    (B : Branching K D W R p w) (r : R)

def nodes := {v | ∃ i ≤ w, B.Level r i v}

def arc (u v) := ∃ i < w, B.Level r i u ∧
  ∃ (hu : u ∈ D) (k : Fin p), B.assignment.child (⟨u, hu⟩, k) = v

variable {B r} {u v z : V}

lemma arc.sub (h : B.arc r u v) : K.Adj u v := by
  obtain ⟨_, _, _, hu, k, rfl⟩ := h
  exact B.assignment.adj (⟨_, hu⟩, k)

lemma arc.source (h : B.arc r u v) : u ∈ B.nodes r := by
  obtain ⟨i, hi, h, _⟩ := h
  exact ⟨i, hi.le, h⟩

lemma arc.target (h : B.arc r u v) : v ∈ B.nodes r := by
  obtain ⟨i, hi, h, hu, k, rfl⟩ := h
  exact ⟨i+1, hi, h.grow hu k⟩

lemma arc.fresh (h : B.arc r u v) : v ∈ W := by
  obtain ⟨_, _, _, hu, k, rfl⟩ := h
  exact B.assignment.target (⟨_, hu⟩, k)

lemma arc.unique (h : B.arc r u v) (g : B.arc r z v) : u = z := by
  obtain ⟨_, _, _, _, _, he⟩ := h
  obtain ⟨_, _, _, _, _, hg⟩ := g
  exact congrArg (fun y : D × Fin p ↦ y.1.val) (B.assignment.child.injective (he.trans hg.symm))

variable (B r) (sub : K ≤ G)

def tree : G.Subgraph where
  verts := B.nodes r
  Adj u v := B.arc r u v ∨ B.arc r v u
  adj_sub := fun h ↦ h.elim (fun e ↦ sub e.sub) (fun e ↦ sub e.sub.symm)
  edge_vert := fun h ↦ h.elim arc.source arc.target
  symm := ⟨fun _ _ h ↦ h.symm⟩

lemma root : r.val ∈ B.nodes r := ⟨0, Nat.zero_le _, .root⟩

lemma connected : (B.tree r sub).coe.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨r.val, B.root r⟩, ?_⟩
  have reach (i u) (h : B.Level r i u) (hi : i ≤ w) :
      (B.tree r sub).coe.Reachable ⟨r.val, B.root r⟩ ⟨u, i, hi, h⟩ := by
    induction h with
    | root => exact Reachable.rfl
    | @grow i u old hu k ih =>
      exact (ih (by omega)).trans (Adj.reachable (.inl ⟨i, hi, old, hu, k, rfl⟩))
  rintro ⟨u, i, hi, h⟩
  exact reach i u h hi

lemma isTree [Finite V] : (B.tree r sub).coe.IsTree := by
  let T := B.tree r sub
  have hc := B.connected r sub
  refine isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_
    hc.card_vert_le_card_edgeSet_add_one⟩
  let arcs := {p : V × V | B.arc r p.1 p.2}
  have edges : T.edgeSet ⊆ (fun p : V × V ↦ s(p.1,p.2)) '' arcs := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      rintro (he | he)
      · exact ⟨(u,v), he, rfl⟩
      · exact ⟨(v,u), he, Sym2.eq_swap⟩
  have small : arcs.ncard ≤ (T.verts \ {r.val}).ncard := by
    refine Set.ncard_le_ncard_of_injOn Prod.snd ?_ ?_
    · intro a ha
      have h : B.arc r a.1 a.2 := ha
      exact ⟨h.target, fun he ↦ Set.disjoint_left.mp B.separate r.property
        ((show a.2 = r.val from he) ▸ h.fresh)⟩
    · rintro ⟨u, v⟩ ha ⟨u', v'⟩ hb eq
      change v = v' at eq
      subst v'
      exact Prod.ext (arc.unique (show B.arc r u v from ha) hb) rfl
  have count : Nat.card T.coe.edgeSet = T.edgeSet.ncard := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ (Sym2.map.injective
      (Subtype.val_injective (p := fun v ↦ v ∈ T.verts))), Subgraph.image_coe_edgeSet_coe]
  have low := (Set.ncard_le_ncard edges).trans ((Set.ncard_image_le).trans small)
  change Nat.card T.coe.edgeSet + 1 ≤ Nat.card T.verts
  rw [count, Nat.card_coe_set_eq]
  exact (Nat.add_le_add_right low 1).trans_eq
    (Set.ncard_sdiff_singleton_add_one (show r.val ∈ T.verts from B.root r))

end Chvatal.Strands.Branching
