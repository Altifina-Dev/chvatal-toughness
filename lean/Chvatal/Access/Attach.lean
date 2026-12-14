import Chvatal.Access.Exits

/-!
# Attaching the exits as leaves

The original tree and the enlarged tree are subgraphs of the same host.
Counting the added edges proves acyclicity. Injectivity of the assignment
ensures each attachment vertex gains at most one neighbor.
-/

namespace Chvatal.Access

open SimpleGraph

variable {V J : Type*} {G F : SimpleGraph V} {X U : Set V} {T : G.Subgraph}

def Subcubic (T : G.Subgraph) : Prop := ∀ v, (T.neighborSet v).ncard ≤ 3

/-- Each new vertex has a prescribed neighbor in the old tree. -/
structure Attachment (T : G.Subgraph) (X U : Set V) where
  target : X → V
  injective : Function.Injective target
  edge : ∀ x, G.Adj x.val (target x)
  allowed : ∀ x, target x ∈ U
  subset : U ⊆ T.verts
  separate : Disjoint T.verts X

namespace Attachment

variable (A : Attachment T X U)

def result : G.Subgraph where
  verts := T.verts ∪ X
  Adj u v := T.Adj u v ∨ (∃ x : X, x.val = u ∧ A.target x = v) ∨ ∃ x : X, x.val = v ∧ A.target x = u
  adj_sub := by
    rintro u v (h | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · exact T.adj_sub h
    · exact A.edge x
    · exact (A.edge x).symm
  edge_vert := by
    rintro u v (h | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · exact .inl (T.edge_vert h)
    · exact .inr x.property
    · exact .inl (A.subset (A.allowed x))
  symm := ⟨by
    rintro u v (h | h | h)
    · exact .inl (T.adj_symm h)
    · exact .inr (.inr h)
    · exact .inr (.inl h)⟩

lemma le : T ≤ A.result := ⟨Set.subset_union_left, fun _ _ h ↦ .inl h⟩

lemma adj (x : X) : A.result.Adj x.val (A.target x) := .inr (.inl ⟨x, rfl, rfl⟩)

lemma leaf (x : X) : A.result.neighborSet x.val = {A.target x} := by
  ext y
  constructor
  · rintro (h | ⟨z, he, rfl⟩ | ⟨z, rfl, he⟩)
    · exact (Set.disjoint_left.mp A.separate (T.edge_vert h) x.property).elim
    · exact congrArg A.target (Subtype.ext he)
    · exact (Set.disjoint_left.mp A.separate (A.subset (A.allowed z)) (he.symm ▸ x.property)).elim
  · rintro rfl
    exact A.adj x

lemma connected (hc : T.coe.Connected) : A.result.coe.Connected := by
  let i := Subgraph.inclusion A.le
  obtain ⟨a⟩ := hc.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨i a, ?_⟩
  rintro ⟨z, hz | hz⟩
  · exact Reachable.map i (hc a ⟨z, hz⟩)
  · let x : X := ⟨z, hz⟩
    let y : T.verts := ⟨A.target x, A.subset (A.allowed x)⟩
    exact (Reachable.map i (hc a y)).trans (Adj.reachable (A.result.adj_symm (A.adj x)))

private lemma edge_count (T : G.Subgraph) : Nat.card T.coe.edgeSet = T.edgeSet.ncard := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ (Sym2.map.injective
    (Subtype.val_injective (p := fun v ↦ v ∈ T.verts))), Subgraph.image_coe_edgeSet_coe]

variable [Finite V]

lemma tree (ht : T.coe.IsTree) : A.result.coe.IsTree := by
  have hc := A.connected ht.connected
  refine isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_
    hc.card_vert_le_card_edgeSet_add_one⟩
  let e (x : X) := s(x.val, A.target x)
  have he : A.result.edgeSet ⊆ T.edgeSet ∪ Set.range e := by
    rintro t
    induction t using Sym2.ind with
    | _ u v =>
      rintro (h | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨x, rfl⟩
      · exact .inr ⟨x, Sym2.eq_swap⟩
  have hcard : (Set.range e).ncard ≤ X.ncard := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans_eq (by simp)
  have ht' := (isTree_iff_connected_and_card.mp ht).2
  rw [edge_count, Nat.card_coe_set_eq] at ht' ⊢
  change A.result.edgeSet.ncard + 1 ≤ (T.verts ∪ X).ncard
  rw [Set.ncard_union_eq A.separate]
  have h := (Set.ncard_le_ncard he).trans (Set.ncard_union_le _ _)
  omega

lemma degree (hT : Subcubic T) (hu : ∀ v ∈ U, (T.neighborSet v).ncard ≤ 2) :
    Subcubic A.result := by
  intro v
  by_cases hv : v ∈ X
  · rw [show A.result.neighborSet v = _ from A.leaf ⟨v, hv⟩, Set.ncard_singleton]
    decide
  let Y := {y | ∃ x : X, x.val = y ∧ A.target x = v}
  have hs : A.result.neighborSet v ⊆ T.neighborSet v ∪ Y := by
    rintro y (h | ⟨x, rfl, _⟩ | h)
    · exact .inl h
    · exact (hv x.property).elim
    · exact .inr h
  have h := (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)
  rcases Y.eq_empty_or_nonempty with hy | ⟨_, x, rfl, hx⟩
  · rw [hy, Set.ncard_empty, add_zero] at h
    exact h.trans (hT v)
  have hl : Y.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    rintro _ ⟨a, rfl, ha⟩ _ ⟨b, rfl, hb⟩
    exact congrArg Subtype.val (A.injective (ha.trans hb.symm))
  exact h.trans (Nat.add_le_add (hu v (hx ▸ A.allowed x)) hl)

end Attachment

end Chvatal.Access
