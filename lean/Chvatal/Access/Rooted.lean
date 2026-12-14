import Chvatal.Access.Attach

/-!
# Access from a root through the chosen leaf

The path from the root to the leaf is a walk in the tree itself.
Only its inclusion into the host graph is used to concatenate it
with the access from the leaf.
-/

namespace Chvatal.Access

open SimpleGraph

variable {V I J : Type*} {G F : SimpleGraph V} {S T E : Set V}

structure Rooted (G : SimpleGraph V) where
  tree : G.Subgraph
  isTree : tree.coe.IsTree
  root : tree.verts

/-- Leaves of the given tree. A singleton counts as its own leaf. -/
def Rooted.leaves (W : Rooted G) :=
  {z | z ∈ W.tree.verts ∧ (W.tree.neighborSet z).ncard ≤ 1}

structure RootedChoice (W : Rooted G) (S T : Set V) where
  leaf : V
  isLeaf : leaf ∈ W.leaves
  tail : AccessedSwitch G leaf
  inside : tail.switch.vertices ⊆ S
  rest : tail.vertices \ {leaf} ⊆ S ∪ T
  branch : W.tree.coe.Walk W.root ⟨leaf, isLeaf.1⟩
  simple : branch.IsPath
  avoids : Disjoint W.tree.verts (S ∪ T)

namespace RootedChoice

variable {W : Rooted G} (C : RootedChoice W S T)

def walk : G.Walk W.root.val C.leaf := C.branch.map W.tree.hom

lemma in_tree (z) (hz : z ∈ C.walk.support) : z ∈ W.tree.verts := by
  change z ∈ (C.branch.map W.tree.hom).support at hz
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨v, _, rfl⟩ := hz
  exact v.property

lemma meets (z) (hz : z ∈ C.walk.support) (ht : z ∈ C.tail.vertices) : z = C.leaf := by
  by_contra hn
  exact Set.disjoint_left.mp C.avoids (C.in_tree z hz) (C.rest ⟨ht, hn⟩)

lemma walk_simple : C.walk.IsPath := C.simple.map Subgraph.hom_injective

def item : AccessedSwitch G W.root.val :=
  C.tail.prepend C.walk C.walk_simple C.meets

lemma inside_first : C.item.switch.vertices ⊆ S := C.inside

lemma vertices : C.item.vertices = {z | z ∈ C.walk.support} ∪ (C.tail.vertices \ {C.leaf}) := by
  unfold item
  rw [AccessedSwitch.prepend_vertices]
  ext z
  constructor
  · rintro (hz | hz)
    · exact .inl hz
    · by_cases h : z = C.leaf
      · exact .inl (h.symm ▸ C.walk.end_mem_support)
      · exact .inr ⟨hz, h⟩
  · exact fun h ↦ h.imp_right fun hz ↦ hz.1

lemma used : C.item.vertices ⊆ W.tree.verts ∪ (S ∪ T) := by
  rw [C.vertices]
  exact Set.union_subset_union (fun z hz ↦ C.in_tree z hz) C.rest

lemma separate {W' : Rooted G} (D : RootedChoice W' S T)
    (trees : Disjoint W.tree.verts W'.tree.verts)
    (tails : Disjoint (C.tail.vertices \ {C.leaf}) (D.tail.vertices \ {D.leaf})) :
    Disjoint C.item.vertices D.item.vertices := by
  rw [C.vertices, D.vertices]
  refine Set.disjoint_left.mpr ?_
  rintro z (h | h) (g | g)
  · exact Set.disjoint_left.mp trees (C.in_tree z h) (D.in_tree z g)
  · exact Set.disjoint_left.mp C.avoids (C.in_tree z h) (D.rest g)
  · exact Set.disjoint_left.mp D.avoids (D.in_tree z g) (C.rest h)
  · exact Set.disjoint_left.mp tails h g

end RootedChoice

/-- Trees reserved for the exits, with designated attachment sets. -/
structure Reserved (G : SimpleGraph V) (E : Set V) (J : Type*) where
  tree : J → G.Subgraph
  targets : J → Set V
  contained : ∀ j, (tree j).verts ⊆ E
  separate : Pairwise fun i j ↦ Disjoint (tree i).verts (tree j).verts
  isTree : ∀ j, (tree j).coe.IsTree
  subcubic : ∀ j, Subcubic (tree j)
  allowed : ∀ j, targets j ⊆ (tree j).verts
  low : ∀ j, ∀ z ∈ targets j, ((tree j).neighborSet z).ncard ≤ 2

def exits {W : I → Rooted G} (C : ∀ b, RootedChoice (W b) S T) :=
  ExitLists.allExits (fun b ↦ (C b).item.switch)

/-- The selected switches, their accesses and the attachments of every
exit to each reserved tree. -/
structure Supply (W : I → Rooted G) (S T : Set V) (D : Reserved G E J) (F : SimpleGraph V) where
  choice : ∀ b, RootedChoice (W b) S T
  separate : Pairwise fun b c ↦ Disjoint (choice b).item.vertices (choice c).item.vertices
  attach : ∀ j, Attachment (D.tree j) (exits choice) (D.targets j)
  factor : ∀ j x, F.Adj x.val ((attach j).target x)

namespace Supply

variable {W : I → Rooted G} {D : Reserved G E J} (C : Supply W S T D F)

def result (j : J) := (C.attach j).result

lemma isTree [Finite V] (j : J) : (C.result j).coe.IsTree :=
  (C.attach j).tree (D.isTree j)

lemma subcubic [Finite V] (j : J) : Subcubic (C.result j) :=
  (C.attach j).degree (D.subcubic j) (D.low j)

lemma leaf (j : J) (x : exits C.choice) : (C.result j).neighborSet x.val = {(C.attach j).target x} :=
  (C.attach j).leaf x

lemma intersection {i j : J} (hne : i ≠ j) :
    (C.result i).verts ∩ (C.result j).verts = exits C.choice := by
  change ((D.tree i).verts ∪ exits C.choice) ∩ ((D.tree j).verts ∪ exits C.choice) = _
  rw [← Set.inter_union_distrib_right, Set.disjoint_iff_inter_eq_empty.mp (D.separate hne),
    Set.empty_union]

end Supply

end Chvatal.Access
