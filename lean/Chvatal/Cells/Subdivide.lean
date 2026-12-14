import Chvatal.Cells.Construction
import Chvatal.Choices

/-!
# Subdividing a retained tree with the chosen connectors

For each retained edge the two endpoint marks determine a nonempty
set of trial indices. Selecting any one gives an injection on the
edges, since an index determines both endpoints. Its owner is a
retained mark of that same tree.
-/

noncomputable section

namespace Chvatal.Cells.Links.Division

open SimpleGraph Finset
open scoped Classical

variable {V I : Type*} [Fintype V] {F : SimpleGraph V} {R Z : Set V} {d s : ℕ}
    {L : Links F R Z d} {W : I → Finset V} (A : L.Division s W)

def marks (X : Finset R) : Set V := Subtype.val '' (↑X : Set R)

def equiv (X : Finset R) : marks X ≃ X where
  toFun x := ⟨x.property.choose, x.property.choose_spec.1⟩
  invFun x := ⟨x.val.val, x.val, x.property, rfl⟩
  left_inv x := Subtype.ext x.property.choose_spec.2
  right_inv x := Subtype.ext (Subtype.ext
    (show (⟨x.val.val, x.val, x.property, rfl⟩ : marks X).property.choose.val = x.val.val from
      (⟨x.val.val, x.val, x.property, rfl⟩ : marks X).property.choose_spec.2))

def ambientTree (X : Finset R) := (A.tree X).comap (equiv X)

theorem ambient_isTree {X : Finset R} {r : R} (h : A.centers.forest.Rooted X r) :
    (A.ambientTree X).IsTree :=
  (Iso.comap (equiv X) (A.tree X)).isTree_iff.mpr (A.centers.forest.isTree h)

theorem edge_index (X : Finset R) (e : (A.ambientTree X).edgeSet) :
    ∃ j : Index R d,
      s(j.1, L.head j) = Sym2.map (fun x => (equiv X x).val) e.val := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact A.realizes (show (A.tree X).Adj (equiv X x) (equiv X y) from he)

def subdivide (X : Finset R) : (A.ambientTree X).edgeSet ↪ V where
  toFun e := (L.connector (A.edge_index X e).choose).val
  inj' := by
    intro e f hef
    have hh := L.connector.injective (Subtype.ext hef)
    have he := (A.edge_index X e).choose_spec
    rw [hh, (A.edge_index X f).choose_spec] at he
    exact Subtype.ext (Sym2.map.injective
      (Subtype.val_injective.comp (equiv X).injective) he.symm)

theorem subdivision_adj (X : Finset R) (e : (A.ambientTree X).edgeSet)
    (x : marks X) (hx : x ∈ e.val) : F.Adj x.val (A.subdivide X e) := by
  let j := (A.edge_index X e).choose
  have he : s(j.1, L.head j) = Sym2.map (fun x => (equiv X x).val) e.val :=
    (A.edge_index X e).choose_spec
  have hm : (equiv X x).val ∈ s(j.1, L.head j) :=
    he.symm ▸ Sym2.mem_map.mpr ⟨x, hx, rfl⟩
  have hv : (equiv X x).val.val = x.val := x.property.choose_spec.2
  change F.Adj x.val (L.connector j).val
  rw [← hv]
  rcases Sym2.mem_iff.mp hm with hm | hm
  · rw [hm]
    exact L.first _
  · rw [hm]
    exact (L.second _).symm

theorem subdivision_owner (X : Finset R) {v : V}
    (hv : v ∈ marks X ∪ Set.range (A.subdivide X)) :
    ∃ x ∈ X, v ∈ L.block x := by
  rcases hv with ⟨x, hx, rfl⟩ | ⟨e, rfl⟩
  · exact ⟨x, hx, mem_insert_self _ _⟩
  · let j := (A.edge_index X e).choose
    have he : s(j.1, L.head j) = Sym2.map (fun x => (equiv X x).val) e.val :=
      (A.edge_index X e).choose_spec
    have hm : j.1 ∈ Sym2.map (fun x => (equiv X x).val) e.val :=
      he ▸ Sym2.mem_mk_left _ _
    obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hm
    have hx' : j.1 ∈ X := hx ▸ (equiv X x).property
    exact ⟨j.1, hx', mem_insert_of_mem (mem_image.mpr ⟨j.2, mem_univ _, rfl⟩)⟩

theorem subdivision_separate (hd : Disjoint R Z) (X : Finset R) :
    Disjoint (marks X) (Set.range (A.subdivide X)) := by
  refine hd.mono ?_ ?_
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rintro _ ⟨e, rfl⟩
    exact (L.connector _).property

end Chvatal.Cells.Links.Division
