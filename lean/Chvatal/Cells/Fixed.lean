import Chvatal.Cells.Subdivide
import Chvatal.Cells.Retain
import Chvatal.Cells.Assembled

/-!
# From a set of starting marks to the fixed vertices

The retained rooted pieces give the subdivided trees used by the
two-choice matching theorem. Vertices of different cells stay disjoint
by uniqueness of the owner of each connector. The labels of the
starting marks give all edges needed by the matching.
-/

noncomputable section

namespace Chvatal.Cells.Links.Division

open SimpleGraph Finset
open scoped Classical

variable {V I : Type*} [Fintype V] {F J : SimpleGraph V} {R Z : Set V} {d s : ℕ}
    {L : Links F R Z d} {W : I → Finset V} (A : L.Division s W)

theorem label_iff {x : R} {i : A.Label} : A.label x = i ↔ x ∈ i.val := by
  constructor
  · intro h
    rw [← h]
    exact A.cells.mem_part (mem_univ _)
  · intro h
    exact Subtype.ext (A.cells.part_eq_of_mem i.property h)

def Starts (D : Finset R) (J : SimpleGraph V) (H : SimpleGraph A.Label) : Prop :=
  (∀ i : A.Label, ∃ y ∈ D, y ∈ i.val) ∧
  ∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ D, ∃ y ∈ D, A.label x = i ∧ A.label y = j ∧ J.Adj x.val y.val

def retain {D : Finset R} {H : SimpleGraph A.Label}
    (hdis : Disjoint R Z) (hle : F ≤ J) (h : A.Starts D J H) : RetainedCells J H where
  mark i := marks (A.kept D i.val)
  tree i := A.ambientTree (A.kept D i.val)
  isTree i := A.ambient_isTree (A.kept_rooted i.property (h.1 i)).choose_spec
  conn i := A.subdivide (A.kept D i.val)
  separate _ := A.subdivision_separate hdis _
  adj _ e x hx := hle (A.subdivision_adj _ e x hx)
  disjoint := by
    intro i j hne
    refine Set.disjoint_left.mpr ?_
    intro v hi hj
    obtain ⟨x, hx, hx'⟩ := A.subdivision_owner _ hi
    obtain ⟨y, hy, hy'⟩ := A.subdivision_owner _ hj
    have he := L.block_unique hdis hx' hy'
    have h₁ : A.label x = i := A.label_iff.mpr (A.kept_subset _ _ hx)
    have h₂ : A.label y = j := A.label_iff.mpr (A.kept_subset _ _ hy)
    exact hne (h₁.symm.trans ((congrArg A.label he).trans h₂))
  link := by
    intro i j hij
    obtain ⟨x, hx, y, hy, hi, hj, ha⟩ := h.2 hij
    exact ⟨x.val, ⟨x, A.kept_seed hx (A.label_iff.mp hi), rfl⟩,
      y.val, ⟨y, A.kept_seed hy (A.label_iff.mp hj), rfl⟩, ha⟩

theorem even_labels : Even (Nat.card A.Label) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact A.even

variable {A} {D : Finset R} {H : SimpleGraph A.Label} (hdis : Disjoint R Z)
    (hle : F ≤ J) (h : A.Starts D J H)

theorem retained_owner {v : V} (hv : v ∈ (A.retain hdis hle h).Q) :
    ∃ X, ∃ x ∈ A.kept D X, v ∈ L.block x := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
  exact ⟨i.val, A.subdivision_owner _ hi⟩

theorem retained_subset : (A.retain hdis hle h).Q ⊆ R ∪ Z := by
  intro v hv
  obtain ⟨_, x, _, hx⟩ := retained_owner hdis hle h hv
  rcases mem_insert.mp hx with rfl | hx
  · exact Or.inl x.property
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact Or.inr (L.connector (x, i)).property

theorem retained_even : Even (A.retain hdis hle h).Q.ncard :=
  (A.retain hdis hle h).even_Q A.even_labels

theorem retained_cost (i : I) :
    (((A.retain hdis hle h).Q ∩ ↑(W i)).ncard : ℝ) ≤
      (s : ℝ) ^ (19.97 : ℝ) + ∑ x ∈ D, A.cost i x :=
  A.covered_by_starts hdis (fun _ => retained_owner hdis hle h) i

theorem retained_mark {x : R} (hx : x ∈ D) :
    x.val ∈ (A.retain hdis hle h).mark (A.label x) :=
  ⟨x, A.kept_seed hx (A.label_iff.mp rfl), rfl⟩

end Chvatal.Cells.Links.Division
