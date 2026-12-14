import Chvatal.Cuts.Boundary
import Chvatal.Cuts.Bands

/-! # The initial groups at one scale of a deletion -/

namespace Chvatal.Cuts

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {T H : SimpleGraph V} {U W : Set V}

def liftPart (C : (T.induce U).ConnectedComponent) : Set V :=
  Subtype.val '' C.supp

lemma part_connected (C : (T.induce U).ConnectedComponent) :
    (T.induce (liftPart C)).Connected := by
  let f : C.toSimpleGraph →g T.induce (liftPart C) :=
    ⟨fun x ↦ ⟨x.val.val,x.val,x.property,rfl⟩,fun e ↦ e⟩
  apply Connected.map f _ C.connected_toSimpleGraph
  rintro ⟨x,⟨y,hy,rfl⟩⟩
  exact ⟨⟨y,hy⟩,rfl⟩

lemma part_nonempty (C : (T.induce U).ConnectedComponent) : (liftPart C).Nonempty :=
  C.nonempty_supp.image _

lemma part_card (C : (T.induce U).ConnectedComponent) :
    (liftPart C).ncard = C.supp.ncard :=
  Set.ncard_image_of_injective _ Subtype.val_injective

lemma part_sub (C : (T.induce U).ConnectedComponent) : liftPart C ⊆ U := by
  rintro x ⟨y,_,rfl⟩
  exact y.property

variable [Finite V]

noncomputable def pieces (T : SimpleGraph V) (U : Set V) :=
  (Set.range (liftPart (T := T) (U := U))).toFinite.toFinset

@[simp] lemma mem_pieces :
    W ∈ pieces T U ↔ ∃ C : (T.induce U).ConnectedComponent, liftPart C = W := by
  simp [pieces,Set.mem_range]

lemma bag_pieces (T : SimpleGraph V) (U : Set V) : bag (pieces T U) = U := by
  ext x
  constructor
  · intro hx
    obtain ⟨W,hw⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hw,hx⟩ := Set.mem_iUnion.mp hw
    obtain ⟨C,rfl⟩ := mem_pieces.mp hw
    exact part_sub C hx
  · intro hx
    let C := (T.induce U).connectedComponentMk ⟨x,hx⟩
    exact Set.mem_iUnion.mpr ⟨liftPart C,
      Set.mem_iUnion.mpr ⟨mem_pieces.mpr ⟨C,rfl⟩,⟨x,hx⟩,rfl,rfl⟩⟩

lemma blocks_pieces (T : SimpleGraph V) (U : Set V) : Blocks T (pieces T U) := by
  intro X hx Y hy hne
  obtain ⟨C,rfl⟩ := mem_pieces.mp hx
  obtain ⟨D,rfl⟩ := mem_pieces.mp hy
  constructor
  · apply Set.disjoint_left.mpr
    rintro x ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    have e : v = u := Subtype.ext he
    exact hne (congrArg liftPart (ConnectedComponent.eq_of_common_vertex hu (e ▸ hv)))
  · rintro x ⟨u,hu,rfl⟩ y ⟨v,hv,rfl⟩ h
    have he : (T.induce U).Adj u v := h
    exact hne (congrArg liftPart (ConnectedComponent.eq_of_common_vertex
      ((C.mem_supp_congr_adj he).mp hu) hv))

lemma cost_pos (h : T.Connected) (hu : U.Nonempty) (hp : U ≠ Set.univ) : 0 < cost T U :=
  (Set.ncard_pos (s := boundary T U)).mpr (boundary_nonempty h hu hp)

lemma count_pieces (ht : T.Connected) (hp : U ≠ Set.univ) :
    (pieces T U).card ≤ cost T U := by
  have hh (W : Set V) (hw : W ∈ pieces T U) : 1 ≤ cost T W := by
    obtain ⟨C,rfl⟩ := mem_pieces.mp hw
    apply cost_pos ht (part_nonempty _)
    intro he
    exact hp (Set.eq_univ_of_univ_subset (he ▸ part_sub C))
  have := card_nsmul_le_sum _ _ _ hh
  rwa [smul_eq_mul, mul_one, ← (blocks_pieces T U).cost_bag, bag_pieces] at this

lemma size_le_cost {r : ℕ} (ht : T.Connected) (hp : U ≠ Set.univ)
    (h : ∀ C : (T.induce U).ConnectedComponent, C.supp.ncard ≤ 2*r) :
    U.ncard ≤ 2*r*cost T U := by
  have hh (W : Set V) (hw : W ∈ pieces T U) : W.ncard ≤ 2*r := by
    obtain ⟨C,rfl⟩ := mem_pieces.mp hw
    exact (part_card C).trans_le (h C)
  have he := sum_le_card_nsmul _ _ _ hh
  rw [smul_eq_mul, ← (blocks_pieces T U).size_bag, bag_pieces, mul_comm] at he
  exact he.trans (Nat.mul_le_mul_left _ (count_pieces ht hp))

end Chvatal.Cuts
