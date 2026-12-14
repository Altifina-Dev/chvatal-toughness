import Chvatal.Access.Prepared

/-!
# The vertex set for the last path cover

Use the union of the 411 reserved trees as the region for the interiors
of the exit paths. This leaves every other vertex of E for the cover.
The only vertices of the prepared strands and Q used by a switch or an
access are the prescribed roots.
-/

namespace Chvatal.Access

open SimpleGraph

variable {V I : Type*} {G F : SimpleGraph V} {U S T E : Set V} {W : I → Rooted G}
    {D : Reserved G E (Fin 411)} {r : I → V}

def Reserved.precise (D : Reserved G E (Fin 411)) :
    Reserved G (⋃ i, (D.tree i).verts) (Fin 411) :=
  { D with contained := fun i ↦ Set.subset_iUnion (fun j ↦ (D.tree j).verts) i }

def Supply.precise (C : Supply W S T D F) : Supply W S T D.precise F :=
  ⟨C.choice, C.separate, C.attach, C.factor⟩

lemma Prepared.free (M : Prepared G r E) {x : V} (he : x ∉ E)
    (hx : ∀ i, x ∉ (M.item i).vertices) : x ∈ M.remaining := by
  refine ⟨fun ⟨i, hi⟩ ↦ hx i hi, ?_⟩
  rintro ⟨p, hp, hv⟩
  have hn : x ∉ p.ends := by
    intro ht
    obtain ⟨i, hi⟩ := M.exits.bundle.ends ⟨p, hp, ht⟩
    exact hx i (.inl ((M.item i).switch.exits_subset hi))
  exact he (M.exits.bundle.internal p hp x hv hn)

lemma Prepared.split_remaining (M : Prepared G r E)
    (h : U \ Set.range r ⊆ M.remaining) :
    M.remaining = (U ∪ (M.remaining \ U)) \ Set.range r := by
  ext x
  constructor
  · intro hx
    refine ⟨or_iff_not_imp_left.mpr fun hn ↦ ⟨hx, hn⟩, ?_⟩
    rintro ⟨i, rfl⟩
    exact hx.1 ⟨i, .inr (M.item i).access.start_mem_support⟩
  · rintro ⟨hx | hx, hn⟩
    · exact h ⟨hx, hn⟩
    · exact hx.1

theorem Supply.remainder [Finite V] [Finite I] [Nonempty I] (C : Supply W S T D F)
    (se : Disjoint (S ∪ T) E) (avoid : ∀ i, Disjoint (W i).tree.verts E)
    (even : Even (Nat.card I)) (sep : Disjoint U (S ∪ T ∪ E))
    (meets : ∀ i, (W i).tree.verts ∩ U ⊆ {(W i).root.val}) :
    ∃ (M : Prepared G (fun i ↦ (W i).root.val) (⋃ j, (D.tree j).verts)) (R : Set V),
      Disjoint U R ∧
      M.remaining = (U ∪ R) \ Set.range (fun i ↦ (W i).root.val) ∧
      E \ (⋃ j, (D.tree j).verts) ⊆ R ∧
      ∀ x, x ∉ U → x ∉ S ∪ T ∪ E → (∀ i, x ∉ (W i).tree.verts) → x ∈ R := by
  have sub : (⋃ j, (D.tree j).verts) ⊆ E := Set.iUnion_subset D.contained
  obtain ⟨M, eq⟩ := C.precise.prepared (se.mono_right sub)
    (fun i ↦ (avoid i).mono_right sub) even
  have used (i) : (M.item i).vertices ⊆ (W i).tree.verts ∪ (S ∪ T) := by
    rw [eq]
    exact (C.choice i).used
  refine ⟨M, M.remaining \ U, Set.disjoint_sdiff_right, M.split_remaining ?_, ?_, ?_⟩
  · rintro x ⟨hx, hn⟩
    have hh := Set.disjoint_left.mp sep hx
    refine M.free (fun h ↦ hh (.inr (sub h))) ?_
    intro i hi
    have htree := (used i hi).resolve_right (fun h ↦ hh (.inl h))
    exact hn ⟨i, (show x = (W i).root.val from meets i ⟨htree, hx⟩).symm⟩
  · rintro x ⟨hx, hn⟩
    refine ⟨M.free hn ?_, fun h ↦ Set.disjoint_left.mp sep h (.inr hx)⟩
    intro i hi
    exact (used i hi).elim (Set.disjoint_right.mp (avoid i) hx) (Set.disjoint_right.mp se hx)
  · intro x hu hh off
    refine ⟨M.free (fun h ↦ hh (.inr (sub h))) ?_, hu⟩
    exact fun i hi ↦ (used i hi).elim (off i) (fun h ↦ hh (.inl h))

end Chvatal.Access
