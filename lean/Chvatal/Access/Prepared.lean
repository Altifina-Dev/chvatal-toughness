import Chvatal.Access.Paths

/-!
# The vertices left after preparing accesses and pairing exits

The paths still needed have the roots as their ends. Their interiors
must partition the vertices outside the switches, the accesses and the
paths already joining exits.
-/

namespace Chvatal

open SimpleGraph

variable {V I : Type*} {G F : SimpleGraph V} {r : I → V} {E S T : Set V} {x : V}

lemma CycleSwitch.start_mem (W : CycleSwitch G) : W.a ∈ W.vertices :=
  (W.spans false _).mpr (.inl (W.left false).start_mem_support)

lemma CycleSwitch.not_exit (W : CycleSwitch G) : W.a ∉ W.exits := by
  rintro (he | he | he)
  · exact W.separate false _ (W.left false).start_mem_support
      ((show W.a = W.d from he).symm ▸ (W.right true).end_mem_support)
  · exact W.leftNe false he
  · exact W.leftNe true he

namespace Access

structure Prepared (G : SimpleGraph V) (r : I → V) (E : Set V) where
  item : ∀ i, AccessedSwitch G (r i)
  apart : Pairwise fun i j ↦ Disjoint (item i).vertices (item j).vertices
  proper : ∀ i, r i ∉ (item i).switch.vertices
  avoid : ∀ i, Disjoint (item i).vertices E
  exits : ExitPaths (fun i ↦ (item i).switch) E

namespace Prepared

variable (M : Prepared G r E) {i j : I}

def remaining := {x | (¬∃ i, x ∈ (M.item i).vertices) ∧
  ¬∃ p ∈ M.exits.paths, x ∈ p.vertices}

structure Completion (L : Set (SwitchPath G)) : Prop where
  pairs : Pairs L (Set.range r)
  fill : ∀ x, (∃ p ∈ L, x ∈ p.vertices ∧ x ∉ p.ends) ↔ x ∈ M.remaining

lemma unique (hi : x ∈ (M.item i).vertices) (hj : x ∈ (M.item j).vertices) : i = j :=
  Classical.byContradiction fun hn ↦ Set.disjoint_left.mp (M.apart hn) hi hj

lemma switch_mem (i) : (M.item i).switch.a ∈ (M.item i).vertices :=
  .inl (M.item i).switch.start_mem

lemma access_free (i) : r i ≠ (M.item i).switch.a := by
  intro he
  exact M.proper i ((congrArg (fun z ↦ z ∈ (M.item i).switch.vertices) he).mpr
    (M.item i).switch.start_mem)

lemma on_exit {p : SwitchPath G} (hp : p ∈ M.exits.paths)
    (hx : x ∈ p.vertices) (hi : x ∈ (M.item i).vertices) :
    x ∈ p.ends ∧ x ∈ (M.item i).switch.exits := by
  have he : x ∈ p.ends := by
    by_contra hn
    exact Set.disjoint_left.mp (M.avoid i) hi (M.exits.bundle.internal p hp _ hx hn)
  have hall : x ∈ pairedEnds M.exits.paths := ⟨p, hp, he⟩
  rw [M.exits.all] at hall
  obtain ⟨j, hj⟩ := hall
  exact ⟨he, M.unique (.inl ((M.item j).switch.exits_subset hj)) hi ▸ hj⟩

lemma off_access {p : SwitchPath G} (hp : p ∈ M.exits.paths)
    (hx : x ∈ p.vertices) (i) : x ∉ (M.item i).access.support := by
  intro hi
  have he := (M.on_exit hp hx (.inr hi : x ∈ (M.item i).vertices)).2
  have eq := (M.item i).meets _ hi ((M.item i).switch.exits_subset he)
  exact (M.item i).switch.not_exit (eq ▸ he)

end Prepared

theorem Supply.prepared [Finite V] [Finite I] [Nonempty I]
    {W : I → Rooted G} {D : Reserved G E (Fin 411)} (C : Supply W S T D F)
    (se : Disjoint (S ∪ T) E) (avoid : ∀ i, Disjoint (W i).tree.verts E)
    (even : Even (Nat.card I)) :
    ∃ M : Prepared G (fun i ↦ (W i).root.val) E, M.item = fun i ↦ (C.choice i).item := by
  obtain ⟨P⟩ := C.paths (se.mono_left Set.subset_union_left) even
  refine ⟨⟨fun i ↦ (C.choice i).item, C.separate, ?_, ?_, P⟩, rfl⟩
  · intro i hi
    exact Set.disjoint_left.mp (C.choice i).avoids (W i).root.property
      (.inl ((C.choice i).inside_first hi))
  · intro i
    exact (disjoint_sup_left.mpr ⟨avoid i, se⟩).mono_left (C.choice i).used

end Access

end Chvatal
