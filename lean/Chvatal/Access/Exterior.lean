import Chvatal.Access.Extend

/-!
# Disjointness and coverage after extending every root path
-/

namespace Chvatal.Access.Prepared

open SimpleGraph

variable {V I : Type*} {G : SimpleGraph V} {r : I → V} {E : Set V} {x : V}
    {M : Prepared G r E} {L : Set (SwitchPath G)} {p q : SwitchPath G} {i : I}

namespace Completion

variable (h : M.Completion L)
include h

lemma on_item (hp : p ∈ L) (ext : M.Extension p q)
    (hx : x ∈ q.vertices) (hi : x ∈ (M.item i).vertices) :
    r i ∈ p.ends ∧ x ∈ (M.item i).access.support := by
  rcases (ext.vertices x).mp hx with hv | ⟨j, he, hj⟩
  · obtain ⟨rfl, he⟩ := h.at_root hp hv hi
    exact ⟨he, (M.item i).access.start_mem_support⟩
  · obtain rfl := M.unique hi (.inr hj : x ∈ (M.item j).vertices)
    exact ⟨he, hj⟩

lemma on_switch (hp : p ∈ L) (ext : M.Extension p q) (hx : x ∈ q.vertices)
    (hi : x ∈ (M.item i).switch.vertices) : x ∈ q.ends := by
  obtain ⟨he, ha⟩ := h.on_item hp ext hx (.inl hi : x ∈ (M.item i).vertices)
  exact (ext.ends x).mpr ⟨i, he, (M.item i).meets _ ha hi⟩

lemma no_exit (hp : p ∈ L) (ext : M.Extension p q) {t : SwitchPath G}
    (ht : t ∈ M.exits.paths) : Disjoint q.vertices t.vertices := by
  refine Set.disjoint_left.mpr fun x hx ht' ↦ ?_
  rcases (ext.vertices x).mp hx with hv | ⟨i, _, hi⟩
  · by_cases he : x ∈ p.ends
    · have hm : x ∈ pairedEnds L := ⟨_, hp, he⟩
      rw [h.pairs.ends] at hm
      obtain ⟨i, rfl⟩ := hm
      exact M.off_access ht ht' i (M.item i).access.start_mem_support
    · exact ((h.fill x).mp ⟨p, hp, hv, he⟩).2 ⟨t, ht, ht'⟩
  · exact M.off_access ht ht' i hi

lemma separate (hp : p ∈ L) (ext : M.Extension p q)
    {p' q' : SwitchPath G} (hp' : p' ∈ L) (ext' : M.Extension p' q') (hn : p ≠ p') :
    Disjoint q.vertices q'.vertices := by
  refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
  have hd := Set.disjoint_left.mp (h.pairs.disjoint hp hp' hn)
  by_cases hm : ∃ i, x ∈ (M.item i).vertices
  · obtain ⟨i, hi⟩ := hm
    exact hd (p.ends_subset (h.on_item hp ext hx hi).1)
      (p'.ends_subset (h.on_item hp' ext' hx' hi).1)
  have no (s : SwitchPath G) : ¬∃ i, r i ∈ s.ends ∧ x ∈ (M.item i).access.support :=
    fun ⟨i, _, hi⟩ ↦ hm ⟨i, .inr hi⟩
  exact hd (((ext.vertices x).mp hx).resolve_right (no p))
    (((ext'.vertices x).mp hx').resolve_right (no p'))

lemma root (i) : ∃ p : L, r i ∈ p.val.ends := by
  have he : r i ∈ pairedEnds L := h.pairs.ends.symm ▸ (show r i ∈ Set.range r from ⟨i, rfl⟩)
  obtain ⟨p, hp, he⟩ := he
  exact ⟨⟨p, hp⟩, he⟩

end Completion

variable {f : L → SwitchPath G}

def exterior (M : Prepared G r E) (f : L → SwitchPath G) :
    L ⊕ M.exits.paths → SwitchPath G := Sum.elim f Subtype.val

namespace Completion

variable (h : M.Completion L) (hf : ∀ a, M.Extension a.val (f a))
include h hf

lemma disjoint : SwitchPath.Separated (M.exterior f) := by
  rintro (a | a) (b | b) hn
  · exact h.separate a.property (hf a) b.property (hf b)
      (fun he ↦ hn (congrArg Sum.inl (Subtype.ext he)))
  · exact h.no_exit a.property (hf a) b.property
  · exact (h.no_exit b.property (hf b) a.property).symm
  · exact M.exits.bundle.disjoint a.property b.property
      (fun he ↦ hn (congrArg Sum.inr (Subtype.ext he)))

lemma ends (x) : (∃ j, x ∈ (M.exterior f j).ends) ↔ ∃ i, x ∈ (M.item i).switch.terminals := by
  constructor
  · rintro ⟨a | a, hx⟩
    · obtain ⟨i, _, he⟩ := ((hf a).ends x).mp hx
      exact ⟨i, .inl he⟩
    · have hm : x ∈ pairedEnds M.exits.paths := ⟨a.val, a.property, hx⟩
      rw [M.exits.all] at hm
      obtain ⟨i, hi⟩ := hm
      exact ⟨i, .inr hi⟩
  · rintro ⟨i, hi | hi⟩
    · obtain ⟨a, ha⟩ := h.root i
      exact ⟨.inl a, ((hf a).ends x).mpr ⟨i, ha, hi⟩⟩
    · have hm : x ∈ pairedEnds M.exits.paths := by
        rw [M.exits.all]
        exact ⟨i, hi⟩
      obtain ⟨q, hq, hx⟩ := hm
      exact ⟨.inr ⟨q, hq⟩, hx⟩

lemma covers (x) (hx : ¬∃ i, x ∈ (M.item i).switch.vertices) :
    ∃ j, x ∈ (M.exterior f j).vertices := by
  by_cases hm : ∃ i, x ∈ (M.item i).vertices
  · obtain ⟨i, hi⟩ := hm
    obtain ⟨a, ha⟩ := h.root i
    exact ⟨.inl a, ((hf a).vertices x).mpr
      (.inr ⟨i, ha, hi.resolve_left (fun h ↦ hx ⟨i, h⟩)⟩)⟩
  by_cases he : ∃ q ∈ M.exits.paths, x ∈ q.vertices
  · obtain ⟨q, hq, hv⟩ := he
    exact ⟨.inr ⟨q, hq⟩, hv⟩
  obtain ⟨p, hp, hx', _⟩ := (h.fill x).mpr ⟨hm, he⟩
  exact ⟨.inl ⟨p, hp⟩, ((hf ⟨p, hp⟩).vertices x).mpr (.inl hx')⟩

lemma interiors (x) :
    (∃ j, x ∈ (M.exterior f j).vertices ∧ x ∉ (M.exterior f j).ends) ↔
      ¬∃ i, x ∈ (M.item i).switch.vertices := by
  constructor
  · rintro ⟨a | a, hx, hn⟩ ⟨i, hi⟩
    · exact hn (h.on_switch a.property (hf a) hx hi)
    · exact hn (M.on_exit a.property hx (.inl hi : x ∈ (M.item i).vertices)).1
  · intro hx
    obtain ⟨j, hj⟩ := h.covers hf x hx
    refine ⟨j, hj, fun he ↦ ?_⟩
    obtain ⟨i, hi⟩ := (h.ends hf x).mp ⟨j, he⟩
    rcases hi with he | he
    · exact hx ⟨i, he.symm ▸ (M.item i).switch.start_mem⟩
    · exact hx ⟨i, (M.item i).switch.exits_subset he⟩

end Completion

end Chvatal.Access.Prepared
