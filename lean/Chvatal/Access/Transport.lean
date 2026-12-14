import Chvatal.MakeSwitch.Basic

/-!
# Moving switches to the ambient graph and extending the access
-/

namespace Chvatal

open SimpleGraph

variable {V U : Type*} {G : SimpleGraph V} {H : SimpleGraph U} {v x : V}

namespace CycleSwitch

/-- Transport the two possible path pairings by an injective homomorphism. -/
def map (W : CycleSwitch G) (f : G →g H) (hf : Function.Injective f) : CycleSwitch H where
  a := f W.a
  b := fun t ↦ f (W.b t)
  d := f W.d
  vertices := f '' W.vertices
  left := fun t ↦ (W.left t).map f
  right := fun t ↦ (W.right t).map f
  leftPath := fun t ↦ (W.leftPath t).map hf
  rightPath := fun t ↦ (W.rightPath t).map hf
  leftNe := fun t ↦ hf.ne (W.leftNe t)
  rightNe := fun t ↦ hf.ne (W.rightNe t)
  spans := by
    intro t y
    rw [Walk.support_map, Walk.support_map, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases (W.spans t z).mp hz with h | h
      · exact .inl ⟨z, h, rfl⟩
      · exact .inr ⟨z, h, rfl⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨z, (W.spans t z).mpr (.inl hz), rfl⟩
      · exact ⟨z, (W.spans t z).mpr (.inr hz), rfl⟩
  separate := by
    intro t y
    rw [Walk.support_map, Walk.support_map, List.mem_map, List.mem_map]
    rintro ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    exact W.separate t z hz (hf he ▸ hw)

/-- The three terminals other than the one reached by the access. -/
def exits (W : CycleSwitch G) : Set V := {W.d, W.b false, W.b true}

lemma exits_subset (W : CycleSwitch G) : W.exits ⊆ W.vertices := by
  rintro y (rfl | rfl | rfl)
  · exact (W.spans false _).mpr (.inr (W.right true).end_mem_support)
  · exact (W.spans false _).mpr (.inl (W.left false).end_mem_support)
  · exact (W.spans true _).mpr (.inl (W.left true).end_mem_support)

lemma exits_ncard (W : CycleSwitch G) : W.exits.ncard = 3 := by
  have hb : W.b false ≠ W.b true := by
    intro he
    exact W.separate false _ (W.left false).end_mem_support (he.symm ▸ (W.right true).start_mem_support)
  have hd : W.d ∉ ({W.b false, W.b true} : Set V) := by
    simp [(W.rightNe false).symm, (W.rightNe true).symm]
  rw [exits, Set.ncard_insert_of_notMem hd, Set.ncard_insert_of_notMem
    (show W.b false ∉ ({W.b true} : Set V) from hb), Set.ncard_singleton]

end CycleSwitch

namespace AccessedSwitch

variable (S : AccessedSwitch G v)

lemma start_mem : v ∈ S.vertices := .inr S.access.start_mem_support

def map (f : G →g H) (hf : Function.Injective f) : AccessedSwitch H (f v) where
  switch := S.switch.map f hf
  access := S.access.map f
  simple := S.simple.map hf
  meets := by
    intro y
    change y ∈ (S.access.map f).support → y ∈ f '' S.switch.vertices → y = f S.switch.a
    rw [Walk.support_map, List.mem_map]
    rintro ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    exact congrArg f (S.meets z hz (hf he ▸ hw))

lemma map_vertices (f : G →g H) (hf : Function.Injective f) :
    (S.map f hf).vertices = f '' S.vertices := by
  ext y
  change y ∈ f '' S.switch.vertices ∪ {z | z ∈ (S.access.map f).support} ↔ _
  rw [vertices, Set.image_union, Set.mem_union, Set.mem_union, Walk.support_map]
  exact or_congr_right List.mem_map

/-- A path ending at the starting vertex can be used as a prefix if
it misses all the remaining vertices. -/
def prepend (p : G.Walk x v) (hp : p.IsPath)
    (disj : ∀ y, y ∈ p.support → y ∈ S.vertices → y = v) : AccessedSwitch G x where
  switch := S.switch
  access := p.append S.access
  simple := MakeSwitch.append_path hp S.simple fun y hy hz ↦ disj y hy (.inr hz)
  meets := by
    intro y hy hz
    rw [Walk.mem_support_append_iff] at hy
    rcases hy with h | h
    · have he := disj y h (.inl hz)
      rw [he] at hz ⊢
      exact S.meets v S.access.start_mem_support hz
    · exact S.meets y h hz

lemma prepend_vertices (p : G.Walk x v) (hp : p.IsPath)
    (disj : ∀ y, y ∈ p.support → y ∈ S.vertices → y = v) :
    (S.prepend p hp disj).vertices = {z | z ∈ p.support} ∪ S.vertices := by
  ext y
  simp only [vertices, prepend, Set.mem_union, Set.mem_ofPred_eq, Walk.mem_support_append_iff]
  tauto

end AccessedSwitch

end Chvatal
