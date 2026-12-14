import Chvatal.Strands.Positions

/-!
# Presenting core positions on the vertex set of a module

Only the ambient vertex type and the covered set change. The indices
of strands, positions and contacts are unchanged.
-/

noncomputable section

namespace Chvatal.Cells.Positions

variable {W V X S : Type*} {U : Set W} {s a l : ℕ} (P : Positions U X S s a l) (e : W ↪ V)

abbrev imageEquiv (e : W ↪ V) (U : Set W) := Equiv.Set.image e U e.injective

lemma value (z : e '' U) : e ((imageEquiv e U).symm z).val = z.val :=
  congrArg Subtype.val ((imageEquiv e U).apply_symm_apply z)

def liftedNear (v : V) := {u | ∃ w, e w = v ∧ u ∈ P.near w}

lemma liftedNear_size (v) : (P.liftedNear e v).ncard ≤ s^120 := by
  by_cases hv : v ∈ Set.range e
  · obtain ⟨w, rfl⟩ := hv
    have eq : P.liftedNear e (e w) = P.near w := by
      ext x
      exact ⟨fun ⟨u, h, h'⟩ ↦ e.injective h ▸ h', fun h ↦ ⟨w, rfl, h⟩⟩
    rw [eq]
    exact P.incidence w
  have eq : P.liftedNear e v = ∅ := Set.eq_empty_of_forall_notMem
    fun _ ⟨w, hw, _⟩ ↦ hv ⟨w, hw⟩
  simp [eq]

def lift : Positions (e '' U) X S s a l where
  x u := e (P.x u)
  possible u := (imageEquiv e U).symm ⁻¹' P.possible u
  many u := by
    have he : (imageEquiv e U).symm ⁻¹' P.possible u = imageEquiv e U '' P.possible u := by
      ext z
      exact ⟨fun h ↦ ⟨_, h, (imageEquiv e U).apply_symm_apply z⟩,
        by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
    rw [he, Set.ncard_image_of_injective _ (imageEquiv e U).injective]
    exact P.many _
  different u z h := by
    rw [← value e z]
    exact e.injective.ne (P.different u _ h)
  strands i := e '' P.strands i
  apart := by
    intro i j hn
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨u, hu, he⟩
    exact Set.disjoint_left.mp (P.apart hn) hw (e.injective he ▸ hu)
  size i := by rw [Set.ncard_image_of_injective _ e.injective]; exact P.size _
  touch u z := P.touch u ((imageEquiv e U).symm z)
  hasX u z h := by
    obtain ⟨i, hi, hx⟩ := P.hasX u ((imageEquiv e U).symm z) h
    exact ⟨i, hi, _, hx, rfl⟩
  hasZ u z h := by
    obtain ⟨i, hi, hz⟩ := P.hasZ u ((imageEquiv e U).symm z) h
    exact ⟨i, hi, _, hz, value e z⟩
  count u z h := P.count u _ h
  near := P.liftedNear e
  incidence := P.liftedNear_size e
  reaches u z h := ⟨_, value e z, P.reaches u _ h⟩
  meets := by
    intro u z h i hi
    obtain ⟨w, hw, hn⟩ := P.meets u ((imageEquiv e U).symm z) h i hi
    exact ⟨e w, ⟨w, hw, rfl⟩, w, rfl, hn⟩

end Chvatal.Cells.Positions
