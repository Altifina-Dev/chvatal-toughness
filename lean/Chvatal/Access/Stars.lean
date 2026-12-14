import Chvatal.Access.Units

/-!
# Incidences at the center of a star
-/

namespace Chvatal.Access.Network

variable {V E : Type*} {N : Network V E} {x y z : V} {e : E} {B : Set E}

lemma star_mate (hi : N.Independent) (reg : N.Regular) (hz : z ∉ N.term)
    (he : e ∈ N.inc z) : ∃ x ∈ N.term, N.ends e = {z, x} := by
  obtain ⟨x, hn, hx⟩ := reg.mate he
  refine ⟨x, ?_, hx⟩
  by_contra ht
  apply hi e he.1
  unfold internal
  rw [hx]
  rintro _ (rfl | rfl) <;> assumption

noncomputable def mate (hi : N.Independent) (reg : N.Regular) (hz : z ∉ N.term)
    (a : N.inc z) : V := Classical.choose (star_mate hi reg hz a.property)

section

variable (hi : N.Independent) (reg : N.Regular) (hz : z ∉ N.term)

lemma mate_term (a : N.inc z) : mate hi reg hz a ∈ N.term :=
  (Classical.choose_spec (star_mate hi reg hz a.property)).1

lemma mate_ends (a : N.inc z) : N.ends a.val = {z, mate hi reg hz a} :=
  (Classical.choose_spec (star_mate hi reg hz a.property)).2

lemma mate_inc (a : N.inc z) : a.val ∈ N.inc (mate hi reg hz a) :=
  ⟨a.property.1, by rw [mate_ends hi reg hz]; exact .inr rfl⟩

include hi reg hz in
lemma mate_unit (a : N.inc z) : N.unitOf a.val = .inl z :=
  (unit_left hi reg a.property.1).mpr ⟨a.property.2, hz⟩

lemma mate_eq (a : N.inc z) (hx : x ∈ N.term) (he : x ∈ N.ends a.val) :
    mate hi reg hz a = x := by
  rw [mate_ends hi reg hz] at he
  exact ((Set.mem_insert_iff.mp he).resolve_left (fun h ↦ hz (h ▸ hx)) : x = mate hi reg hz a).symm

lemma mate_range : Set.range (mate hi reg hz) = N.units.members (.inl z) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨mate_term hi reg hz a, a.val, mate_inc hi reg hz a, mate_unit hi reg hz a⟩
  · rintro ⟨hx, e, he, hu⟩
    have h := (unit_left hi reg he.1).mp hu
    exact ⟨⟨e, he.1, h.1⟩, mate_eq hi reg hz _ hx he.2⟩

variable [Finite E]

lemma mate_inj (p : N.Prescription y B) : Function.Injective (mate hi reg hz) := by
  intro a b eq
  have he : b.val ∈ N.inc (mate hi reg hz a) := eq.symm ▸ mate_inc hi reg hz b
  exact Subtype.ext (unit_inj hi reg p (mate_term hi reg hz a) (mate_inc hi reg hz a) he
    ((mate_unit hi reg hz a).trans (mate_unit hi reg hz b).symm))

include hi reg hz in
lemma star_count (p : N.Prescription y B) :
    (N.units.members (.inl z)).ncard = (N.inc z).ncard := by
  rw [← mate_range hi reg hz, Set.ncard_range_of_injective (mate_inj hi reg hz p),
    Nat.card_coe_set_eq]

end

lemma star_lower [Finite E] (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B)
    (hz : z ∉ N.term) (he : e ∈ N.inc z) : 2 ≤ (N.units.members (.inl z)).ncard := by
  let a : N.inc z := ⟨e, he⟩
  let x := mate hi reg hz a
  have hp : 0 < (N.inc x ∩ N.inc z).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, mate_inc hi reg hz a, he⟩
  have h := terminal_star reg p (mate_term hi reg hz a) hz
  rw [star_count hi reg hz p]
  unfold x at hp
  omega

lemma unit_size [Finite E] (hi : N.Independent) (reg : N.Regular) (p : N.Prescription y B)
    (u : V ⊕ E) : (N.units.members u).ncard ≤ 3 := by
  rcases u with z | a
  · by_cases hz : z ∈ N.term
    · have h : N.units.members (.inl z) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨_, e, he, hu⟩
        exact ((unit_left hi reg he.1).mp hu).2 hz
      rw [h, Set.ncard_empty]; decide
    rw [star_count hi reg hz p]
    exact reg.small _ hz
  · rcases (N.units.members (.inr a)).eq_empty_or_nonempty with h | ⟨x, _, e, he, hu⟩
    · rw [h, Set.ncard_empty]; decide
    have eq := (unit_right hu).1
    obtain ⟨u, v, _, hv⟩ := reg.pair a (eq ▸ he.1)
    have sub : N.units.members (.inr a) ⊆ ({u,v} : Set V) := by
      rintro w ⟨_, b, hb, h⟩
      rw [← hv, ← (unit_right h).1]
      exact hb.2
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans (by simp))

end Chvatal.Access.Network
