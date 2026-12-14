import Chvatal.LocalHall.SpacedCover

/-!
# The matching and demands at one block

An old path with both ends in the block gives a prescribed pair.
At a vertex incident with an old edge but no pair the demand is one.
The sum of the demand and the old degree is always two plus the
degree of the prescribed matching.
-/

namespace Chvatal.Sequence

open SimpleGraph Strands
open scoped Classical

variable {V W : Type*} (H : SimpleGraph V) (e : W ↪ V)

def matching : SimpleGraph W where
  Adj x y := H.Reachable (e x) (e y) ∧ x ≠ y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

noncomputable def demand (x : W) :=
  2 + ((matching H e).neighborSet x).ncard - (H.neighborSet (e x)).ncard

variable {H e} [Finite V] [Finite W] {A B C : Set W}

lemma degree_pos {x y : V} (hr : H.Reachable x y) (hn : x ≠ y) :
    0 < (H.neighborSet x).ncard := by
  apply (Set.ncard_pos (Set.toFinite _)).mpr
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact (hn rfl).elim
  | cons h _ => exact ⟨_,h⟩

lemma matching_degree (h : Linear H) (ht : ∀ x, Tip H (e x)) (x : W) :
    ((matching H e).neighborSet x).ncard ≤ 1 := by
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro y hy z hz
  change (matching H e).Adj x y at hy
  change (matching H e).Adj x z at hz
  apply e.injective
  exact h.other (ht x) ⟨hy.1,e.injective.ne hy.2.symm,ht y⟩
    ⟨hz.1,e.injective.ne hz.2.symm,ht z⟩

lemma cost (h : Linear H) (ht : ∀ x, Tip H (e x)) (x : W) :
    ((matching H e).neighborSet x).ncard ≤ (H.neighborSet (e x)).ncard := by
  rcases ((matching H e).neighborSet x).eq_empty_or_nonempty with he|⟨y,hy⟩
  · simp [he]
  change (matching H e).Adj x y at hy
  exact (matching_degree h ht x).trans (degree_pos hy.1 (e.injective.ne hy.2))

lemma prescription (h : Linear H) (ht : ∀ x, Tip H (e x))
    (hf : ∀ x ∈ A ∪ B ∪ C, (H.neighborSet (e x)).ncard = 0) :
    LocalHall.Prescription (matching H e) (demand H e) A B C := by
  have hh (x : W) : (H.neighborSet (e x)).ncard ≤ 1 := ht x
  have hm (x : W) (hx : x ∈ A ∪ B ∪ C) :
      ((matching H e).neighborSet x).ncard = 0 := Nat.eq_zero_of_le_zero ((cost h ht x).trans_eq (hf x hx))
  refine ⟨matching_degree h ht,fun x hx ↦ ?_,fun x ↦ ?_,fun x hx ↦ ?_,fun x hx ↦ ?_⟩
  · by_contra hn
    have := (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_iff_ne_empty.mpr hn)
    exact (hm x hx).not_gt this
  · unfold demand
    have := cost h ht x
    have := hh x
    omega
  · simp [demand,hm x hx,hf x hx]
  · have := (Set.ncard_pos (Set.toFinite _)).mpr hx
    have := cost h ht x
    have := hh x
    unfold demand
    omega

end Chvatal.Sequence
