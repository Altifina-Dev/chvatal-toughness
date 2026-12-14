import Chvatal.LocalHall.Spaced

/-!
# Prescribing both ends of each reserved triple

Before the quota step, temporarily remove the centers and require
the pair of sides of each triple to be adjacent. These prescribed
pairs form a matching inside C.
-/

noncomputable section

namespace Chvatal.LocalHall.Triples

open SimpleGraph

variable {V : Type*} {F P : SimpleGraph V} {A B C : Set V} {β : ℝ} {f : ℕ}
    (T : Triples F B C β f)

def left (c : T.centers) := (T.side (c,0)).val
def right (c : T.centers) := (T.side (c,1)).val

theorem left_mem (c : T.centers) : T.left c ∈ C := (T.side (c,0)).property
theorem right_mem (c : T.centers) : T.right c ∈ C := (T.side (c,1)).property

theorem out {v} (h : v ∈ C) : v ∉ T.centers :=
  fun hc => Set.disjoint_left.mp T.apart (T.subset hc) h

theorem ll {a b} (he : T.left a = T.left b) : a = b :=
  (Prod.mk.inj (T.side.injective (Subtype.ext he))).1

theorem rr {a b} (he : T.right a = T.right b) : a = b :=
  (Prod.mk.inj (T.side.injective (Subtype.ext he))).1

theorem lr (a b) : T.left a ≠ T.right b := fun he =>
  (show (0 : Fin 2) ≠ 1 by decide) (Prod.mk.inj (T.side.injective (Subtype.ext he))).2

theorem fresh_iff (G : SimpleGraph V) (c : T.centers) :
    T.Fresh G c ↔ G.neighborSet c.val = {T.left c, T.right c} := by
  have he : Set.range (fun b => (T.side (c,b)).val) = {T.left c, T.right c} := by
    ext x
    constructor
    · rintro ⟨b,rfl⟩
      fin_cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | h)
      · exact ⟨0,rfl⟩
      · exact ⟨1, (show x = T.right c from h).symm⟩
  rw [Fresh, he]

def duos : SimpleGraph V where
  Adj x y := ∃ c : T.centers, (x = T.left c ∧ y = T.right c) ∨ (y = T.left c ∧ x = T.right c)
  symm := ⟨by
    rintro x y ⟨c,h⟩
    exact ⟨c,h.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨c,h | h⟩
    · exact T.lr c c (h.1.symm.trans h.2)
    · exact T.lr c c (h.1.symm.trans h.2)⟩

theorem duo (c) : T.duos.Adj (T.left c) (T.right c) :=
  ⟨c, Or.inl ⟨rfl,rfl⟩⟩

theorem duo_mem {x y} (h : T.duos.Adj x y) : x ∈ C := by
  obtain ⟨c,⟨rfl,_⟩ | ⟨_,rfl⟩⟩ := h
  · exact T.left_mem c
  · exact T.right_mem c

theorem duo_unique {x y z} (h : T.duos.Adj x y) (k : T.duos.Adj x z) : y = z := by
  obtain ⟨c,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · obtain ⟨b,⟨h₁,rfl⟩ | ⟨_,h₂⟩⟩ := k
    · exact congrArg T.right (T.ll h₁)
    · exact (T.lr _ _ h₂).elim
  · obtain ⟨b,⟨h₁,_⟩ | ⟨rfl,h₂⟩⟩ := k
    · exact (T.lr _ _ h₁.symm).elim
    · exact congrArg T.left (T.rr h₂)

theorem prescribed_matching [Finite V] (hp : ∀ x, (P.neighborSet x).ncard ≤ 1)
    (hc : ∀ x ∈ C, P.neighborSet x = ∅) (x : V) :
    ((P ⊔ T.duos).neighborSet x).ncard ≤ 1 := by
  by_cases hx : x ∈ C
  · rw [neighborSet_sup, hc _ hx, Set.empty_union]
    exact Set.ncard_le_one_iff_subsingleton.mpr (fun _ hy _ hz => T.duo_unique hy hz)
  · refine (Set.ncard_le_ncard ?_).trans (hp x)
    rintro y (h | h)
    · exact h
    · exact (hx (T.duo_mem h)).elim

theorem prescribed_missing (ha : Disjoint A C) (hp : ∀ x ∈ A, P.neighborSet x = ∅)
    (x : V) (hx : x ∈ A) : (P ⊔ T.duos).neighborSet x = ∅ := by
  rw [neighborSet_sup, hp _ hx, Set.empty_union]
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ hy =>
    Set.disjoint_left.mp ha hx (T.duo_mem hy)

end Chvatal.LocalHall.Triples
