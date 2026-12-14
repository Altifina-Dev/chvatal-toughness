import Chvatal.Cuts.Transfer
import Chvatal.Cuts.Strong

/-! # Admissible partitions and their realization by a deletion -/

namespace Chvatal.Cuts

open SimpleGraph Finset
open scoped Classical

variable {X V : Type*} [Finite X] [Finite V]
    {T H : SimpleGraph X} {U Y Z : Set X} {r : ℕ}

abbrev Atom (T : SimpleGraph X) (U : Set X) := (T.induce U).ConnectedComponent

abbrev Partition (T : SimpleGraph X) (U : Set X) := Atom T U → Atom T U

def part (p : Partition T U) (C : Atom T U) : Set U :=
  {u | p ((T.induce U).connectedComponentMk u) = C}

def valid (T : SimpleGraph X) (U : Set X) (r : ℕ) (p : Partition T U) :=
  ∀ C, Fits X r (part p C).ncard

noncomputable def targets (T : SimpleGraph X) (U : Set X) (r : ℕ) :
    Finset (Partition T U) := ({p | valid T U r p} : Set (Partition T U)).toFinite.toFinset

/-- All partitions can be coded by maps on the initial pieces.
This version does not require the set of pieces to be nonempty. -/
theorem compress {A B : Type*} (f : A → B) :
    ∃ p : A → A, ∀ x y, p x = p y ↔ f x = f y := by
  have hs : ∀ b : Set.range f, ∃ a : A, f a = b.val := fun b ↦ b.property
  choose g hg using hs
  refine ⟨fun x ↦ g ⟨f x,x,rfl⟩,fun x y ↦ ⟨?_,?_⟩⟩
  · intro h
    exact (hg ⟨f x,x,rfl⟩).symm.trans ((congrArg f h).trans (hg ⟨f y,y,rfl⟩))
  · exact fun he ↦ congrArg g (Subtype.ext he)

omit [Finite X] in
lemma valid_id (h : Bounded T r U) : valid T U r id := by
  intro C
  have he : part (@id (Atom T U)) C = C.supp := by
    ext x
    exact (C.mem_supp_iff x).symm
  rw [he]
  exact h C

lemma atoms_le (ht : T.Connected) (hp : U ≠ Set.univ) : Nat.card (Atom T U) ≤ cost T U := by
  have he : Function.Injective (liftPart (T := T) (U := U)) := by
    intro C D e
    exact ConnectedComponent.supp_injective ((Set.image_injective.mpr Subtype.val_injective) e)
  have hc := count_pieces ht hp
  unfold pieces at hc
  rwa [← Set.ncard_eq_toFinset_card, Set.ncard_range_of_injective he] at hc

/-- The actual partition of U by components of H − Z is among the
targets prepared for U before the choice of Z. -/
theorem partition_of_slice (hs : Slice H r Z Y) (hle : T ≤ H) (hu : U ⊆ Y) :
    ∃ p ∈ targets T U r, ∀ x y : U, H.Adj x.val y.val →
      p ((T.induce U).connectedComponentMk x) = p ((T.induce U).connectedComponentMk y) := by
  have he (x : U) : x.val ∈ Zᶜ := fun e ↦ Set.disjoint_left.mp hs.disjoint (hu x.property) e
  let f : T.induce U →g H.induce Zᶜ := ⟨fun x ↦ ⟨x.val,he x⟩,fun e ↦ hle e⟩
  have hf : Function.Injective f :=
    fun _ _ e ↦ Subtype.ext (congrArg (fun x : ↥(Zᶜ) ↦ x.val) e)
  obtain ⟨p,hp⟩ := compress (ConnectedComponent.map f)
  refine ⟨p,?_,fun x y hxy ↦ (hp _ _).mpr ?_⟩
  · simp only [targets,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    intro C
    by_cases hn : (part p C).Nonempty
    swap
    · simp [Set.not_nonempty_iff_eq_empty.mp hn,Fits]
    obtain ⟨x,hx⟩ := hn
    let D := (H.induce Zᶜ).connectedComponentMk (f x)
    refine (hs.size D ⟨x.val,⟨f x,rfl,rfl⟩,hu x.property⟩).mono
      (Set.ncard_le_ncard_of_injOn f ?_ hf.injOn)
    intro y hy
    exact (D.mem_supp_iff _).mpr ((hp _ _).mp (Eq.trans hy (Eq.symm hx)))
  · exact ConnectedComponent.sound
      (show (H.induce Zᶜ).Adj (f x) (f y) from hxy).reachable

end Chvatal.Cuts
