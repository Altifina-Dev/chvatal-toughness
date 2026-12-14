import Chvatal.Rotations.Front

/-! # Replacing some of the lists by disjoint private lists -/

namespace Chvatal.Rotations

open Finset
open scoped Classical

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    {J : Finset E} {f g h : E → V} {I : Set V} {b d M : ℕ}

lemma hybrid (he : ∀ i, f i ∉ I → h i = g i)
    (hi : Set.InjOn h {i | f i ∈ I})
    (U : Finset V) (Q : E → Prop) [DecidablePred Q] :
    #{e ∈ J | Q e ∧ h e ∈ U} ≤ #{e ∈ (univ : Finset E) | Q e ∧ g e ∈ U} + U.card := by
  let T := {e ∈ J | Q e ∧ h e ∈ U}
  have hh : T ⊆ {e ∈ (univ : Finset E) | Q e ∧ g e ∈ U} ∪ {e ∈ T | f e ∈ I} := by
    intro e ht
    by_cases hn : f e ∈ I
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,hn⟩)
    · obtain ⟨_,hq,hu⟩ := mem_filter.mp ht
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hq,by rwa [← he e hn]⟩)
  apply (card_le_card hh).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_le_card_of_injOn h
  · intro e he
    exact (mem_filter.mp (mem_filter.mp he).1).2.2
  · exact hi.mono (fun _ hx ↦ (mem_filter.mp hx).2)

lemma Local.hybrid (hl : Local univ f g b M)
    (he : ∀ i, f i ∉ I → h i = g i) (hi : Set.InjOn h {i | f i ∈ I}) :
    Local J f h (b+1) M := by
  intro U hu
  rw [add_mul,one_mul]
  exact (Rotations.hybrid he hi U (fun e ↦ f e ∈ U)).trans (Nat.add_le_add_right (hl U hu) _)

lemma Bound.hybrid (hb : Bound univ g d)
    (he : ∀ i, f i ∉ I → h i = g i) (hi : Set.InjOn h {i | f i ∈ I}) :
    Bound J h (d+1) := by
  intro v
  have hh := Rotations.hybrid (J := J) he hi {v} (fun _ ↦ True)
  simp only [mem_singleton,true_and,card_singleton] at hh
  exact hh.trans (Nat.add_le_add_right (hb v) _)

end Chvatal.Rotations
