import Chvatal.Rotations.Rigid

/-! # Extending a rigid family until no new move is available -/

namespace Chvatal.Rotations.System

open Finset
open scoped Classical

variable {S N V M : Type*} {A : System S N V M} {F : Finset (Finset V)} {k : ℕ}
    {I : Finset N} {s : S} {L : Finset M} {root : N}

theorem Rigid.extend (h : A.Rigid F k I s L) (hk : 0 < k)
    (hm : ∀ t, ¬ A.Feasible F k (insert root I) t)
    (hex : ∃ t m, A.Candidate F k I s L root t m) :
    ∃ t m, m ∉ L ∧ A.Rigid F k I t (insert m L) := by
  obtain ⟨t,m,c,hmin⟩ := best hex
  refine ⟨t,m,c.fresh,c.feasible,c.usable,c.separate,?_,?_,?_⟩
  · intro n hn
    rcases mem_insert.mp hn with rfl|hn
    · exact c.blocked h hk hm
    · rw [c.same _ hn]
      exact h.nonempty _ hn
  · have hd (n : M) (hn : n ∈ L) :
        Disjoint (A.blockers F k I t m) (A.blockers F k I t n) := by
      rw [c.same n hn]
      exact c.disjoint.mono_right (subset_biUnion_of_mem (A.blockers F k I s) hn)
    intro x hx' y hy' hn
    change Disjoint (A.blockers F k I t x) (A.blockers F k I t y)
    rcases mem_insert.mp hx' with rfl|hx <;> rcases mem_insert.mp hy' with rfl|hy
    · exact (hn rfl).elim
    · exact hd _ hy
    · exact (hd _ hx).symm
    · rw [c.same _ hx,c.same _ hy]
      exact h.disjoint hx hy hn
  · intro u hf hu hs
    have hu' := A.mono (subset_insert _ _) hu
    have same := h.fixed u hf hu' fun n hn ↦
      (hs n (mem_insert_of_mem hn)).trans (c.same n hn).subset
    have hsub := hs m (mem_insert_self _ _)
    have c' : A.Candidate F k I s L root u m :=
      ⟨hf,hu,c.separate,c.fresh,c.source,same,c.disjoint.mono_left hsub⟩
    intro n hn
    rcases mem_insert.mp hn with rfl|hn
    · exact eq_of_subset_of_card_le hsub (hmin _ _ c')
    · exact (same _ hn).trans (c.same _ hn).symm

theorem maximal (hf : A.Feasible F k I s) (hk : 0 < k)
    (hm : ∀ t, ¬ A.Feasible F k (insert root I) t) :
    ∃ t L, A.Rigid F k I t L ∧ ¬ ∃ u m, A.Candidate F k I t L root u m := by
  by_contra! h
  have grow (n : ℕ) : ∃ t L, A.Rigid F k I t L ∧ L.card = n := by
    induction n with
    | zero => exact ⟨s,∅,rigid_nil hf,card_empty⟩
    | succ n ih =>
      obtain ⟨t,L,ht,hl⟩ := ih
      obtain ⟨u,m,hfresh,hu⟩ := ht.extend hk hm (h _ _ ht)
      exact ⟨u,insert m L,hu,by rw [card_insert_of_notMem hfresh,hl]⟩
  obtain ⟨t,L,ht,hl⟩ := grow (I.card+1)
  have he := (Nat.le_mul_of_pos_left L.card hk).trans
    (ht.size.trans (card_le_card (A.occupied_sub F k I t L)))
  omega

end Chvatal.Rotations.System
