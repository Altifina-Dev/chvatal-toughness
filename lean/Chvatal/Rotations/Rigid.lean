import Chvatal.Rotations.Assignment
import Chvatal.Groups.Envelopes

/-!
# An unordered replacement for the lexicographic move list

Freeze the blocker sets of the old moves. Minimize just the number of
blockers of a new move among all states respecting the frozen sets.
This one-dimensional minimum makes the extended family rigid as well.
-/

namespace Chvatal.Rotations.System

open Finset
open scoped Classical

variable {S N V M : Type*} (A : System S N V M) (F : Finset (Finset V)) (k : ℕ)
    (I : Finset N) (s : S) (L : Finset M)

structure Rigid : Prop where
  feasible : A.Feasible F k I s
  usable : A.usable s L
  separate : A.Separate F L
  nonempty : ∀ m ∈ L, (A.blockers F k I s m).Nonempty
  disjoint : (L : Set M).PairwiseDisjoint (A.blockers F k I s)
  fixed : ∀ t, A.Feasible F k I t → A.usable t L →
    (∀ m ∈ L, A.blockers F k I t m ⊆ A.blockers F k I s m) →
    ∀ m ∈ L, A.blockers F k I t m = A.blockers F k I s m

noncomputable def occupied := L.biUnion (A.blockers F k I s)

noncomputable def sources (root : N) := insert root (A.occupied F k I s L)

structure Candidate (root : N) (t : S) (m : M) : Prop where
  feasible : A.Feasible F k I t
  usable : A.usable t (insert m L)
  separate : A.Separate F (insert m L)
  fresh : m ∉ L
  source : A.src m ∈ A.sources F k I s L root
  same : ∀ n ∈ L, A.blockers F k I t n = A.blockers F k I s n
  disjoint : Disjoint (A.blockers F k I t m) (A.occupied F k I s L)

variable {A F k I s L} {root : N} {t : S} {m : M}

lemma rigid_nil (hf : A.Feasible F k I s) : A.Rigid F k I s ∅ := by
  refine ⟨hf,A.nil s,?_,by simp,?_,by simp⟩
  · intro m hm
    simp at hm
  · intro m hm
    simp at hm

lemma Rigid.size (h : A.Rigid F k I s L) : k*L.card ≤ (A.occupied F k I s L).card := by
  rw [occupied,card_biUnion h.disjoint,mul_comm]
  simpa only [smul_eq_mul] using card_nsmul_le_sum L
    (fun m ↦ (A.blockers F k I s m).card) k (fun m hm ↦ quota (h.nonempty m hm))

lemma occupied_sub (A : System S N V M) (F : Finset (Finset V)) (k : ℕ)
    (I : Finset N) (s : S) (L : Finset M) : A.occupied F k I s L ⊆ I := by
  intro i hi
  obtain ⟨m,_,hb⟩ := mem_biUnion.mp hi
  exact A.blockers_sub F k I s m hb

lemma Candidate.blocked (h : A.Rigid F k I s L) (c : A.Candidate F k I s L root t m)
    (hk : 0 < k) (hm : ∀ t, ¬ A.Feasible F k (insert root I) t) :
    (A.blockers F k I t m).Nonempty := by
  by_contra he
  obtain ⟨u,hu,hp,ho⟩ := A.play c.fresh c.usable
  have hf := move_free hk c.feasible (not_nonempty_iff_eq_empty.mp he) hp ho
  rcases mem_insert.mp c.source with hroot|hi
  · rw [hroot] at hf
    exact hm u hf
  have hs := A.occupied_sub F k I s L hi
  rw [insert_eq_of_mem hs] at hf
  have hd (n : M) (hn : n ∈ L) :
      A.blockers F k I u n ⊆ (A.blockers F k I s n).erase (A.src m) := by
    rw [← c.same n hn]
    exact old_blockers c.feasible hp ho (c.separate n (mem_insert_of_mem hn) m
      (mem_insert_self _ _) (fun e ↦ c.fresh (e ▸ hn)))
  obtain ⟨n,hn,hb⟩ := mem_biUnion.mp hi
  have eq := h.fixed u hf hu (fun n hn ↦ (hd n hn).trans (erase_subset _ _)) n hn
  exact notMem_erase _ _ (hd n hn (eq.symm ▸ hb))

lemma best (hex : ∃ t m, A.Candidate F k I s L root t m) :
    ∃ t m, A.Candidate F k I s L root t m ∧
      ∀ u n, A.Candidate F k I s L root u n →
        (A.blockers F k I t m).card ≤ (A.blockers F k I u n).card := by
  let P (a : ℕ) := ∃ t m, A.Candidate F k I s L root t m ∧ (A.blockers F k I t m).card = a
  have hp : ∃ a, P a := by
    obtain ⟨t,m,c⟩ := hex
    exact ⟨_,t,m,c,rfl⟩
  obtain ⟨t,m,c,hc⟩ := Nat.find_spec hp
  exact ⟨t,m,c,fun u n d ↦ hc.le.trans (Nat.find_min' hp ⟨u,n,d,rfl⟩)⟩

end Chvatal.Rotations.System
