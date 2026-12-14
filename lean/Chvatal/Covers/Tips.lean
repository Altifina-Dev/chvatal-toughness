import Chvatal.Covers.State

/-! # At most two names in a component -/

namespace Chvatal.Covers.State

open Finset SimpleGraph Strands
open scoped Classical

variable {V N : Type*} [Fintype V] [Fintype N] {T : Setup V} (s : State T N)
    {i j : N} {x y : V}

lemma at_most_two (x : V) : {i | s.pos i = x}.ncard ≤ 2 := by
  have := s.count x
  have := T.bound x
  omega

lemma sole (h : s.graph.Reachable (s.pos i) y) (hn : s.pos i ≠ y)
    (he : s.pos j = s.pos i) : j = i := by
  have hp : 0 < deg s.graph (s.pos i) := by
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    obtain ⟨p⟩ := h
    cases p with
    | nil => exact (hn rfl).elim
    | cons h _ => exact ⟨_,h⟩
  have hh := s.count (s.pos i)
  have := T.bound (s.pos i)
  have hm : {k | s.pos k = s.pos i}.ncard ≤ 1 := by omega
  exact Set.ncard_le_one_iff_subsingleton.mp hm he rfl

lemma two (X : Finset N) (hc : ∀ i ∈ X, ∀ j ∈ X, s.graph.Reachable (s.pos i) (s.pos j)) :
    X.card ≤ 2 := by
  by_cases hh : ∃ i ∈ X, ∃ j ∈ X, s.pos i ≠ s.pos j
  · obtain ⟨i,hi,j,hj,hn⟩ := hh
    have hs : X ⊆ {i,j} := by
      intro k hk
      have h := s.best.linear.tips (s.tip i) (s.tip j) (s.tip k) hn
        (hc i hi j hj) (hc i hi k hk)
      rcases h with he|he
      · exact mem_insert.mpr (.inl (s.sole (hc i hi j hj) hn he))
      · exact mem_insert_of_mem (mem_singleton.mpr (s.sole (hc j hj i hi) hn.symm he))
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
  · rcases X.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [h]
    have hs : (X : Set N) ⊆ {k | s.pos k = s.pos i} := by
      intro k hk
      exact by_contra fun hn ↦ hh ⟨k,hk,i,hi,hn⟩
    simpa only [Set.ncard_coe_finset] using (Set.ncard_le_ncard hs).trans (s.at_most_two _)

lemma count_union (X : Finset N) (R : Finset V)
    (hs : ∀ i ∈ X, ∃ v ∈ R, s.graph.Reachable (s.pos i) v) :
    X.card ≤ 2*R.card := by
  let L (v : V) := {i ∈ X | s.graph.Reachable (s.pos i) v}
  have hh : X ⊆ R.biUnion L := by
    intro i hi
    obtain ⟨v,hv,hr⟩ := hs i hi
    exact mem_biUnion.mpr ⟨_,hv,mem_filter.mpr ⟨hi,hr⟩⟩
  have hc (v : V) : (L v).card ≤ 2 :=
    s.two _ fun _ hi _ hj ↦ (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  apply (card_le_card hh).trans
  apply card_biUnion_le.trans
  simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum (s := R) (fun v _ ↦ hc v)

end Chvatal.Covers.State
