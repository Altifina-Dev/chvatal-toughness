import Chvatal.Strands.Tips
import Chvatal.Strands.Together

/-!
# Paths after the simultaneous changes

The old end set is O, and X is the set of new names. A singleton
carries one name of each kind. Every other name is an end of exactly
one nontrivial path. No nontrivial path has two new names.
-/

namespace Chvatal.Strands

open SimpleGraph
open scoped Classical

variable {V : Type*} {G B H : SimpleGraph V} {U X : Set V} {x : V}

structure Result (H : SimpleGraph V) (Q : Set (SwitchPath G)) (U O X : Set V) : Prop where
  components : Components H Q
  ends : Access.pairedEnds Q = (O ∪ X) \ (O ∩ X)
  cover : ∀ x, (∃ p ∈ Q, x ∈ p.vertices) ↔ x ∈ U \ (O ∩ X)
  old : ∀ p ∈ Q, ∀ a ∈ p.ends, ∀ b ∈ p.ends, a ≠ b → a ∈ X → b ∈ O
  singleton : ∀ x ∈ O ∩ X, H.neighborSet x = ∅

variable [Finite V]

lemma Original.degree (h : Original G U B) (x) :
    (B.neighborSet x).ncard + (if x ∈ tips B U then 1 else 0) = if x ∈ U then 2 else 0 := by
  by_cases hx : x ∈ U
  · have := (Set.ncard_pos (Set.toFinite _)).mpr (h.positive _ hx)
    have := h.linear x
    rw [ite_eq_left hx]
    by_cases hm : x ∈ tips B U
    · rw [ite_eq_left hm]
      have h₁ : (B.neighborSet x).ncard ≤ 1 := hm.2
      omega
    · rw [ite_eq_right hm]
      have h₁ : ¬ (B.neighborSet x).ncard ≤ 1 := fun h ↦ hm ⟨hx, h⟩
      omega
  · have he : B.neighborSet x = ∅ := Set.eq_empty_of_forall_notMem
      fun _ e ↦ hx (h.support _ _ e)
    simp [he, hx, tips]

private lemma incidence_cases (m : ℕ) (a b c : Prop) [Decidable a] [Decidable b] [Decidable c]
    (h : m + (if a then 1 else 0) + (if b then 1 else 0) = if c then 2 else 0) :
    (m % 2 = 1 ↔ (b ∨ a) ∧ ¬ (b ∧ a)) ∧ (0 < m ↔ c ∧ ¬ (b ∧ a)) := by
  split_ifs at h <;> simp_all

namespace Activated

variable (s : Activated G B X H) (h : Original G U B)
include s h

lemma incidence (x) : (H.neighborSet x).ncard + (if x ∈ X then 1 else 0) +
    (if x ∈ tips B U then 1 else 0) = if x ∈ U then 2 else 0 := by
  rw [s.degree, h.degree]

lemma ends : oddEnds H = (tips B U ∪ X) \ (tips B U ∩ X) := by
  ext x
  have hc := s.incidence h x
  change (H.neighborSet x).ncard % 2 = 1 ↔
    (x ∈ tips B U ∨ x ∈ X) ∧ ¬ (x ∈ tips B U ∧ x ∈ X)
  exact (incidence_cases _ _ _ _ hc).1

lemma used (x) : (H.neighborSet x).Nonempty ↔ x ∈ U \ (tips B U ∩ X) := by
  rw [← Set.ncard_pos (Set.toFinite _)]
  change 0 < (H.neighborSet x).ncard ↔ x ∈ U ∧ ¬ (x ∈ tips B U ∧ x ∈ X)
  have hc := s.incidence h x
  exact (incidence_cases _ _ _ _ hc).2

theorem result : ∃ Q : Set (SwitchPath G), Result H Q U (tips B U) X := by
  have lin : Linear H := by
    intro x
    have := s.degree x
    have := h.linear x
    omega
  obtain ⟨Q, hQ⟩ := lin.components s.acyclic s.sub
  have ends := hQ.pairs.ends.trans (s.ends h)
  refine ⟨Q, hQ, ends, fun v ↦ (hQ.covers v).trans (s.used h v), ?_, ?_⟩
  · intro p hp a ha b hb hn hx
    have he : b ∈ Access.pairedEnds Q := ⟨p, hp, hb⟩
    rw [ends] at he
    exact he.1.resolve_right (fun hy ↦ s.apart hx hy hn
      (p.reaches (hQ.sub _ hp) (p.ends_subset ha) (p.ends_subset hb)))
  · intro x hx
    exact Set.not_nonempty_iff_eq_empty.mp (mt (s.used h x).mp (fun he ↦ he.2 hx))

end Activated

end Chvatal.Strands
