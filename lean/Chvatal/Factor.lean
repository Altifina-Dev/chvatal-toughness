import Chvatal.Factor.Components
import Chvatal.Factor.Expansion
import Chvatal.Factor.Lift
import Mathlib.Tactic.Linarith

/-! # Even regular factors of tough graphs (Lemma 2.3) -/

namespace Chvatal

open SimpleGraph Factor

variable {V : Type*} [Finite V] {G : SimpleGraph V} {f t : ℕ}

/-- A slightly stronger bound obtained by counting the low and high
degrees separately. The only matching theorem used is Tutte's theorem. -/
theorem Tough.even_factor (h : Tough G t) (hn : 2 * t + 1 ≤ Nat.card V)
    (hf : 0 < f) (he : Even f) (ht : 2 * f * (2 * f + 1) + 2 * f ≤ t) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ x, (H.neighborSet x).ncard = f := by
  apply exists_regular_of_matching
  by_contra hm
  have ht4 : 4 ≤ t := by nlinarith
  have hd : ∀ x : V, (G.neighborSet x).Nonempty := by
    intro x
    have := h.min_degree hn x
    exact (Set.ncard_pos (s := G.neighborSet x)).mp (by omega)
  obtain ⟨X,Y,hxy,hbad⟩ := obstruction hf he hd hm
  have hb := cost_bound hxy ht (fun _ ↦ h.independent_expansion hn)
  rw [Nat.mul_assoc] at hb
  have ha := Nat.le_mul_of_pos_left X.ncard hf
  have hy := Nat.le_mul_of_pos_left Y.ncard hf
  have hc : 2 ≤ Nat.card (G.induce (X ∪ Y)ᶜ).ConnectedComponent := by omega
  have hc' := (Nat.mul_le_mul_right _ ht4).trans (h (X ∪ Y) hc)
  rw [Set.ncard_union_eq hxy] at hc'
  omega

/-- The parameter choice in Lemma 2.3 of the manuscript. -/
theorem exists_regular_factor (hf : 2 ≤ f) (he : Even f)
    (h : Tough G (100 * f ^ 2)) (hn : 200 * f ^ 2 + 1 ≤ Nat.card V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ x, (H.neighborSet x).ncard = f := by
  apply h.even_factor (by omega) (by omega) he
  nlinarith

end Chvatal
