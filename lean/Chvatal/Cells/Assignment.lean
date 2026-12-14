import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Distinct connectors for the marks

Assign d different neighbors to each mark in a single Hall matching.
The degree bounds for the two sides are compared over the reals, without
rounding them separately.
-/

namespace Chvatal.Cells

open Finset SimpleGraph Function
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- Neighbors in the designated set, with the set as their type. -/
def nbr (S : Set V) (x : V) : Set S := {y | G.Adj x y.val}

theorem nbr_card (S : Set V) (x : V) :
    (nbr G S x).ncard = (S ∩ G.neighborSet x).ncard := by
  rw [← Set.ncard_image_of_injective (nbr G S x) Subtype.val_injective]
  congr 1
  ext y
  exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩,
    fun h => ⟨⟨y, h.1⟩, h.2, rfl⟩⟩

/-- A trial is one of the d connectors owned by a mark. -/
abbrev Index (R : Set V) (d : ℕ) := R × Fin d

variable {G} [Fintype V] {R Z : Set V} {d : ℕ}

/-- A connector is used at most once, even across different owners. -/
theorem assign_connectors {b : ℝ} (hb : 0 < b)
    (hl : ∀ u ∈ R, d * b ≤ ((Z ∩ G.neighborSet u).ncard : ℝ))
    (hr : ∀ z ∈ Z, ((R ∩ G.neighborSet z).ncard : ℝ) ≤ b) :
    ∃ c : Index R d ↪ Z, ∀ j, G.Adj j.1.val (c j).val := by
  let T (j : Index R d) := (nbr G Z j.1.val).toFinite.toFinset
  have hm (j : Index R d) (z : Z) : z ∈ T j ↔ G.Adj j.1.val z.val := by
    simp [T, nbr]
  have hall (s : Finset (Index R d)) : s.card ≤ (s.biUnion T).card := by
    let r := fun j z => z ∈ T j
    have left (j) (hj : j ∈ s) :
        d * b ≤ (((s.biUnion T).bipartiteAbove r j).card : ℝ) := by
      have hsub : T j ⊆ (s.biUnion T).bipartiteAbove r j :=
        fun z hz => (mem_bipartiteAbove r).mpr ⟨mem_biUnion.mpr ⟨j, hj, hz⟩, hz⟩
      refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hsub))
      have h := hl j.1 j.1.2
      rw [← nbr_card, Set.ncard_eq_toFinset_card _ (nbr G Z j.1.val).toFinite] at h
      exact h
    have right (z) (_ : z ∈ s.biUnion T) :
        ((s.bipartiteBelow r z).card : ℝ) ≤ d * b := by
      let S : Set (Index R d) := nbr G R z.val ×ˢ (Set.univ : Set (Fin d))
      have hsub : (↑(s.bipartiteBelow r z) : Set (Index R d)) ⊆ S := by
        intro j hj
        have h := (mem_bipartiteBelow r).mp hj
        exact ⟨((hm j z).mp h.2).symm, Set.mem_univ _⟩
      have hcard := Set.ncard_le_ncard hsub
      unfold S at hcard
      rw [Set.ncard_coe_finset, Set.ncard_prod, Set.ncard_univ,
        Nat.card_fin, nbr_card] at hcard
      refine (Nat.cast_le.mpr hcard).trans ?_
      rw [Nat.cast_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hr _ z.property) (Nat.cast_nonneg _)
    have h := Finset.card_nsmul_le_card_nsmul r left right
    rw [nsmul_eq_mul, nsmul_eq_mul] at h
    by_cases hd : d = 0
    · subst d
      have he : s = ∅ := by
        ext j
        exact (Fin.elim0 j.2)
      simp [he]
    have hp : 0 < (d : ℝ) * b := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)) hb
    exact Nat.cast_le.mp (le_of_mul_le_mul_right h hp)
  obtain ⟨c, hi, hc⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  exact ⟨⟨c, hi⟩, fun j => (hm j _).mp (hc j)⟩

end Chvatal.Cells
