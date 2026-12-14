import Chvatal.Cells.Projection

/-!
# Local separation of the path charges of different tree edges

Two marks are close when their charges both meet one small ball.
A double-radius ball controls the number of partners. A large ball
covered by a family of small balls receives at most two contributions
per member of that family, one from each end of a single tree edge.
-/

noncomputable section

namespace Chvatal.Cells

open Finset SimpleGraph
open scoped Classical

variable {V U I K : Type*} [Fintype V] {G : SimpleGraph V} {label : V → K}

def Touch (A : U → Finset U) (S : V → Finset U) (i : U) (x : V) : Prop :=
  (S x ∩ A i).Nonempty

def close (A : U → Finset U) (S : V → Finset U) (x : V) : Finset V :=
  univ.filter fun y => ∃ i, Touch A S i x ∧ Touch A S i y

theorem close_symm {A : U → Finset U} {S : V → Finset U} {x y : V}
    (h : y ∈ close A S x) : x ∈ close A S y := by
  obtain ⟨i, hx, hy⟩ := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨mem_univ _, i, hy, hx⟩

theorem close_card {A D : U → Finset U} {S : V → Finset U} {L t h : ℝ}
    (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hd : ∀ i, ∀ u ∈ A i, ∀ v ∈ A i, v ∈ D u)
    (hD : ∀ u, ((D u).card : ℝ) ≤ t) (hS : ∀ x, ((S x).card : ℝ) ≤ L)
    (hm : ∀ u, ((univ.filter fun x => u ∈ S x).card : ℝ) ≤ h) (x : V) :
    ((close A S x).card : ℝ) ≤ L * t * h := by
  let T := (S x).biUnion D
  let M := fun u => univ.filter fun x => u ∈ S x
  have hc : (T.card : ℝ) ≤ L * t := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ _ (fun u _ => hD u)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hS _) ht
  have hsub : close A S x ⊆ T.biUnion M := by
    intro y hy
    obtain ⟨i, ⟨u, hu⟩, ⟨v, hv⟩⟩ := (mem_filter.mp hy).2
    obtain ⟨hus, hua⟩ := mem_inter.mp hu
    obtain ⟨hvs, hva⟩ := mem_inter.mp hv
    exact mem_biUnion.mpr ⟨v, mem_biUnion.mpr ⟨u, hus, hd _ _ hua _ hva⟩,
      mem_filter.mpr ⟨mem_univ _, hvs⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ (fun u _ => hm u)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hh

namespace Projected

variable (S : V → Finset U) (T : Finset (Projected G label))

def contribution (X : Finset U) (e : Projected G label) : ℝ :=
  ∑ x ∈ e.ends, ((S x ∩ X).card : ℝ)

def bill (X : Finset U) : ℝ := ∑ e ∈ T, contribution S X e

theorem bill_one {A : U → Finset U} {L : ℝ} (hL : 0 ≤ L)
    (hS : ∀ x, ((S x).card : ℝ) ≤ L)
    (hfree : ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → ∀ x ∈ e.ends, ∀ y ∈ e'.ends,
      y ∉ close A S x) (i : U) : bill S T (A i) ≤ 2 * L := by
  let W := T.filter fun e => ∃ x ∈ e.ends, Touch A S i x
  have hw : W.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro e he f hf
    obtain ⟨he, x, hx, hx'⟩ := mem_filter.mp he
    obtain ⟨hf, y, hy, hy'⟩ := mem_filter.mp hf
    by_contra hn
    exact hfree _ he _ hf hn _ hx _ hy (mem_filter.mpr ⟨mem_univ _, i, hx', hy'⟩)
  have heq : bill S T (A i) = ∑ e ∈ W, contribution S (A i) e := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro e he hnot
    refine sum_eq_zero ?_
    intro x hx
    have hh : ¬ (S x ∩ A i).Nonempty :=
      fun h => hnot (mem_filter.mpr ⟨he, x, hx, h⟩)
    rw [not_nonempty_iff_eq_empty.mp hh, card_empty, Nat.cast_zero]
  have hc (e : Projected G label) : contribution S (A i) e ≤ 2 * L := by
    refine (sum_le_card_nsmul e.ends _ L (fun x _ =>
      (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (hS x))).trans ?_
    rw [ends_card, nsmul_eq_mul, Nat.cast_ofNat]
  rw [heq]
  refine (sum_le_card_nsmul _ _ _ (fun e _ => hc e)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hw)

theorem bill_bound {A : U → Finset U} {L : ℝ} (hL : 0 ≤ L)
    (hS : ∀ x, ((S x).card : ℝ) ≤ L)
    (hfree : ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → ∀ x ∈ e.ends, ∀ y ∈ e'.ends,
      y ∉ close A S x) (X Z : Finset U) (hcover : X ⊆ Z.biUnion A) :
    bill S T X ≤ Z.card * (2 * L) := by
  have hc (x : V) : ((S x ∩ X).card : ℝ) ≤ ∑ i ∈ Z, ((S x ∩ A i).card : ℝ) := by
    have hh : S x ∩ X ⊆ Z.biUnion fun i => S x ∩ A i := by
      rw [← inter_biUnion]
      exact inter_subset_inter Subset.rfl hcover
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card hh).trans card_biUnion_le)
  have he (e : Projected G label) :
      contribution S X e ≤ ∑ i ∈ Z, contribution S (A i) e := by
    unfold contribution
    rw [sum_comm (s := Z)]
    exact sum_le_sum fun x _ => hc x
  refine (sum_le_sum (s := T) (fun e _ => he e)).trans ?_
  rw [sum_comm]
  exact (sum_le_card_nsmul _ _ _ (fun i _ => bill_one S T hL hS hfree i)).trans_eq
    (nsmul_eq_mul _ _)

end Projected

end Chvatal.Cells
