import Chvatal.Cells.Geometry
import Chvatal.Cells.Groups
import Chvatal.Cells.Independent

/-!
# The projected tree and simultaneous charge estimates

The layer theorem takes a graph on the marks with local sparsity,
expanding independent sets and the component power bound. Each label
has between b and Bb marks. A geometric cover controls the weights of
the end marks selected in a single tree spanning all the labels.
-/

namespace Chvatal.Cells

open Finset SimpleGraph Cuts
open scoped Classical

variable {V U I K : Type*} [Fintype V] [Fintype K] [Nonempty K]
    {G : SimpleGraph V} {label : V → K} {f L q B : ℕ} {c b : ℝ}

theorem layer (hp : Power G (1 / 4) c)
    (hf : 0 < f) (hq : 4 * f ≤ q)
    (hs : ∀ X : Set V, X.ncard ≤ L → ∀ H : SimpleGraph X, H ≤ G.induce X →
      (∀ x, (H.neighborSet x).ncard ≤ f) → 4 * H.edgeSet.ncard ≤ f * X.ncard)
    (hex : ∀ I : Set V, G.IsIndepSet I → q * I.ncard ≤ (neighbors G I).ncard)
    (hc : 0 < c) (hb : 200 ≤ b) (hbc : b * c ≤ (L : ℝ) ^ (1 / 4 : ℝ))
    (hl : ∀ k, b ≤ ({v | label v = k}.ncard : ℝ))
    (hu : ∀ k, ({v | label v = k}.ncard : ℝ) ≤ B * b)
    (S : V → Finset U) (A D : U → Finset U) (W Z : I → Finset U)
    {t h a p : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hd : ∀ i, ∀ u ∈ A i, ∀ v ∈ A i, v ∈ D u)
    (hD : ∀ u, ((D u).card : ℝ) ≤ t) (hS : ∀ x, ((S x).card : ℝ) ≤ a)
    (hm : ∀ u, ((univ.filter fun x => u ∈ S x).card : ℝ) ≤ h)
    (hsmall : a * t * h ≤ b / 25) (hcover : ∀ i, W i ⊆ (Z i).biUnion A)
    (hcovers : ∀ i, (Z i).card * (2 * a) ≤ p) :
    ∃ T : Finset (Projected G label), (projection G label).IsForest T ∧
      (∀ i j, (projection G label).Linked T i j) ∧
      (∀ k, (Projected.incident T k).card ≤ 201 * B) ∧
      ∀ i, Projected.bill S T (W i) ≤ p := by
  obtain ⟨color, hcolor⟩ := groups_scaled hb hu
  let P (x) := group label color x ∪ close A S x
  have hr (x) : x ∈ P x :=
    mem_union_left _ (mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩)
  have hsym (x y) (hxy : y ∈ P x) : x ∈ P y := by
    rcases mem_union.mp hxy with hxy | hxy
    · obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hxy
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h₁.symm, h₂.symm⟩)
    · exact mem_union_right _ (close_symm hxy)
  have hP (x) : ((P x).card : ℝ) ≤ b / 20 := by
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    linarith [hcolor x, close_card ht hh hd hD hS hm x]
  obtain ⟨T, htree, hconn, hfree⟩ := Projected.spanning P hp (local_independence hf hs)
    hf hq hex hc (by linarith) hbc hl hsym hr hP
  refine ⟨T, htree, hconn, Projected.degree_bound T color ?_, fun i => ?_⟩
  · intro e he e' he' hn x hx y hy hgroup
    exact hfree e he e' he' hn x hx y hy (mem_union_left _ hgroup)
  · refine (Projected.bill_bound S T ha hS ?_ _ _ (hcover i)).trans (hcovers i)
    intro e he e' he' hn x hx y hy hclose
    exact hfree e he e' he' hn x hx y hy (mem_union_right _ hclose)

end Chvatal.Cells
