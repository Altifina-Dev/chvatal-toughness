import Chvatal.Modules.Pack
import Chvatal.Modules.Patches

/-!
# Combining independent sets over several levels

Pick an independent set in each level. Keep the larger parity
class of their union, then greedily keep a highest remaining
vertex and discard its lower neighbors. Among unsaturated
vertices fewer than b such neighbors can be lost at any step.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {A : Levels V}
    {X : Finset V} {k f b : ℕ}

omit [DecidableEq V] in
lemma HasIndependent.finset (h : HasIndependent G (↑X : Set V) k) :
    ∃ U ⊆ X, G.IsIndepSet (↑U : Set V) ∧ X.card ≤ k * U.card := by
  obtain ⟨S, hs, hi, hh⟩ := h
  refine ⟨S.toFinset, fun _ hx ↦ hs (Set.mem_toFinset.mp hx), ?_, ?_⟩
  · rwa [Set.coe_toFinset]
  · rwa [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, Set.coe_toFinset]

lemma group_pick (h : ∀ Y ⊆ X, ∀ i, (∀ x ∈ Y, A.level x = i) →
    HasIndependent G (↑Y : Set V) k) :
    ∃ U ⊆ X, X.card ≤ k * U.card ∧
      ∀ x ∈ U, ∀ y ∈ U, A.level x = A.level y → ¬ G.Adj x y := by
  let T := X.image A.level
  let L (i : ℕ) := X.filter (fun v ↦ A.level v = i)
  choose Y hy hi hc using fun i : ℕ ↦
    (h (L i) (filter_subset _ _) i (fun _ hx ↦ (mem_filter.mp hx).2)).finset
  have hh {i : ℕ} {x : V} (hx : x ∈ Y i) : x ∈ X ∧ A.level x = i := mem_filter.mp (hy i hx)
  have hd : (↑T : Set ℕ).PairwiseDisjoint Y := by
    intro i _ j _ hn
    exact disjoint_left.mpr fun _ hx hy ↦ hn ((hh hx).2.symm.trans (hh hy).2)
  refine ⟨T.biUnion Y, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hx⟩ := mem_biUnion.mp hx
    exact (hh hx).1
  · have hs := sum_card_fiberwise_eq_card_filter X T A.level
    rw [filter_eq_self.mpr (fun x hx ↦ mem_image_of_mem _ hx)] at hs
    rw [← hs, card_biUnion hd, mul_sum]
    exact sum_le_sum (fun i _ ↦ hc i)
  · intro x hx y hy he ha
    obtain ⟨i, _, hx'⟩ := mem_biUnion.mp hx
    obtain ⟨j, _, hy'⟩ := mem_biUnion.mp hy
    have hij := (hh hx').2.symm.trans (he.trans (hh hy').2)
    subst j
    exact G.isIndepSet_iff.mp (hi i) hx' hy' ha.ne ha

omit [DecidableEq V] [Fintype V] in
lemma parity_class (A : Levels V) (X : Finset V) :
    ∃ U ⊆ X, X.card ≤ 2 * U.card ∧ ∀ x ∈ U, ∀ y ∈ U, A.level x % 2 = A.level y % 2 := by
  let L := X.filter (fun x ↦ A.level x % 2 = 0)
  let R := X.filter (fun x ↦ ¬ A.level x % 2 = 0)
  have he : L.card + R.card = X.card := card_filter_add_card_filter_not _
  by_cases hh : L.card ≤ R.card
  · refine ⟨R, filter_subset _ _, by omega, ?_⟩
    intro x hx y hy
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  · refine ⟨L, filter_subset _ _, by omega, ?_⟩
    intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

lemma take_highest {X : Finset V}
    (hu : ∀ x ∈ X, (A.users x).card ≠ f)
    (hl : ∀ x, (A.low G f x).card < b)
    (he : ∀ x ∈ X, ∀ y ∈ X, A.level x = A.level y → ¬ G.Adj x y)
    (hp : ∀ x ∈ X, ∀ y ∈ X, A.level x % 2 = A.level y % 2) :
    ∃ U ⊆ X, G.IsIndepSet (↑U : Set V) ∧ X.card ≤ b * U.card := by
  by_cases hn : X.Nonempty
  case neg =>
    exact ⟨∅, empty_subset _, G.isIndepSet_iff.mpr (by simp),
      by simp [not_nonempty_iff_eq_empty.mp hn]⟩
  obtain ⟨x, hx, hmax⟩ := X.exists_max_image A.level hn
  let Y := X \ insert x (A.low G f x)
  have hs : Y ⊆ X := sdiff_subset
  have hx' : x ∉ Y := fun h ↦ (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hlt : Y.card < X.card := card_lt_card ⟨hs, fun h ↦ hx' (h hx)⟩
  obtain ⟨U, hU, hi, hh⟩ := take_highest (X := Y)
    (fun y hy ↦ hu _ (hs hy)) hl
    (fun y hy z hz ↦ he y (hs hy) z (hs hz)) (fun y hy z hz ↦ hp y (hs hy) z (hs hz))
  have hfree (y) (hy : y ∈ U) : ¬ G.Adj x y := by
    intro hxy
    have hy' := hs (hU hy)
    have hne : A.level x ≠ A.level y := fun h ↦ he x hx y hy' h hxy
    have hl := hmax y hy'
    have hm := hp x hx y hy'
    exact (mem_sdiff.mp (hU hy)).2 (mem_insert.mpr (Or.inr
      (mem_filter.mpr ⟨mem_univ _, hxy, by omega, hu _ hy'⟩)))
  refine ⟨insert x U, insert_subset hx (hU.trans hs), ?_, ?_⟩
  · apply G.isIndepSet_iff.mpr
    intro u hu v hv hn ha
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · exact hn rfl
    · exact hfree _ hv' ha
    · exact hfree _ hu' ha.symm
    · exact G.isIndepSet_iff.mp hi hu' hv' hn ha
  · have hsub : X ⊆ Y ∪ insert x (A.low G f x) := by
      intro v hv
      by_cases h : v ∈ insert x (A.low G f x)
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hv, h⟩)
    rw [card_insert_of_notMem (fun hv ↦ hx' (hU hv)), Nat.mul_succ]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add hh ((card_insert_le _ _).trans (hl x))))
termination_by X.card
decreasing_by exact hlt

lemma levels_independent (hu : ∀ x ∈ X, (A.users x).card ≠ f)
    (hl : ∀ x, (A.low G f x).card < b)
    (h : ∀ Y ⊆ X, ∀ i, (∀ x ∈ Y, A.level x = i) →
      HasIndependent G (↑Y : Set V) k) :
    ∃ U ⊆ X, G.IsIndepSet (↑U : Set V) ∧ X.card ≤ k * (2 * (b * U.card)) := by
  obtain ⟨Y, hy, hc, he⟩ := group_pick h
  obtain ⟨Z, hz, hh, hp⟩ := parity_class A Y
  obtain ⟨U, hU, hi, hs⟩ := take_highest
    (fun x hx ↦ hu x (hy (hz hx))) hl (fun x hx y hy ↦ he x (hz hx) y (hz hy)) hp
  exact ⟨U, (hU.trans hz).trans hy, hi, hc.trans
    (Nat.mul_le_mul_left k (hh.trans (Nat.mul_le_mul_left 2 hs)))⟩

end

end Chvatal.Modules
