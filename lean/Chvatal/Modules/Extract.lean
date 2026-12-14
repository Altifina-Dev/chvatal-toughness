import Chvatal.Modules.Split

/-!
# Large independent sets in remainders

Components of a deletion yield smaller pairwise anticomplete
subsets of the original vertex set. The recursive argument uses
the same construction for both modules and cores.
-/

namespace Chvatal.Modules

open Finset SimpleGraph
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Finite V] {G : SimpleGraph V} {t k m : ℕ} {w : ℕ → ℝ} {X : Set V}

theorem CanSplit.parts (h : CanSplit (G.induce X) w) :
    ∃ (I : Type u) (_ : Fintype I) (D : I → Set V),
      (∀ i, (D i).Nonempty ∧ D i ⊆ X ∧ (D i).ncard < X.ncard) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j) ∧ ∀ x ∈ D i, ∀ y ∈ D j, ¬ G.Adj x y) ∧
      w X.ncard ≤ ∑ i, w (D i).ncard := by
  obtain ⟨S, hS, hsum⟩ := h
  let J := (G.induce X).induce Sᶜ
  let := Fintype.ofFinite J.ConnectedComponent
  let f : ↥(Sᶜ : Set X) → V := fun x ↦ x.val.val
  have hf : Function.Injective f := fun _ _ he ↦ Subtype.ext (Subtype.ext he)
  let D (i : J.ConnectedComponent) := f '' i.supp
  have hn (i : J.ConnectedComponent) : (D i).Nonempty := i.nonempty_supp.image _
  have hx (i : J.ConnectedComponent) : D i ⊆ X := by
    rintro _ ⟨v, _, rfl⟩
    exact v.val.property
  have hd (i j : J.ConnectedComponent) (hne : i ≠ j) : Disjoint (D i) (D j) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨z, hz, he⟩
    have hh := hf he
    subst z
    exact hne (ConnectedComponent.eq_of_common_vertex hv hz)
  refine ⟨J.ConnectedComponent, inferInstance, D, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hn i, hx i, Set.ncard_lt_ncard ⟨hx i, ?_⟩⟩
    intro he
    have hu : ∀ j, j = i := by
      intro j
      by_contra hn'
      obtain ⟨x, h⟩ := hn j
      exact Set.disjoint_left.mp (hd j i hn') h (he (hx j h))
    have hh : Nat.card J.ConnectedComponent = 1 :=
      Nat.card_eq_one_iff_exists.mpr ⟨i, hu⟩
    exact (by omega : ¬ 2 ≤ Nat.card J.ConnectedComponent) hS
  · intro i j hne
    refine ⟨hd i j hne, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    have he' : J.Adj x y := he
    exact hne (ConnectedComponent.eq_of_common_vertex ((i.mem_supp_congr_adj he').mp hx) hy)
  · have hh (i : J.ConnectedComponent) : (D i).ncard = i.supp.ncard :=
      Set.ncard_image_of_injective _ hf
    simp_rw [hh]
    rw [← Nat.card_coe_set_eq]
    have hu : (Set.univ : Set J.ConnectedComponent).toFinite.toFinset = univ := by ext; simp
    rw [← hu]
    exact hsum

lemma extract_weighted {X : Set V} (hne : X.Nonempty)
    (hs : ∀ Y ⊆ X, m ≤ Y.ncard → CanSplit (G.induce Y) w)
    (hsmall : ∀ a : ℕ, a < m → w a ≤ k) :
    ∃ U ⊆ X, G.IsIndepSet U ∧ w X.ncard ≤ (k : ℝ) * U.ncard := by
  by_cases hn : X.ncard < m
  · obtain ⟨x, hx⟩ := hne
    refine ⟨{x}, Set.singleton_subset_iff.mpr hx, G.isIndepSet_iff.mpr (by simp), ?_⟩
    simpa using hsmall X.ncard hn
  obtain ⟨I, inst, D, hd, he, hw⟩ := (hs X (Set.Subset.refl X) (le_of_not_gt hn)).parts
  have hh (i : I) : ∃ U ⊆ D i, G.IsIndepSet U ∧ w (D i).ncard ≤ (k : ℝ) * U.ncard := by
    exact extract_weighted (hd i).1
      (fun Y hY ↦ hs Y (hY.trans (hd i).2.1)) hsmall
  choose U hu hi hc using hh
  have hdis : (Set.univ : Set I).PairwiseDisjoint U := by
    intro i _ j _ hn
    exact (he i j hn).1.mono (hu i) (hu j)
  refine ⟨⋃ i, U i, Set.iUnion_subset (fun i ↦ (hu i).trans (hd i).2.1), ?_, ?_⟩
  · apply G.isIndepSet_iff.mpr
    intro x hx y hy hne hxy
    obtain ⟨i, hx'⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hy'⟩ := Set.mem_iUnion.mp hy
    by_cases h : i = j
    · subst j
      exact G.isIndepSet_iff.mp (hi i) hx' hy' hne hxy
    · exact (he i j h).2 x (hu i hx') y (hu j hy') hxy
  · have hcard : (⋃ i, U i).ncard = ∑ i, (U i).ncard := by
      have hh := (Set.univ : Set I).toFinite.ncard_biUnion (fun _ _ ↦ Set.toFinite _) hdis
      rw [finsum_mem_eq_finite_toFinset_sum _ (Set.univ : Set I).toFinite] at hh
      simpa using hh
    rw [hcard, Nat.cast_sum, mul_sum]
    exact hw.trans (sum_le_sum (fun i _ ↦ hc i))
termination_by X.ncard
decreasing_by exact (hd i).2.2

def HasIndependent (G : SimpleGraph V) (X : Set V) (k : ℕ) : Prop :=
  ∃ U ⊆ X, G.IsIndepSet U ∧ X.ncard ≤ k * U.ncard

lemma has_independent_of_split (hs : ∀ Y ⊆ X, m ≤ Y.ncard → CanSplit (G.induce Y) w)
    (hsmall : ∀ a : ℕ, a < m → w a ≤ k) (hlarge : ∀ a : ℕ, (a : ℝ) ≤ w a) :
    HasIndependent G X k := by
  by_cases hn : X.Nonempty
  · obtain ⟨U, hu, hi, hh⟩ := extract_weighted hn hs hsmall
    exact ⟨U, hu, hi, by exact_mod_cast (hlarge _).trans hh⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅, Set.Subset.refl _, G.isIndepSet_iff.mpr (by simp), by simp⟩

theorem module_remainder (h : ∀ Y ⊆ X, m ≤ Y.ncard →
    ¬ (Tough (G.induce Y) t ∧ Power (G.induce Y) (3/4) 1)) :
    HasIndependent G X (17 * max m (16^4) + 4 * t) := by
  apply has_independent_of_split (w := potential t) (m := max m (16^4)) _ _ (potential_ge t)
  · intro Y hy hm
    exact split_module (h _ hy ((le_max_left _ _).trans hm))
      (by rw [Nat.card_coe_set_eq]; exact (le_max_right _ _).trans hm)
  · exact fun _ ha ↦ potential_small ha.le

theorem core_remainder (h : ∀ Y ⊆ X, m ≤ Y.ncard → ¬ Tough (G.induce Y) t) :
    HasIndependent G X (m + 2 * t) := by
  apply has_independent_of_split (w := corePotential t) (m := m)
    (fun Y hy hm ↦ split_core (h _ hy hm))
  · intro a ha
    unfold corePotential
    push_cast
    exact add_le_add_left (Nat.cast_le.mpr ha.le) _
  · intro a
    unfold corePotential
    exact le_add_of_nonneg_right (by positivity)

end

end Chvatal.Modules
