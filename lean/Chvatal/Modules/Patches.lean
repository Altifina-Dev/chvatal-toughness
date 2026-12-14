import Chvatal.Modules.Levels

/-!
# Patch neighborhoods and low-level neighbors

The patch graphs are combined into a single graph with no edges
between different patches. This gives one incidence bound for all
patch neighborhoods. Unsaturated vertices at least two levels below
a vertex were available when its previous level closed.
-/

namespace Chvatal.Modules

open Finset SimpleGraph ShortTrees
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G K : SimpleGraph V}
    {b f l : ℕ} {H : ℕ → ℕ} {A : Levels V}

namespace Levels

def low (A : Levels V) (G : SimpleGraph V) (f : ℕ) (v : V) :=
  univ.filter (fun x ↦ G.Adj v x ∧ A.level x + 2 ≤ A.level v ∧ (A.users x).card ≠ f)

lemma unsaturated (h : A.Valid G H b f l l) (hb : 0 < b)
    (hc : ∀ i, 1 ≤ i → i ≤ l → A.Closed G H b f i) (v : V) :
    (A.low G f v).card < b := by
  by_cases hv : 2 ≤ A.level v
  · have hh := h.bounds v
    have hh' := hc (A.level v - 1) (by omega) (by omega)
    refine lt_of_le_of_lt (card_le_card ?_) (hh'.stopList v (by omega))
    intro x hx
    obtain ⟨hx', he, hl, hf⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx', he, by omega, (h.load x).lt_of_ne hf⟩
  · have he : A.low G f v = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have hh := (mem_filter.mp hx).2.2.1
      omega
    rwa [he, card_empty]

def merged (A : Levels V) (F : ↥A.patches → SimpleGraph V) : SimpleGraph V where
  Adj x y := ∃ D : ↥A.patches, x ∈ D.val ∧ y ∈ D.val ∧ (F D).Adj x y
  symm := ⟨by
    rintro x y ⟨D, hx, hy, he⟩
    exact ⟨D, hy, hx, he.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨D, _, _, he⟩
    exact he.ne rfl⟩

omit [DecidableEq V] in
lemma merge_eq (h : A.patches.PairwiseDisjoint id) (F : ↥A.patches → SimpleGraph V)
    (D : ↥A.patches) {x : V} (hx : x ∈ D.val) :
    offers (A.merged F) univ x = offers (F D) D.val x := by
  ext y
  constructor
  · intro hy
    obtain ⟨_, E, hx', hy', he⟩ := mem_filter.mp hy
    have hh : D = E := by
      refine Subtype.ext ?_
      by_contra hn
      exact disjoint_left.mp (h D.property E.property hn) hx hx'
    subst E
    exact mem_filter.mpr ⟨hy', he⟩
  · intro hy
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ _, D, hx, hy, he⟩

structure Merged (A : Levels V) (G K : SimpleGraph V) (b f : ℕ) : Prop where
  sub : K ≤ G
  maxDegree : ∀ x, (offers K univ x).card ≤ f
  internal : ∀ D ∈ A.patches, ∀ x ∈ D, offers K univ x = offers K D x
  minDegree : ∀ D ∈ A.patches, ∀ x ∈ D, b ≤ (offers K univ x).card

lemma merge (h : A.Valid G H b f l l) : ∃ K : SimpleGraph V, A.Merged G K b f := by
  choose F hf hdeg using fun D : ↥A.patches ↦ (h.patches_ok D.val D.property).1.2
  refine ⟨A.merged F, ?_, ?_, ?_, ?_⟩
  · intro x y he
    obtain ⟨D, _, _, he⟩ := he
    exact hf D he
  · intro x
    by_cases hn : ∃ D : ↥A.patches, x ∈ D.val
    · obtain ⟨D, hx⟩ := hn
      rw [merge_eq h.disjoint F D hx]
      exact (hdeg D x hx).2
    · have he : offers (A.merged F) univ x = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨_, D, hx, _⟩ := mem_filter.mp hy
        exact hn ⟨D, hx⟩
      simp [he]
  · intro D hd x hx
    apply Subset.antisymm _ (filter_subset_filter _ (subset_univ _))
    intro y hy
    refine mem_filter.mpr ⟨?_, (mem_filter.mp hy).2⟩
    change y ∈ offers (A.merged F) univ x at hy
    rw [merge_eq h.disjoint F ⟨D,hd⟩ hx] at hy
    exact (mem_filter.mp hy).1
  · intro D hd x hx
    rw [merge_eq h.disjoint F ⟨D,hd⟩ hx]
    exact (hdeg ⟨D,hd⟩ x hx).1

end Levels

end

end Chvatal.Modules
