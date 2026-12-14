import Chvatal.ShortTrees.Labels
import Mathlib.Data.Finset.Sigma

/-!
# Averaging over the partitions

A deleted vertex is the target of at most one child arc in the entire
family. It also lies on at most one added route. The two counts give
one partition whose total charge is at most twice the deletion size
divided by the number of partitions.
-/

namespace Chvatal.ShortTrees

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P B S U : Finset V}
    {s m a R : ℕ} {F : Finset (Finset V)} {K : Fin s → Finset (Route V)}

/-- A pair of routes from the same or different partitions that share
a vertex must be the same indexed route. -/
def Separate (K : Fin s → Finset (Route V)) : Prop :=
  ∀ i j p q, p ∈ K i → q ∈ K j → ∀ v, v ∈ p.used → v ∈ q.used → i = j ∧ p = q

omit [DecidableEq V] in
lemma charge_count {X : Type*} (A : Fin s → Finset X) (p : Fin s → X → V → Prop)
    (h : ∀ i, ∀ x ∈ A i, ∃ v ∈ S, p i x v)
    (hi : ∀ i j x y, x ∈ A i → y ∈ A j → ∀ v, p i x v → p j y v → i = j ∧ x = y) :
    (∑ i, (A i).card) ≤ S.card := by
  let D := univ.sigma A
  have hh : ∀ z : D, ∃ v : S, p z.val.1 z.val.2 v.val := by
    intro z
    obtain ⟨v, hv, hp⟩ := h _ _ (mem_sigma.mp z.property).2
    exact ⟨⟨v, hv⟩, hp⟩
  choose f hf using hh
  have hinj : Function.Injective f := by
    intro x y heq
    have hx := hf x
    rw [heq] at hx
    obtain ⟨h₁, h₂⟩ := hi _ _ _ _ (mem_sigma.mp x.property).2
      (mem_sigma.mp y.property).2 _ hx (hf y)
    exact Subtype.ext (Sigma.ext h₁ (heq_of_eq h₂))
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_coe] at hc
  simpa only [D, card_sigma] using hc

lemma Separate.charges (h : Separate K) (S : Finset V) :
    (∑ i, (lostRoutes (K i) S).card) ≤ S.card := by
  apply charge_count _ (fun _ p v ↦ v ∈ p.used)
  · intro i p hp
    obtain ⟨v, hv, hs⟩ := not_disjoint_iff.mp (mem_filter.mp hp).2
    exact ⟨v, hs, hv⟩
  · exact fun i j p q hp hq ↦ h i j p q (mem_filter.mp hp).1 (mem_filter.mp hq).1

lemma Children.charges (C : Children G P B s) (S : Finset V) :
    (∑ i, (lostArcs B S (C.child i)).card) ≤ S.card := by
  apply charge_count _ (fun i x v ↦ C.child i x = v)
  · exact fun _ _ hx ↦ ⟨_, (mem_filter.mp hx).2, rfl⟩
  · intro i j x y hx hy v h₁ h₂
    exact C.inj i j x y (mem_filter.mp hx).1 (mem_filter.mp hy).1 (h₁.trans h₂.symm)

lemma best_index (hs : 0 < s) (C : Children G P B s) (h : Separate K) (S : Finset V) :
    ∃ i, s * ((lostArcs B S (C.child i)).card + (lostRoutes (K i) S).card) ≤
      2 * S.card := by
  let f (i : Fin s) := (lostArcs B S (C.child i)).card + (lostRoutes (K i) S).card
  obtain ⟨i, _, hi⟩ := univ.exists_min_image f ⟨⟨0, hs⟩, mem_univ _⟩
  have hc : (∑ _j : Fin s, f i) ≤ ∑ j, f j := sum_le_sum hi
  rw [sum_const_nat (m := f i) (fun _ _ ↦ rfl), card_univ, Fintype.card_fin] at hc
  refine ⟨i, hc.trans ?_⟩
  unfold f
  rw [sum_add_distrib, two_mul]
  exact Nat.add_le_add (C.charges S) (h.charges S)

/-- Labels absent from the surviving part of P can be charged to deleted
vertices by choosing one representative of each such label. -/
lemma absent_labels [Nonempty V] (h : Expands G P R) (hu : P ⊆ U)
    {c : V → V} (hc : ConstantOnEdges G (U \ S) c) :
    R * (((U \ S).image c) \ ((P \ S).image c)).card ≤ S.card := by
  let D := ((U \ S).image c) \ ((P \ S).image c)
  have he : ∀ j, ∃ v, j ∈ D → v ∈ U \ S ∧ c v = j := by
    intro j
    by_cases hj : j ∈ D
    · obtain ⟨v, hv, heq⟩ := mem_image.mp (mem_sdiff.mp hj).1
      exact ⟨v, fun _ ↦ ⟨hv, heq⟩⟩
    · exact ⟨j, fun h ↦ (hj h).elim⟩
  choose v hv using he
  let I := D.image v
  have hcard : D.card ≤ I.card :=
    card_le_card_of_injOn v (fun _ hx ↦ mem_image_of_mem _ hx)
      (fun x hx y hy heq ↦ (hv x hx).2.symm.trans ((congrArg c heq).trans (hv y hy).2))
  have hi : G.IsIndepSet (↑I : Set V) := by
    apply G.isIndepSet_iff.mpr
    intro x hx y hy hne hxy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    exact hne (congrArg v ((hv j hj).2.symm.trans
      ((hc _ (hv j hj).1 _ (hv k hk).1 hxy).trans (hv k hk).2)))
  have hsub : I.biUnion (offers G P) ⊆ S := by
    intro x hx
    obtain ⟨y, hy, hx'⟩ := mem_biUnion.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    obtain ⟨hxp, hadj⟩ := mem_filter.mp hx'
    by_contra hn
    have hc' := hc _ (hv j hj).1 _ (mem_sdiff.mpr ⟨hu hxp, hn⟩) hadj
    exact (mem_sdiff.mp hj).2
      (mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hxp, hn⟩, hc'.symm.trans (hv j hj).2⟩)
  exact (Nat.mul_le_mul_left _ hcard).trans ((h I hi).trans (card_le_card hsub))

lemma count_labels [Nonempty V] (pack : Packing G m a P F B) (C : Children G P B s)
    (hs : 0 < s) (ha : s ≤ a) (hr : s ≤ R) (h : Expands G P R)
    {b : Fin s → V → V}
    (hpart : ∀ i, Contracts B P F (b i) (C.child i))
    (hk : ∀ i, Links G P (b i) (K i)) (hsep : Separate K)
    (hu : P ⊆ U) (hin : ∀ i, ∀ p ∈ K i, p.used ⊆ U)
    {c : V → V} (hc : ConstantOnEdges G (U \ S) c) :
    s * ((U \ S).image c).card ≤ s + 4 * S.card := by
  obtain ⟨i, hi⟩ := best_index hs C hsep S
  obtain ⟨n, hn, hcard⟩ := count_index pack C (hpart i) (hk i) hu (hin i) hc
  have hm := Nat.mul_le_mul_left s hcard
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one] at hm
  rw [Nat.mul_add] at hi
  have hn' := (Nat.mul_le_mul_right n ha).trans hn
  have hx := (Nat.mul_le_mul_right _ hr).trans (absent_labels h hu hc)
  have hsub : ((P \ S).image c) ⊆ ((U \ S).image c) :=
    image_subset_image fun _ h ↦ mem_sdiff.mpr
      ⟨hu (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  rw [← card_sdiff_add_card_eq_card hsub, Nat.mul_add]
  omega

end Chvatal.ShortTrees
