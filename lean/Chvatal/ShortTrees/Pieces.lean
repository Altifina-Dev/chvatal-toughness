import Chvatal.Toughness
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Pieces and the remaining vertices in Section 4.2

An edge-constant labeling is constant on components. Expressing the
piece condition in terms of label counts lets us split an unsuitable
set and combine independent sets of its color classes directly.
-/

namespace Chvatal.ShortTrees

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P B Z D : Finset V}
    {s m a R : ℕ}

def ConstantOnEdges (G : SimpleGraph V) (Z : Finset V) (c : V → V) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, G.Adj x y → c x = c y

def Piece (G : SimpleGraph V) (m a : ℕ) (D : Finset V) : Prop :=
  m ≤ D.card ∧ ∀ S ⊆ D, ∀ c : V → V, ConstantOnEdges G (D \ S) c →
    a * ((D \ S).image c).card ≤ S.card + a

def Bare (G : SimpleGraph V) (m a : ℕ) (B : Finset V) : Prop :=
  ∀ D ⊆ B, ¬ Piece G m a D

/-- All pieces are disjoint and no further piece fits in the remainder. -/
structure Packing (G : SimpleGraph V) (m a : ℕ) (P : Finset V)
    (F : Finset (Finset V)) (B : Finset V) : Prop where
  good : ∀ D ∈ F, Piece G m a D
  apart : (↑F : Set (Finset V)).PairwiseDisjoint id
  disj : Disjoint B (F.biUnion id)
  cover : B ∪ F.biUnion id = P
  bare : Bare G m a B

lemma get_packing (G : SimpleGraph V) (hm : 0 < m) (a : ℕ) (P : Finset V) :
    ∃ F B, Packing G m a P F B := by
  generalize he : P.card = n
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases h : Bare G m a P
    · exact ⟨∅, P, by constructor <;> simp [h]⟩
    unfold Bare at h
    push Not at h
    obtain ⟨D, hsub, hD⟩ := h
    have hpos := hm.trans_le hD.1
    have hlt : (P \ D).card < n := by
      have := card_sdiff_add_card_eq_card hsub
      omega
    obtain ⟨F, B, hF⟩ := ih _ hlt _ rfl
    have hdis : Disjoint D (B ∪ F.biUnion id) := by
      rw [hF.cover]
      exact disjoint_sdiff
    obtain ⟨hdb, hdf⟩ := disjoint_union_right.mp hdis
    refine ⟨insert D F, B, ?_, ?_, ?_, ?_, hF.bare⟩
    · intro A hA
      rcases mem_insert.mp hA with rfl | hA
      · exact hD
      · exact hF.good _ hA
    · have hdisj : ∀ A ∈ F, Disjoint D A := by
        intro A hA
        exact disjoint_left.mpr fun x hx hx' ↦
          disjoint_left.mp hdf hx (mem_biUnion.mpr ⟨A, hA, hx'⟩)
      intro A hA C hC hne
      rcases mem_insert.mp hA with hA' | hA' <;> rcases mem_insert.mp hC with hC' | hC'
      · exact (hne (hA'.trans hC'.symm)).elim
      · subst A
        exact hdisj _ hC'
      · subst C
        exact (hdisj _ hA').symm
      · exact hF.apart hA' hC' hne
    · rw [biUnion_insert]
      exact disjoint_union_right.mpr ⟨hdb.symm, hF.disj⟩
    · rw [biUnion_insert, union_left_comm, hF.cover]
      exact union_sdiff_of_subset hsub

/-- The extra +a in the induction pays for splitting a non-piece. -/
lemma Bare.independent (hb : Bare G m a Z) (hz : Z.Nonempty) :
    ∃ I ⊆ Z, G.IsIndepSet (↑I : Set V) ∧ Z.card + a ≤ (m + a) * I.card := by
  generalize he : Z.card = n
  induction n using Nat.strong_induction_on generalizing Z with
  | h n ih =>
    by_cases hm : m ≤ Z.card
    case neg =>
      obtain ⟨x, hx⟩ := hz
      refine ⟨{x}, singleton_subset_iff.mpr hx, ?_, by simp; omega⟩
      simp [isIndepSet_iff]
    have hbad := hb Z (Subset.refl _)
    unfold Piece at hbad
    have hbad' : ¬ ∀ S ⊆ Z, ∀ c : V → V, ConstantOnEdges G (Z \ S) c →
        a * ((Z \ S).image c).card ≤ S.card + a := fun h ↦ hbad ⟨hm, h⟩
    push Not at hbad'
    obtain ⟨S, hsub, c, hc, hmany⟩ := hbad'
    let C := (Z \ S).image c
    let W (j : V) := (Z \ S).filter (fun x ↦ c x = j)
    have hsmall : ∀ j ∈ C, (W j).card < n := by
      intro j _
      have hW : W j ⊆ Z := Subset.trans (filter_subset _ _) sdiff_subset
      rw [← he]
      apply card_lt_card
      refine ⟨hW, ?_⟩
      intro heq
      have hc' : C ⊆ {j} := by
        intro k hk
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
        exact mem_singleton.mpr (mem_filter.mp (heq (mem_sdiff.mp hx).1)).2
      have hh := Nat.mul_le_mul_left a (card_le_card hc')
      rw [card_singleton, Nat.mul_one] at hh
      exact hmany.not_ge (hh.trans (Nat.le_add_left _ _))
    have hI : ∀ j, ∃ I : Finset V, j ∈ C →
        I ⊆ W j ∧ G.IsIndepSet (↑I : Set V) ∧ (W j).card + a ≤ (m + a) * I.card := by
      intro j
      by_cases hj : j ∈ C
      · have hW : W j ⊆ Z := Subset.trans (filter_subset _ _) sdiff_subset
        have hne : (W j).Nonempty := by
          obtain ⟨x, hx, hcx⟩ := mem_image.mp hj
          exact ⟨x, mem_filter.mpr ⟨hx, hcx⟩⟩
        obtain ⟨I, hi⟩ := ih _ (hsmall _ hj) (fun _ h ↦ hb _ (h.trans hW)) hne rfl
        exact ⟨I, fun _ ↦ hi⟩
      · exact ⟨∅, fun h ↦ (hj h).elim⟩
    choose I hI using hI
    have hmem : ∀ j ∈ C, ∀ x ∈ I j, x ∈ Z \ S ∧ c x = j :=
      fun j hj _ hx ↦ mem_filter.mp ((hI j hj).1 hx)
    have hdis : (↑C : Set V).PairwiseDisjoint I := by
      intro j hj k hk hne
      exact disjoint_left.mpr fun _ hx hx' ↦
        hne ((hmem _ hj _ hx).2.symm.trans (hmem _ hk _ hx').2)
    refine ⟨C.biUnion I, biUnion_subset.mpr (fun j hj _ hx ↦
      (mem_sdiff.mp (hmem j hj _ hx).1).1), ?_, ?_⟩
    · apply G.isIndepSet_iff.mpr
      intro x hx y hy hne hxy
      obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hx
      obtain ⟨k, hk, hy⟩ := mem_biUnion.mp hy
      obtain ⟨hx', he₁⟩ := hmem _ hj _ hx
      obtain ⟨hy', he₂⟩ := hmem _ hk _ hy
      have hjk := he₁.symm.trans ((hc _ hx' _ hy' hxy).trans he₂)
      rw [← hjk] at hy
      exact (G.isIndepSet_iff.mp (hI j hj).2.1) hx hy hne hxy
    · have hs : (∑ j ∈ C, ((W j).card + a)) ≤ ∑ j ∈ C, (m + a) * (I j).card :=
        sum_le_sum (fun j hj ↦ (hI j hj).2.2)
      have hw : (∑ j ∈ C, (W j).card) = (Z \ S).card := by
        unfold W
        rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
        exact fun _ hx ↦ mem_image_of_mem c hx
      have hsum : (∑ _j ∈ C, a) = C.card * a := sum_const_nat (fun _ _ ↦ rfl)
      rw [sum_add_distrib, hw, hsum, Nat.mul_comm C.card, ← mul_sum] at hs
      rw [card_biUnion hdis]
      have hv : S.card + a < a * C.card := hmany
      have := card_sdiff_add_card_eq_card hsub
      omega

/-- Condition (5) with neighborhoods written as unions of individual
lists of neighbors in P. -/
noncomputable def offers (G : SimpleGraph V) (P : Finset V) (x : V) :=
  P.filter (G.Adj x)

def Expands (G : SimpleGraph V) (P : Finset V) (R : ℕ) : Prop :=
  ∀ I : Finset V, G.IsIndepSet (↑I : Set V) → R * I.card ≤ (I.biUnion (offers G P)).card

lemma Bare.expansion (hb : Bare G m a B) (h : Expands G P R)
    (hr : (s + 1) * (m + a) ≤ R) (hz : Z ⊆ B) :
    (s + 1) * Z.card ≤ (Z.biUnion (offers G P)).card := by
  by_cases hn : Z.Nonempty
  · have hb' : Bare G m a Z := fun _ h ↦ hb _ (h.trans hz)
    obtain ⟨I, hi, hind, hsize⟩ := hb'.independent hn
    calc
      _ ≤ (s + 1) * ((m + a) * I.card) :=
        Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans hsize)
      _ ≤ R * I.card := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hr
      _ ≤ _ := (h I hind).trans (card_le_card (biUnion_subset.mpr fun x hx _ hy ↦
        mem_biUnion.mpr ⟨x, hi hx, hy⟩))
  · simp [not_nonempty_iff_eq_empty.mp hn]

lemma Bare.children (hb : Bare G m a B) (h : Expands G P R)
    (hr : (s + 1) * (m + a) ≤ R) :
    ∃ J : V → Finset V, (↑B : Set V).PairwiseDisjoint J ∧
      ∀ x ∈ B, (J x).card = s + 1 ∧ J x ⊆ offers G P x := by
  let O (p : ↥B × Fin (s + 1)) := offers G P p.1.val
  have hall : ∀ A : Finset (↥B × Fin (s + 1)), A.card ≤ (A.biUnion O).card := by
    intro A
    let Z := A.image (fun p ↦ p.1.val)
    have hz : Z ⊆ B := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := mem_image.mp hx
      exact p.1.property
    have hc : A.card ≤ (Z ×ˢ (univ : Finset (Fin (s + 1)))).card := by
      apply card_le_card_of_injOn (fun p ↦ (p.1.val, p.2))
      · exact fun _ hp ↦ mem_product.mpr ⟨mem_image_of_mem _ hp, mem_univ _⟩
      · exact fun _ _ _ _ he ↦ Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Prod.mk.inj he).2
    rw [card_product, card_univ, Fintype.card_fin, Nat.mul_comm] at hc
    refine hc.trans ((hb.expansion h hr hz).trans (card_le_card ?_))
    apply biUnion_subset.mpr
    intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨p, hp, hy⟩
  obtain ⟨f, hf, hO⟩ := (all_card_le_biUnion_card_iff_existsInjective' O).mp hall
  let J (x : V) := if hx : x ∈ B then univ.image (fun i ↦ f (⟨x, hx⟩, i)) else ∅
  refine ⟨J, ?_, ?_⟩
  · intro x hx y hy hne
    have hx' : x ∈ B := hx
    have hy' : y ∈ B := hy
    change Disjoint (J x) (J y)
    simp only [J, dite_eq_left hx', dite_eq_left hy']
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    obtain ⟨j, _, he⟩ := mem_image.mp hv'
    exact hne (congrArg Subtype.val (Prod.mk.inj (hf he)).1.symm)
  · intro x hx
    simp only [J, dite_eq_left hx]
    constructor
    · rw [card_image_of_injective _ (fun _ _ he ↦ (Prod.mk.inj (hf he)).2),
        card_univ, Fintype.card_fin]
    · intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact hO _

end Chvatal.ShortTrees
