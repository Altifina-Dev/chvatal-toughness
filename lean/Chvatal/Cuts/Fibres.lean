import Chvatal.Cuts.Weak
import Chvatal.Cuts.Small

/-! # From labels to their marks -/

namespace Chvatal.Cuts

open Finset
open scoped Classical

variable {V X : Type*} {cell : V → X} {G : SimpleGraph V} {b B r : ℕ}

structure Sizes (cell : V → X) (b B : ℕ) : Prop where
  pos : 0 < b
  one : 0 < B
  lower : ∀ x, b ≤ {v | cell v = x}.ncard
  upper : ∀ x, {v | cell v = x}.ncard ≤ B*b

variable [Finite V] [Finite X]

lemma fibre_sum (f : V → X) (U : Set X) :
    (f ⁻¹' U).ncard = ∑ x ∈ U.toFinite.toFinset, {v | f v = x}.ncard := by
  suffices ∀ S : Finset X, (f ⁻¹' (S : Set X)).ncard = ∑ x ∈ S, {v | f v = x}.ncard by
    simpa using this U.toFinite.toFinset
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hd : Disjoint {v | f v = x} (f ⁻¹' (S : Set X)) := by
      exact Set.disjoint_left.mpr fun _ h h' ↦ hx ((show f _ = x from h) ▸ h')
    rw [coe_insert,show f ⁻¹' insert x (S : Set X) =
      {v | f v = x} ∪ (f ⁻¹' (S : Set X)) from rfl,Set.ncard_union_eq hd,ih,sum_insert hx]

lemma Sizes.bounds (s : Sizes cell b B) (U : Set X) :
    b * U.ncard ≤ (cell ⁻¹' U).ncard ∧ (cell ⁻¹' U).ncard ≤ B*b*U.ncard := by
  rw [fibre_sum]
  constructor
  · have hh := card_nsmul_le_sum U.toFinite.toFinset (fun x ↦ {v | cell v = x}.ncard)
      b (fun x _ ↦ s.lower x)
    rwa [smul_eq_mul,← Set.ncard_eq_toFinset_card,mul_comm] at hh
  · have hh := sum_le_card_nsmul U.toFinite.toFinset (fun x ↦ {v | cell v = x}.ncard)
      (B*b) (fun x _ ↦ s.upper x)
    rwa [smul_eq_mul,← Set.ncard_eq_toFinset_card,mul_comm U.ncard] at hh

lemma Sizes.admissible (s : Sizes cell b B) {W : Set V}
    (hw : Fits X r (cell '' W).ncard) :
    W.ncard ≤ 2*B*b*r ∧ 2*B*W.ncard + Nat.card V ≤ 2*B*Nat.card V := by
  let U := cell '' W
  have hs : W ⊆ cell ⁻¹' U := Set.subset_preimage_image _ _
  have hn : (cell ⁻¹' Uᶜ).ncard ≤ Wᶜ.ncard := Set.ncard_le_ncard (Set.compl_subset_compl.mpr hs)
  have he : Nat.card X ≤ 2*Uᶜ.ncard := by
    have := U.ncard_add_ncard_compl
    have : 2*U.ncard ≤ Nat.card X := hw.2
    omega
  have hV : Nat.card V ≤ B*b*Nat.card X := by
    simpa using (s.bounds Set.univ).2
  have hb : Nat.card V ≤ 2*B*Wᶜ.ncard := calc
    _ ≤ B*b*(2*Uᶜ.ncard) := hV.trans (Nat.mul_le_mul_left _ he)
    _ = 2*B*(b*Uᶜ.ncard) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((s.bounds Uᶜ).1.trans hn)
  constructor
  · apply (Set.ncard_le_ncard hs).trans
    apply (s.bounds U).2.trans
    exact (Nat.mul_le_mul_left _ hw.1).trans_eq (by ring)
  · apply (Nat.add_le_add_left hb _).trans
    rw [← Nat.mul_add,W.ncard_add_ncard_compl]

theorem Sizes.component (s : Sizes cell b B) {Y : Set V} (hy : Small G cell r Y)
    (C : (G.induce Y).ConnectedComponent) :
    C.supp.ncard ≤ 2*B*b*r ∧ 2*B*C.supp.ncard + Nat.card V ≤ 2*B*Nat.card V := by
  have hh := s.admissible (hy _ (part_sub C) (part_connected C))
  rwa [part_card] at hh

end Chvatal.Cuts
