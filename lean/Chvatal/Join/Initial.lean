import Chvatal.Join.Mixed
import Chvatal.Join.Enlarge
import Chvatal.IndependentLists

/-!
# The first draw in Section 4.4

Ordinary lists use their original lengths even if they extend outside
the sampled set. Expansion lists are measured in the sampled set.
The independent-list lemma works directly on a disjoint union.
-/

namespace Chvatal.Join.Sample

open Finset LocalLemma ShortTrees
open scoped Classical

noncomputable section

universe u v

variable {V : Type u} {I : Type v} [DecidableEq V] [Fintype I] [Fintype V]
    {p : ℝ} {S : I → Finset V} {n : I → ℕ} {ℓ f T R : ℕ} {G F : SimpleGraph V}

theorem first (hp : 0 < p) (hp' : p ≤ 1) (scale : Scale.{u,v,u} hp hp' ℓ)
    (h : Ordinary ℓ S n) (ht : ℓ ≤ T) (hr : 50 * (R : ℝ) ≤ p / 2 * (49 * T))
    (hex : ∀ I : Set V, G.IsIndepSet I → 100 * T * I.ncard ≤ (neighbors G I).ncard) :
    ∃ P : Finset V, Balanced p S n P ∧ Expands G P R := by
  obtain ⟨H, L, hs, hf, hc⟩ := independent_lists (scale.pos.trans ht) hex
  let A (D : ↥H) := (L D.val).toFinset
  let m (D : ↥H) := (L D.val).ncard
  have he (D : ↥H) : (A D).card = m D := by
    rw [← Set.ncard_coe_finset]
    simp [A, m]
  have hlen : ∀ D, ℓ ≤ m D := by
    intro D
    obtain ⟨hd, hd', _⟩ := hs D.val D.property
    exact ht.trans ((Nat.le_mul_of_pos_right _ hd).trans_eq hd'.symm)
  have hfreq : ∀ x r, 2 * ((tests A m x r).card : ℝ) ≤ Real.exp (rate p * r / 2) := by
    intro x r
    by_cases hz : (tests A m x r).Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hz]
      simpa using (Real.exp_pos (rate p * r / 2)).le
    obtain ⟨D, hd⟩ := hz
    obtain ⟨hd', hD, _⟩ := hs D.val D.property
    have hr' : r = T * D.val.ncard := (mem_filter.mp hd).2.symm.trans hD
    rw [hr']
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2))
      (scale.lists _ _ ht hd')
    have hle : (tests A m x (T * D.val.ncard)).card ≤
        (H.filter (fun E ↦ x ∈ L E ∧ (L E).ncard = T * D.val.ncard)).card := by
      apply card_le_card_of_injOn Subtype.val
      · intro E hE
        obtain ⟨he₁, he₂⟩ := mem_filter.mp hE
        exact mem_filter.mpr ⟨E.property, Set.mem_toFinset.mp (mem_filter.mp he₁).2, he₂⟩
      · exact Subtype.val_injective.injOn
    exact_mod_cast hle.trans (hf _ _ hd')
  let bad (D : ↥H) := {u : V → Bool | ((selected (A D) u).card : ℝ) < p * (A D).card / 2}
  have hdep : ∀ D, Depends (bad D) (A D) := by
    intro D u v huv
    simp only [bad, Set.mem_ofPred_eq, selected_eq _ huv]
  obtain ⟨u, hu, hb⟩ := scale.choose h bad A m hdep hlen
    (fun D ↦ by rw [he]; omega)
    (fun D ↦ lower hp hp' _ _ (by rw [he]; linarith [Nat.cast_nonneg (α := ℝ) (m D)])) hfreq
  refine ⟨_, hu, expands_of_lists (by positivity) hr hc ?_⟩
  intro D hd
  let E : ↥H := ⟨D, hd⟩
  have hh : p * (A E).card / 2 ≤ ((selected (A E) u).card : ℝ) := le_of_not_gt (hb E)
  rw [← selected_inter, he, ← Set.ncard_coe_finset, coe_inter] at hh
  have ha : (↑(A E) : Set V) = L D := Set.coe_toFinset _
  rw [ha] at hh
  change p * (L D).ncard / 2 ≤ _ at hh
  linarith

def lists (S : I → Finset V) := Set.range (fun i ↦ (↑(S i) : Set V))

lemma Ordinary.frequency (h : Ordinary ℓ S n) (hl : 1 ≤ ℓ) (hf : ∀ i, n i ≤ f) (x : V) :
    {y | Together (lists S) x y}.ncard ≤ f ^ 6 := by
  let A := testsAt S x
  let B := (range f).image Nat.succ
  have hB : B.card = f := by
    unfold B
    rw [card_image_of_injective _ Nat.succ_injective, card_range]
  have hA : A.card ≤ f * f ^ 4 := by
    have hsub : ∀ i ∈ A, n i ∈ B := by
      intro i _
      have h₁ := h.long i
      have h₂ := hf i
      exact mem_image.mpr ⟨n i - 1, mem_range.mpr (by omega), by omega⟩
    have hh := sum_card_fiberwise_eq_card_filter A B n
    rw [filter_eq_self.mpr hsub] at hh
    have he : (∑ _n ∈ B, f ^ 4) = f * f ^ 4 :=
      (sum_const_nat (fun _ _ ↦ rfl)).trans (by rw [hB])
    rw [← hh, ← he]
    apply sum_le_sum
    intro m hm
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    exact (h.incidence x k.succ).trans (Nat.pow_le_pow_left (mem_range.mp hk) 4)
  have hs : {y | Together (lists S) x y} ⊆ (↑(A.biUnion S) : Set V) := by
    rintro y ⟨_, ⟨i, rfl⟩, hx, hy⟩
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hx⟩, hy⟩
  have h' := Set.ncard_le_ncard hs
  rw [Set.ncard_coe_finset] at h'
  refine h'.trans (card_biUnion_le.trans ?_)
  have he : (∑ _i ∈ A, f) = A.card * f := sum_const_nat (fun _ _ ↦ rfl)
  have hc : (∑ i ∈ A, (S i).card) ≤ ∑ _i ∈ A, f :=
    sum_le_sum fun i _ ↦ (h.size i).trans (hf i)
  rw [he] at hc
  exact hc.trans ((Nat.mul_le_mul_right f hA).trans (by apply le_of_eq; ring))

def FactorLists (F : SimpleGraph V) (f : ℕ) (S : I → Finset V) (n : I → ℕ) : Prop :=
  ∀ x, ∃ i, (↑(S i) : Set V) = F.neighborSet x ∧ n i = f

omit [Fintype I] [Fintype V] in
lemma Balanced.incoming {P : Finset V} (h : Balanced p S n P)
    (hfactor : FactorLists F f S n) (hdeg : ∀ x, (F.neighborSet x).ncard = f) (x : V) :
    p / 2 * f ≤ ((F.neighborSet x ∩ (↑P : Set V)).ncard : ℝ) := by
  obtain ⟨i, hi, he⟩ := hfactor x
  have hs : (S i).card = f := by rw [← Set.ncard_coe_finset, hi, hdeg]
  have hh := (h i).2 (by rw [hs, he]; linarith [Nat.cast_nonneg (α := ℝ) f])
  rw [hs, ← Set.ncard_coe_finset, coe_inter, hi] at hh
  linarith

/-- The required two-sided bounds for the final set. -/
def ListBounds (p : ℝ) (S : I → Finset V) (n : I → ℕ) (Y : Finset V) : Prop :=
  ∀ i, (((S i) ∩ Y).card : ℝ) ≤ 5 * p * n i ∧
    ((n i : ℝ) ≤ 2000 * (S i).card → p * (S i).card / 2 ≤ (((S i) ∩ Y).card : ℝ))

omit [Fintype V] in
lemma final_bounds {P Y U : Finset V} (hp : 0 < p) (hlarge : 2 ≤ p * ℓ)
    (h : Ordinary ℓ S n) (hP : Balanced p S n P) (hU : Balanced p S n U)
    (hsub : P ⊆ Y)
    (hgain : ∀ W ∈ lists S, ((↑Y : Set V) ∩ W).ncard ≤ ((↑P : Set V) ∩ W).ncard + 2) :
    ListBounds p S n (Y ∪ U) := by
  intro i
  constructor
  · have hm := hlarge.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.long i)) hp.le)
    have hg := hgain (↑(S i) : Set V) ⟨i, rfl⟩
    rw [Set.inter_comm, ← coe_inter, Set.ncard_coe_finset, Set.inter_comm,
      ← coe_inter, Set.ncard_coe_finset] at hg
    have hh : ((S i ∩ (Y ∪ U)).card : ℝ) ≤
        ((S i ∩ P).card : ℝ) + 2 + ((S i ∩ U).card : ℝ) := by
      rw [inter_union_distrib_left]
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right hg (S i ∩ U).card)
    linarith only [hm, hh, (hP i).1, (hU i).1]
  · intro hn
    apply ((hP i).2 hn).trans
    exact Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) (hsub.trans subset_union_left)))

end

end Chvatal.Join.Sample
